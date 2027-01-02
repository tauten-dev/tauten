//! The attributes the pages show. Only `refined` generates anything, because page 03 line 29 says what it
//! generates; every other attribute returns its item unchanged. `derive(Data)` belongs to `tauten::design`.

use proc_macro::TokenStream;
use quote::quote;
use syn::{DeriveInput, Expr, Fields, ItemStruct, Pat, parse_macro_input};

/// `architecture/3.0/03-constructs.md:28-29`:
/// "generates: try_new(Inner) -> Result<Name, Refused>; lit::<const V>() -> Name; get(&self) -> &Inner".
/// `into_inner` is generated too: `wiki/3.0/3.0-03-Constructs.md:69` lists it and page 03 does not.
///
/// `lit::<const V>` names no type for `V`. On stable Rust a const parameter is an integer, `bool` or `char`, so
/// `lit` exists here for those inner types only, and its predicate must be callable in a const context.
///
/// Over text the predicate may also be named, `refined(is_key)` with `const fn is_key(&str) -> bool`. The type then has
/// `holds`, and `tauten::text!(KeyId, "ann")` checks a literal while the product compiles.
#[proc_macro_attribute]
pub fn refined(attr: TokenStream, item: TokenStream) -> TokenStream {
    let pred = match parse_macro_input!(attr as Expr) {
        Expr::Closure(closure) => closure,
        named => return refined_text(&named, &through_try_new(parse_macro_input!(item as ItemStruct))),
    };
    let item = through_try_new(parse_macro_input!(item as ItemStruct));
    let (name, vis) = (&item.ident, &item.vis);
    let inner = match &item.fields {
        Fields::Unnamed(f) if f.unnamed.len() == 1 => f.unnamed[0].ty.clone(),
        _ => {
            return syn::Error::new_spanned(name, "refined: page 03 shows one unnamed field only")
                .to_compile_error()
                .into();
        }
    };
    let (arg, body) = match pred.inputs.first() {
        Some(Pat::Type(t)) if pred.inputs.len() == 1 => (&*t.pat, &pred.body),
        Some(p) if pred.inputs.len() == 1 => (p, &pred.body),
        _ => return syn::Error::new_spanned(&pred, "refined: the predicate takes the inner value, and nothing else").to_compile_error().into(),
    };
    let scalar = quote!(#inner).to_string();
    let lit = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool", "char"]
        .contains(&scalar.as_str())
        .then(|| {
            quote! {
                #[allow(dead_code)]
                #vis const fn lit<const V: #inner>() -> Self {
                    const { let #arg: &#inner = &V; assert!(#body) };
                    Self(V)
                }
            }
        });
    quote! {
        #item
        #[allow(dead_code)]
        impl #name {
            #vis fn try_new(inner: #inner) -> ::core::result::Result<Self, ::tauten::Refused> {
                if Self::admits(&inner) { Ok(Self(inner)) } else { Err(::tauten::Refused) }
            }
            /// The predicate, as a function that is called by its name. Through a pointer, a reader of the compiled
            /// form would not know what is called, and a verifier could not look into it.
            #vis fn admits(#arg: &#inner) -> bool { #body }
            #vis fn get(&self) -> &#inner { &self.0 }
            #vis fn into_inner(self) -> #inner { self.0 }
            #lit
        }
    }
    .into()
}

/// Tells a `derive(Data)` below `refined` that it is on a refined type; the attribute itself is gone by then.
fn through_try_new(mut item: ItemStruct) -> ItemStruct {
    let data = item.attrs.iter().filter(|a| a.path().is_ident("derive")).any(|a| {
        a.parse_args_with(syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated).is_ok_and(|all| all.iter().any(|p| p.segments.last().is_some_and(|s| s.ident == "Data")))
    });
    if data { item.attrs.push(syn::parse_quote!(#[data(refined)])); }
    item
}

fn refined_text(pred: &Expr, item: &ItemStruct) -> TokenStream {
    let (name, vis, inner) = (&item.ident, &item.vis, item.fields.iter().next().map(|f| &f.ty));
    if item.fields.len() != 1 || quote!(#inner).to_string() != "String" {
        return syn::Error::new_spanned(name, "refined: a named predicate is for one unnamed field of type `String`").to_compile_error().into();
    }
    quote! {
        #item
        #[allow(dead_code)]
        impl #name {
            #vis const fn holds(text: &str) -> bool { #pred(text) }
            #vis fn try_new(text: impl ::core::convert::Into<String>) -> ::core::result::Result<Self, ::tauten::Refused> {
                let text = text.into();
                if Self::holds(&text) { Ok(Self(text)) } else { Err(::tauten::Refused) }
            }
            #vis fn get(&self) -> &str { &self.0 }
            #vis fn into_inner(self) -> String { self.0 }
        }
    }
    .into()
}

/// A value of the kernel's shape: its parts are data, and only the explorer can copy it. The copy of a refined type goes
/// through its constructor. So it makes no value by itself, and a part whose copy is another value is refused there.
#[proc_macro_derive(Data, attributes(data))]
pub fn data(item: TokenStream) -> TokenStream {
    let item = parse_macro_input!(item as DeriveInput);
    let name = &item.ident;
    let copy = |path: proc_macro2::TokenStream, fields: &Fields| {
        let names: Vec<_> = fields.members().collect();
        let held: Vec<_> = (0..names.len()).map(|i| quote::format_ident!("part{i}")).collect();
        quote!(#path { #(#names: #held),* } => #path { #(#names: ::tauten::design::Data::copy(#held, by)),* },)
    };
    let refined = item.attrs.iter().any(|a| a.path().is_ident("data") || a.path().segments.last().is_some_and(|s| s.ident == "refined"));
    let arms: Vec<_> = match &item.data {
        syn::Data::Struct(s) => vec![copy(quote!(Self), &s.fields)],
        syn::Data::Enum(e) => e.variants.iter().map(|v| { let v1 = &v.ident; copy(quote!(Self::#v1), &v.fields) }).collect(),
        syn::Data::Union(_) => return syn::Error::new_spanned(name, "a union is not data").to_compile_error().into(),
    };
    let mut generics = item.generics.clone();
    for p in generics.type_params_mut() { p.bounds.push(syn::parse_quote!(::tauten::design::Data)); }
    let (here, args, bounds) = generics.split_for_impl();
    let body = if refined {
        quote!(match Self::try_new(::tauten::design::Data::copy(&self.0, by)) { Ok(copy) => copy, Err(_) => panic!("the copy of a part is another value") })
    } else if arms.is_empty() { quote!(match *self {}) } else { quote!(match self { #(#arms)* }) };
    quote! {
        impl #here ::tauten::design::Data for #name #args #bounds {
            #[allow(unused_variables)]
            fn copy(&self, by: &::tauten::design::Explorer) -> Self { #body }
        }
    }
    .into()
}

/// `impossible!(of = f, gives = PATTERN, because = "..")`: no input of `f` gives this outcome. A macro of its own and no
/// attribute, since it is about `f` and not about the next item. That `f` exists is checked here; the claim is not.
#[proc_macro]
pub fn impossible(input: TokenStream) -> TokenStream {
    let Impossible { of } = parse_macro_input!(input as Impossible);
    quote!(const _: () = { #[allow(unused_imports)] use #of as _; };).into()
}
struct Impossible { of: syn::Path }
impl syn::parse::Parse for Impossible {
    fn parse(input: syn::parse::ParseStream) -> syn::Result<Self> {
        let key = |name: &str| {
            let found: syn::Ident = input.parse()?;
            if found != name { return Err(syn::Error::new(found.span(), format!("impossible: `{name} =` belongs here"))); }
            input.parse::<syn::Token![=]>().map(|_| ())
        };
        key("of")?;
        let of = input.parse()?;
        input.parse::<syn::Token![,]>()?;
        key("gives")?;
        syn::Pat::parse_multi(input)?;
        input.parse::<syn::Token![,]>()?;
        key("because")?;
        let reason: syn::LitStr = input.parse()?;
        if reason.value().trim().is_empty() { return Err(syn::Error::new(reason.span(), "impossible: the reason is empty")); }
        input.parse::<Option<syn::Token![,]>>()?;
        if input.is_empty() { Ok(Impossible { of }) } else { Err(input.error("impossible: nothing else belongs here")) }
    }
}

macro_rules! unchanged { ($($name:ident $cite:literal;)*) => { $(
    #[doc = $cite]
    #[proc_macro_attribute]
    pub fn $name(_attr: TokenStream, item: TokenStream) -> TokenStream { item }
)* } }

unchanged! {
    plain "`architecture/3.0/03-constructs.md:30`";
    obligation "`architecture/3.0/03-constructs.md:31`";
    law "`architecture/3.0/04-laws.md`";
    case "`architecture/3.0/04-laws.md`";
    observe "`architecture/3.0/04-laws.md`";
    witness "`architecture/3.0/04-laws.md`";
    invariant "`architecture/3.0/05-world.md:55`";
    progress "`architecture/3.0/05-world.md:58`";
    assume "`architecture/3.0/05-world.md:61`";
}
