//! The attributes the pages show. Only `refined` generates anything, because page 03 line 29 says what it
//! generates; every other attribute returns its item unchanged.

use proc_macro::TokenStream;
use quote::quote;
use syn::{ExprClosure, Fields, ItemStruct, Pat, parse_macro_input};

/// `architecture/3.0/03-constructs.md:28-29`:
/// "generates: try_new(Inner) -> Result<Name, Refused>; lit::<const V>() -> Name; get(&self) -> &Inner".
/// `into_inner` is generated too: `wiki/3.0/3.0-03-Constructs.md:69` lists it and page 03 does not.
///
/// `lit::<const V>` names no type for `V`. On stable Rust a const parameter is an integer, `bool` or `char`, so
/// `lit` exists here for those inner types only, and its predicate must be callable in a const context.
#[proc_macro_attribute]
pub fn refined(attr: TokenStream, item: TokenStream) -> TokenStream {
    let pred = parse_macro_input!(attr as ExprClosure);
    let item = parse_macro_input!(item as ItemStruct);
    let (name, vis) = (&item.ident, &item.vis);
    let inner = match &item.fields {
        Fields::Unnamed(f) if f.unnamed.len() == 1 => f.unnamed[0].ty.clone(),
        _ => {
            return syn::Error::new_spanned(name, "refined: page 03 shows one unnamed field only")
                .to_compile_error()
                .into();
        }
    };
    let scalar = quote!(#inner).to_string();
    let lit = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool", "char"]
        .contains(&scalar.as_str())
        .then(|| {
            let (arg, body) = match pred.inputs.first() {
                Some(Pat::Type(t)) => (&*t.pat, &pred.body),
                Some(p) => (p, &pred.body),
                None => return quote!(),
            };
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
                let pred: fn(&#inner) -> bool = #pred;
                if pred(&inner) { Ok(Self(inner)) } else { Err(::tauten::Refused) }
            }
            #vis fn get(&self) -> &#inner { &self.0 }
            #vis fn into_inner(self) -> #inner { self.0 }
            #lit
        }
    }
    .into()
}

macro_rules! unchanged { ($($name:ident $cite:literal;)*) => { $(
    #[doc = $cite]
    #[proc_macro_attribute]
    pub fn $name(_attr: TokenStream, item: TokenStream) -> TokenStream { item }
)* } }

unchanged! {
    plain "`architecture/3.0/03-constructs.md:30`";
    obligation "`architecture/3.0/03-constructs.md:31`";
    law "`architecture/3.0/04-laws.md:32`";
    case "`architecture/3.0/04-laws.md:35`";
    impossible "`architecture/3.0/04-laws.md:36`";
    observe "`architecture/3.0/04-laws.md:37`";
    witness "`architecture/3.0/04-laws.md:38`";
    invariant "`architecture/3.0/05-world.md:55`";
    progress "`architecture/3.0/05-world.md:58`";
    assume "`architecture/3.0/05-world.md:61`";
}
