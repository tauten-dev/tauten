//! Clean v2 proc-macros for tauten (`#215`, `#216`):
//! - `#[refined(expr)]`: Sovel decidable scalar/`.len()` predicate DSL (`A82`).
//!   Rejects arbitrary closures, side-effecting calls, and non-decidable code
//!   at compile time; emits `const fn try_new`, `const fn lit<const V>` (for
//!   integer scalars), `get`, `Display`, optional Serde (deserializing strictly
//!   via `try_new`), and `PREDICATE_LEAN`. Refuses what could build or change a
//!   value without the predicate (`#333`, `#336`).
//! - `#[requires(expr)]` / `#[ensures(expr)]`: static-only contracts decoupled
//!   from `Result<T, E>` (no `ContractViolation` pollution, no IIFE closure
//!   wrapper — compatible with `async fn`, `const fn`, and `impl Trait`).
//! - `#[derive(Marked)]`: generates `&mut`-encapsulated revision tracking for
//!   `tauten::stamped::Stamped<P>` cross-`.await` workflows.
//! - Marker attributes: `#[startup]`, `#[must_finish]`, `#[non_suspendable]`,
//!   `#[persisted]`, `#[pure]` (cleanly preserved for `tauten-driver`).

use proc_macro::TokenStream;
use proc_macro2::TokenStream as TokenStream2;
use quote::{ToTokens, quote};
use syn::spanned::Spanned;
use syn::visit_mut::{self, VisitMut};
use syn::{
    BinOp, Data, DeriveInput, Expr, Fields, ItemFn, ItemStruct, Lit, Stmt, Type, UnOp,
    parse_macro_input,
};

/// The arguments of [`macro@refined`].
struct RefinedArgs {
    pred: Expr,
    with_serde: bool,
}

impl syn::parse::Parse for RefinedArgs {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let pred: Expr = input.parse()?;
        let mut with_serde = false;
        if input.peek(syn::Token![,]) {
            let _comma: syn::Token![,] = input.parse()?;
            if !input.is_empty() {
                let flag: syn::Ident = input.parse()?;
                if flag == "serde" {
                    with_serde = true;
                } else {
                    return Err(syn::Error::new(
                        flag.span(),
                        format!("unknown #[refined] option `{flag}` (supported: `serde`)"),
                    ));
                }
            }
        }
        Ok(Self { pred, with_serde })
    }
}

/// Sovel decidable refinement type attribute (`#215`, Sovel `A82`).
///
/// Apply to a single-field tuple struct:
/// ```ignore
/// #[tauten::refined(value >= 1 && value <= 100)]
/// pub struct Percent(u8);
///
/// #[tauten::refined(value.len() >= 1 && value.len() <= 64)]
/// pub struct ShortName(String);
/// ```
///
/// Allowed predicate DSL (checked at macro expansion time):
/// - Identifier `value` (or `v`)
/// - Method calls `.len()` and `.is_empty()` on `value`, which always mean those of
///   `tauten::refine::Length` and never a method of the project
/// - Integer, boolean, or char literals
/// - Unary `!`, `-`
/// - Binary `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||`, `+`, `-`, `*`, `%`
/// - Parenthesized subexpressions
///
/// Arbitrary closures, function calls, blocks, loops, and field mutations are
/// rejected at compile time.
///
/// # What keeps a value checked
///
/// - The inner type must be `tauten::refine::Frozen`: no interior mutability and no
///   `Clone` of the project's own, at any depth (`#336`). So it is made of standard
///   types only, and cannot be or hold another refined type.
/// - Below the attribute, only derives that copy, compare, hash or print, the lint levels,
///   `doc`, `must_use`, `repr`, `deprecated`, `non_exhaustive`, `cfg`, `rustfmt::skip` and
///   three markers of tauten are accepted, also if `cfg_attr` adds them (`#333`).
/// - Derives and attribute macros *above* it run first, and the macro cannot see
///   them. They saw a tuple struct `P(u8)`, but the type is emitted with one named
///   field, so the usual code they write, `P(x)` and `&mut self.0`, does not compile.
///   For the same reason `Self(x)` does not compile in the module of the type.
///
/// Not refused: `unsafe` code, also if a derive above the attribute writes it
/// (`bytemuck`, `zerocopy`), code that names the field on purpose, and a crate that calls
/// itself `tauten` (`#379`).
///
/// # The name `tauten`
///
/// The expansion refers to `::tauten`, so the crate needs the dependency under this name.
/// If it has another one, write `extern crate other_name as tauten;` in the crate root.
#[proc_macro_attribute]
pub fn refined(attr: TokenStream, item: TokenStream) -> TokenStream {
    let args = parse_macro_input!(attr as RefinedArgs);
    let input = parse_macro_input!(item as ItemStruct);
    match expand_refined(args.pred, args.with_serde, input) {
        Ok(ts) => ts.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

fn validate_sovel_predicate(expr: &Expr) -> syn::Result<String> {
    match expr {
        Expr::Paren(p) => Ok(format!("({})", validate_sovel_predicate(&p.expr)?)),
        Expr::Group(g) => validate_sovel_predicate(&g.expr),
        Expr::Path(p) => {
            if let Some(ident) = p.path.get_ident() {
                let s = ident.to_string();
                if s == "value" || s == "v" {
                    return Ok(s);
                }
            }
            Err(syn::Error::new(
                p.span(),
                "Sovel #[refined] DSL only allows `value` (or `v`), `.len()`, `.is_empty()`, literals, comparisons, and boolean/arithmetic operators (A82)",
            ))
        }
        Expr::Lit(l) => match &l.lit {
            Lit::Int(i) => Ok(i.base10_digits().to_owned()),
            Lit::Bool(b) => Ok(if b.value { "true" } else { "false" }.to_owned()),
            Lit::Char(c) => Ok(format!("'{}'", c.value())),
            _ => Err(syn::Error::new(
                l.span(),
                "Sovel #[refined] DSL only supports integer, bool, and char literals",
            )),
        },
        Expr::Unary(u) => {
            let inner = validate_sovel_predicate(&u.expr)?;
            match u.op {
                UnOp::Not(_) => Ok(format!("(! {inner})")),
                UnOp::Neg(_) => Ok(format!("(- {inner})")),
                _ => Err(syn::Error::new(
                    u.span(),
                    "unsupported unary operator in #[refined] DSL",
                )),
            }
        }
        Expr::Binary(b) => {
            let lhs = validate_sovel_predicate(&b.left)?;
            let rhs = validate_sovel_predicate(&b.right)?;
            let op = match b.op {
                BinOp::Eq(_) => "=",
                BinOp::Ne(_) => "≠",
                BinOp::Lt(_) => "<",
                BinOp::Le(_) => "≤",
                BinOp::Gt(_) => ">",
                BinOp::Ge(_) => "≥",
                BinOp::And(_) => "∧",
                BinOp::Or(_) => "∨",
                BinOp::Add(_) => "+",
                BinOp::Sub(_) => "-",
                BinOp::Mul(_) => "*",
                BinOp::Rem(_) => "%",
                _ => {
                    return Err(syn::Error::new(
                        b.op.span(),
                        "unsupported binary operator in #[refined] DSL",
                    ));
                }
            };
            Ok(format!("({lhs} {op} {rhs})"))
        }
        Expr::MethodCall(mc) => {
            if !mc.args.is_empty() {
                return Err(syn::Error::new(
                    mc.span(),
                    "Sovel #[refined] DSL only allows zero-arg `.len()` or `.is_empty()`",
                ));
            }
            let recv = validate_sovel_predicate(&mc.receiver)?;
            let method = mc.method.to_string();
            match method.as_str() {
                "len" => Ok(format!("{recv}.length")),
                "is_empty" => Ok(format!("({recv}.length = 0)")),
                _ => Err(syn::Error::new(
                    mc.method.span(),
                    format!(
                        "unsupported method `.{method}()` in #[refined] DSL (only `.len()` and `.is_empty()` are allowed)"
                    ),
                )),
            }
        }
        Expr::Closure(c) => Err(syn::Error::new(
            c.span(),
            "arbitrary closure predicates `|v| ...` are removed in tauten v2; use Sovel predicate DSL e.g. `#[refined(value >= 1 && value <= 100)]`",
        )),
        other => Err(syn::Error::new(
            other.span(),
            "expression is outside Sovel's decidable #[refined] predicate DSL (A82)",
        )),
    }
}

/// Turns `x.len()` and `x.is_empty()` of a validated predicate into calls of
/// `tauten::refine::Length`. As a method call, `len` could be one that the project added to
/// the type, and give another answer later.
struct StandardLength;

impl VisitMut for StandardLength {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        visit_mut::visit_expr_mut(self, expr);
        if let Expr::MethodCall(call) = expr {
            let (receiver, method) = (&call.receiver, &call.method);
            *expr = syn::parse_quote! { ::tauten::refine::Length::#method(#receiver) };
        }
    }
}

fn is_const_int_scalar(ty: &Type) -> bool {
    let s = ty.to_token_stream().to_string().replace(' ', "");
    matches!(
        s.as_str(),
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
    )
}

fn is_copy_scalar(ty: &Type) -> bool {
    let s = ty.to_token_stream().to_string().replace(' ', "");
    is_const_int_scalar(ty) || matches!(s.as_str(), "bool" | "char")
}

/// Derives that only copy, compare, hash or print a value. Apart from `Copy`, every
/// refined type has them already.
const VALUE_DERIVES: [(&str, &str); 8] = [
    ("clone", "Clone"),
    ("marker", "Copy"),
    ("fmt", "Debug"),
    ("cmp", "PartialEq"),
    ("cmp", "Eq"),
    ("cmp", "PartialOrd"),
    ("cmp", "Ord"),
    ("hash", "Hash"),
];

/// The derive of [`VALUE_DERIVES`] that `path` names, alone or through its module in
/// `std` or `core`.
fn value_derive(path: &syn::Path) -> Option<&'static str> {
    let segments = segments(path);
    VALUE_DERIVES.iter().find_map(|(module, name)| {
        let names_it = match segments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
            [n] => n == *name,
            ["std" | "core", m, n] => m == *module && n == *name,
            _ => false,
        };
        names_it.then_some(*name)
    })
}

fn segments(path: &syn::Path) -> Vec<String> {
    path.segments.iter().map(|s| s.ident.to_string()).collect()
}

/// Built-in attributes that neither add code nor change the struct.
const INERT_ATTRS: [&str; 11] = [
    "doc",
    "must_use",
    "repr",
    "deprecated",
    "non_exhaustive",
    "cfg",
    "allow",
    "warn",
    "deny",
    "forbid",
    "expect",
];

/// Markers of this crate that make sense on a struct.
const MARKER_ATTRS: [&str; 3] = ["persisted", "must_finish", "non_suspendable"];

/// The attributes below `#[refined]` as they are emitted again, or an error for one
/// that could build or change a value without the predicate (`#333`). Derives and
/// markers are emitted under their full path, so that another macro imported under
/// one of these names does not run. rustc has resolved every `cfg_attr` by now.
fn checked_attrs(attrs: &[syn::Attribute], is_copy: bool) -> syn::Result<Vec<TokenStream2>> {
    let mut out = Vec::new();
    for attr in attrs {
        for meta in checked_meta(&attr.meta, is_copy)? {
            out.push(quote! { #[#meta] });
        }
    }
    Ok(out)
}

fn checked_meta(meta: &syn::Meta, is_copy: bool) -> syn::Result<Vec<TokenStream2>> {
    type List<T> = syn::punctuated::Punctuated<T, syn::Token![,]>;
    let path = meta.path();
    if INERT_ATTRS.iter().any(|a| path.is_ident(a)) {
        return Ok(vec![meta.to_token_stream()]);
    }
    if path.is_ident("derive") {
        let mut out = Vec::new();
        for derive in meta
            .require_list()?
            .parse_args_with(List::<syn::Path>::parse_terminated)?
        {
            let Some(name) = value_derive(&derive) else {
                return Err(syn::Error::new(
                    derive.span(),
                    "this derive could build or change a #[refined] value without checking the \
                     predicate (allowed: Copy; Clone, Debug, PartialEq, Eq, PartialOrd, Ord and \
                     Hash are always there). Implement the trait by hand through `try_new` or \
                     `lit`; for Serde use `#[refined(.., serde)]`",
                ));
            };
            if name == "Copy" && !is_copy {
                out.push(quote! { derive(::core::marker::Copy) });
            }
        }
        return Ok(out);
    }
    let segments = segments(path);
    // It speaks to rustfmt, which reads the source. Not emitted again: `rustfmt` could be
    // a module of the project.
    if segments == ["rustfmt", "skip"] {
        return Ok(Vec::new());
    }
    let marker = match segments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [name] | ["tauten", name] => MARKER_ATTRS.iter().find(|m| **m == name),
        _ => None,
    };
    if let (Some(name), syn::Meta::Path(_)) = (marker, meta) {
        let name = syn::Ident::new(name, path.span());
        return Ok(vec![quote! { ::tauten::#name }]);
    }
    Err(syn::Error::new(
        path.span(),
        "this attribute is not allowed below #[refined]: it could build or change a value \
         without checking the predicate (allowed: doc, must_use, repr, deprecated, \
         non_exhaustive, cfg, the lint levels, rustfmt::skip, tauten's persisted, must_finish and \
         non_suspendable, and derives that only copy, compare, hash or print)",
    ))
}

/// The one field of a refined type. `tauten-driver` reports it as `0`, the name it had
/// as a tuple struct, so that persisted shapes stay the same.
const REFINED_FIELD: &str = "__set_only_by_try_new";

fn expand_refined(
    mut pred_expr: Expr,
    with_serde: bool,
    input: ItemStruct,
) -> syn::Result<TokenStream2> {
    let lean_pred = validate_sovel_predicate(&pred_expr)?;
    StandardLength.visit_expr_mut(&mut pred_expr);

    let Fields::Unnamed(ref fields) = input.fields else {
        return Err(syn::Error::new(
            input.span(),
            "#[refined] requires a single-field tuple struct, e.g. `pub struct Port(u16);`",
        ));
    };
    if fields.unnamed.len() != 1 {
        return Err(syn::Error::new(
            fields.span(),
            "#[refined] requires exactly one inner field",
        ));
    }

    if !input.generics.params.is_empty() || input.generics.where_clause.is_some() {
        return Err(syn::Error::new(
            input.generics.span(),
            "#[refined] does not support generic types",
        ));
    }

    let field = &fields.unnamed[0];
    if !matches!(field.vis, syn::Visibility::Inherited) {
        return Err(syn::Error::new(
            field.vis.span(),
            "the field of a #[refined] type must be private: whoever can name it can set a \
             value that the predicate refuses",
        ));
    }
    if let Some(attr) = field.attrs.iter().find(|a| !a.path().is_ident("doc")) {
        return Err(syn::Error::new(
            attr.span(),
            "the field of a #[refined] type takes no attributes",
        ));
    }

    let inner_ty = &field.ty;
    let vis = &input.vis;
    let ident = &input.ident;
    let is_int = is_const_int_scalar(inner_ty);
    let is_copy = is_copy_scalar(inner_ty);
    let attrs = checked_attrs(&input.attrs, is_copy)?;
    let value = syn::Ident::new(REFINED_FIELD, proc_macro2::Span::call_site());

    let copy_derive = if is_copy {
        quote! { ::core::marker::Copy, }
    } else {
        quote! {}
    };

    let check_fn = if is_copy {
        quote! {
            #[inline]
            pub const fn check(value: #inner_ty) -> bool {
                let v = value;
                let _ = v;
                #pred_expr
            }
        }
    } else {
        quote! {
            #[inline]
            pub fn check(value: &#inner_ty) -> bool {
                let v = value;
                let _ = v;
                #pred_expr
            }
        }
    };

    let constructors = if is_copy {
        let lit_fn = if is_int {
            quote! {
                /// Compile-time verified literal constructor (`const` checked!).
                #[inline]
                pub const fn lit<const V: #inner_ty>() -> Self {
                    const {
                        assert!(Self::check(V), concat!("literal violates #[refined] predicate for ", stringify!(#ident)));
                    }
                    Self { #value: V }
                }
            }
        } else {
            quote! {}
        };
        quote! {
            #lit_fn

            #[inline]
            pub const fn try_new(value: #inner_ty) -> ::core::option::Option<Self> {
                if Self::check(value) {
                    ::core::option::Option::Some(Self { #value: value })
                } else {
                    ::core::option::Option::None
                }
            }

            #[inline]
            pub const fn get(self) -> #inner_ty {
                self.#value
            }

            #[inline]
            pub const fn into_inner(self) -> #inner_ty {
                self.#value
            }
        }
    } else {
        quote! {
            #[inline]
            pub fn try_new(value: #inner_ty) -> ::core::option::Option<Self> {
                if Self::check(&value) {
                    ::core::option::Option::Some(Self { #value: value })
                } else {
                    ::core::option::Option::None
                }
            }

            #[inline]
            pub fn get(&self) -> &#inner_ty {
                &self.#value
            }

            #[inline]
            pub fn into_inner(self) -> #inner_ty {
                self.#value
            }
        }
    };

    let display_impl =
        if is_copy || inner_ty.to_token_stream().to_string().replace(' ', "") == "String" {
            quote! {
                impl ::core::fmt::Display for #ident {
                    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                        ::core::fmt::Display::fmt(&self.#value, f)
                    }
                }
            }
        } else {
            quote! {}
        };

    let serde_impls = if with_serde {
        quote! {
            impl ::serde::Serialize for #ident {
                fn serialize<S: ::serde::Serializer>(&self, serializer: S) -> ::core::result::Result<S::Ok, S::Error> {
                    ::serde::Serialize::serialize(&self.#value, serializer)
                }
            }

            impl<'de> ::serde::Deserialize<'de> for #ident {
                fn deserialize<D: ::serde::Deserializer<'de>>(deserializer: D) -> ::core::result::Result<Self, D::Error> {
                    let raw = <#inner_ty as ::serde::Deserialize<'de>>::deserialize(deserializer)?;
                    Self::try_new(raw).ok_or_else(|| {
                        ::serde::de::Error::custom(concat!(
                            "deserialized value violates #[refined] predicate for ",
                            stringify!(#ident)
                        ))
                    })
                }
            }
        }
    } else {
        quote! {}
    };

    Ok(quote! {
        #(#attrs)*
        #[cfg_attr(not(doc), doc(alias = "tauten::refined"))]
        #[derive(
            ::core::clone::Clone, #copy_derive
            ::core::cmp::PartialEq, ::core::cmp::Eq,
            ::core::cmp::PartialOrd, ::core::cmp::Ord,
            ::core::hash::Hash
        )]
        #vis struct #ident {
            #value: #inner_ty,
        }

        const _: () = ::tauten::refine::assert_frozen::<#inner_ty>();

        impl ::core::fmt::Debug for #ident {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                f.debug_tuple(::core::stringify!(#ident)).field(&self.#value).finish()
            }
        }

        impl #ident {
            /// Clean Lean 4 subtype predicate corresponding to this refinement.
            pub const PREDICATE_LEAN: &'static str = #lean_pred;

            #check_fn
            #constructors
        }

        #display_impl
        #serde_impls

        impl ::core::convert::TryFrom<#inner_ty> for #ident {
            type Error = &'static str;

            fn try_from(value: #inner_ty) -> ::core::result::Result<Self, Self::Error> {
                Self::try_new(value).ok_or(concat!(
                    "value violates #[refined] predicate for ",
                    stringify!(#ident)
                ))
            }
        }
    })
}

/// Static-only precondition attribute decoupled from `Result<T, E>` (`#215`, `#245`).
///
/// Works cleanly on sync `fn`, `async fn`, `const fn`, and `impl Trait`
/// because it never wraps the body in an IIFE closure or injects a
/// `ContractViolation` error variant. Preserves a `doc(alias = "tauten::requires")`
/// marker and binds a typed `__tauten_requires: bool` local so `tauten-driver`
/// (`emit-lean`) can extract and emit Lean 4 contract predicates.
#[proc_macro_attribute]
pub fn requires(attr: TokenStream, item: TokenStream) -> TokenStream {
    let pred = parse_macro_input!(attr as Expr);
    let mut func = parse_macro_input!(item as ItemFn);
    let pred_str = pred.to_token_stream().to_string();
    let marker: syn::Attribute = syn::parse_quote! {
        #[cfg_attr(not(doc), doc(alias = "tauten::requires"))]
    };
    func.attrs.push(marker);
    let check_stmt: Stmt = if func.sig.constness.is_some() {
        syn::parse_quote! {
            {
                let __tauten_requires: bool = #pred;
                assert!(__tauten_requires, concat!("tauten #[requires] precondition failed: ", #pred_str));
            }
        }
    } else {
        syn::parse_quote! {
            if ::core::cfg!(debug_assertions) {
                let __tauten_requires: bool = #pred;
                assert!(__tauten_requires, concat!("tauten #[requires] precondition failed: ", #pred_str));
            }
        }
    };
    func.block.stmts.insert(0, check_stmt);
    quote!(#func).into()
}

/// Rewrites non-nested `return [expr]` inside an `#[ensures]` body into
/// `break '__tauten_ensures [expr]` so early returns never bypass the
/// postcondition (`#245`), without descending into nested functions, closures,
/// or async blocks.
struct ReturnToBreak;

impl VisitMut for ReturnToBreak {
    fn visit_item_mut(&mut self, _item: &mut syn::Item) {
        // Do not rewrite returns inside nested `fn` / `impl` / `mod` items.
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Closure(_) | Expr::Async(_) => {
                // Nested closures and async blocks own their own `return`.
            }
            Expr::Return(ret) => {
                if let Some(val) = &mut ret.expr {
                    self.visit_expr_mut(val);
                }
                let val_tokens = match &ret.expr {
                    Some(v) => quote!(#v),
                    None => quote!(()),
                };
                *expr = syn::parse_quote! {
                    break '__tauten_ensures (#val_tokens)
                };
            }
            _ => visit_mut::visit_expr_mut(self, expr),
        }
    }
}

/// Static-only postcondition attribute decoupled from `Result<T, E>` (`#215`, `#245`).
///
/// Binds the function's return value as `result` via a labeled block
/// `'__tauten_ensures: { ... }` (rewriting non-nested early `return` into
/// `break '__tauten_ensures`) without wrapping the body in a closure, preserving
/// `async fn` (across `.await`), `const fn`, and `impl Trait` compatibility.
#[proc_macro_attribute]
pub fn ensures(attr: TokenStream, item: TokenStream) -> TokenStream {
    let pred = parse_macro_input!(attr as Expr);
    let mut func = parse_macro_input!(item as ItemFn);
    let pred_str = pred.to_token_stream().to_string();
    let marker: syn::Attribute = syn::parse_quote! {
        #[cfg_attr(not(doc), doc(alias = "tauten::ensures"))]
    };
    func.attrs.push(marker);
    let mut rewritten_block = (*func.block).clone();
    ReturnToBreak.visit_block_mut(&mut rewritten_block);
    let is_const = func.sig.constness.is_some();
    let check_block = if is_const {
        quote! {
            {
                let __tauten_ensures: bool = #pred;
                assert!(__tauten_ensures, concat!("tauten #[ensures] postcondition failed: ", #pred_str));
            }
        }
    } else {
        quote! {
            if ::core::cfg!(debug_assertions) {
                let __tauten_ensures: bool = #pred;
                assert!(__tauten_ensures, concat!("tauten #[ensures] postcondition failed: ", #pred_str));
            }
        }
    };
    let wrapped: syn::Block = syn::parse_quote! {
        {
            #[allow(unreachable_code)]
            let result = '__tauten_ensures: #rewritten_block;
            #check_block
            result
        }
    };
    func.block = Box::new(wrapped);
    quote!(#func).into()
}

/// Derive `tauten::stamped::Marked` for structs that own a `Rev` revision field
/// (`#216`), replacing unsound `Evidence::redeem()`.
///
/// The struct must contain a field named `revision` (or annotated `#[revision]`)
/// of type `tauten::stamped::Rev`.
#[proc_macro_derive(Marked, attributes(revision))]
pub fn derive_marked(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    match expand_marked(input) {
        Ok(ts) => ts.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

fn expand_marked(input: DeriveInput) -> syn::Result<TokenStream2> {
    let ident = &input.ident;
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();

    let Data::Struct(ds) = &input.data else {
        return Err(syn::Error::new(
            input.span(),
            "#[derive(Marked)] can only be applied to structs",
        ));
    };
    let Fields::Named(fields) = &ds.fields else {
        return Err(syn::Error::new(
            ds.fields.span(),
            "#[derive(Marked)] requires a struct with named fields including `revision: tauten::stamped::Rev` (or a field marked `#[revision]`)",
        ));
    };

    let rev_field = fields
        .named
        .iter()
        .find(|f| f.attrs.iter().any(|a| a.path().is_ident("revision")))
        .or_else(|| {
            fields
                .named
                .iter()
                .find(|f| f.ident.as_ref().is_some_and(|i| i == "revision"))
        })
        .ok_or_else(|| {
            syn::Error::new(
                fields.span(),
                "#[derive(Marked)] requires a `revision: tauten::stamped::Rev` field (or a field annotated `#[revision]`)",
            )
        })?;
    let rev_ident = rev_field.ident.as_ref().unwrap();

    Ok(quote! {
        impl #impl_generics ::tauten::stamped::Marked for #ident #ty_generics #where_clause {
            #[inline]
            fn revision(&self) -> ::tauten::stamped::Rev {
                self.#rev_ident
            }

            #[inline]
            fn bump_revision(&mut self) {
                self.#rev_ident = self.#rev_ident.next();
            }
        }
    })
}

/// Derive `tauten::machine::Conform` on a `Machine` type (`#219`), enabling
/// one-line model-vs-world-driver conformance checks and invariant verification.
#[proc_macro_derive(Conform)]
pub fn derive_conform(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let ident = &input.ident;
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();
    quote! {
        impl #impl_generics ::tauten::machine::Conform for #ident #ty_generics #where_clause {}
    }
    .into()
}

/// Helper for marker proc-macro attributes preserved through macro expansion
/// into `tauten-driver`'s `after_analysis` pass (`#236`).
///
/// Uses `#[cfg_attr(not(doc), doc(alias = "tauten::<name>"))]`:
/// - Stable Rust (zero unstable features, zero `unexpected_cfgs` warnings).
/// - Never interferes with `#[deny(missing_docs)]` or `clippy::doc_markdown`.
/// - Stripped under `cargo doc` so `rustdoc` search indices stay clean.
/// - For `impl` blocks (where `#[doc(alias = ...)]` is disallowed by `E0786`),
///   propagates the marker onto every inner method/const item instead.
fn expand_marker(
    name: &'static str,
    adt_only: bool,
    attr: TokenStream,
    item: TokenStream,
) -> TokenStream {
    if !attr.is_empty() {
        let msg = format!("#[tauten::{name}] does not accept arguments");
        return syn::Error::new(proc_macro2::Span::call_site(), msg)
            .to_compile_error()
            .into();
    }
    let tag = format!("tauten::{name}");
    if adt_only && syn::parse::<DeriveInput>(item.clone()).is_err() {
        let msg = format!(
            "#[tauten::{name}] can only be applied to a `struct`, `enum`, or `union` definition"
        );
        return syn::Error::new(proc_macro2::Span::call_site(), msg)
            .to_compile_error()
            .into();
    }
    if !adt_only && let Ok(mut imp) = syn::parse::<syn::ItemImpl>(item.clone()) {
        let marker_attr: syn::Attribute = syn::parse_quote! {
            #[cfg_attr(not(doc), doc(alias = #tag))]
        };
        for inner in &mut imp.items {
            match inner {
                syn::ImplItem::Fn(f) => f.attrs.push(marker_attr.clone()),
                syn::ImplItem::Const(c) => c.attrs.push(marker_attr.clone()),
                _ => {}
            }
        }
        return quote!(#imp).into();
    }
    let item2: TokenStream2 = item.into();
    quote! {
        #[cfg_attr(not(doc), doc(alias = #tag))]
        #item2
    }
    .into()
}

/// Marker attributes preserved for `tauten-driver` (`#212`–`#214`, `#140`, `#236`).
#[proc_macro_attribute]
pub fn startup(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand_marker("startup", false, attr, item)
}

#[proc_macro_attribute]
pub fn must_finish(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand_marker("must_finish", true, attr, item)
}

#[proc_macro_attribute]
pub fn non_suspendable(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand_marker("non_suspendable", true, attr, item)
}

#[proc_macro_attribute]
pub fn persisted(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand_marker("persisted", true, attr, item)
}

#[proc_macro_attribute]
pub fn pure(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand_marker("pure", false, attr, item)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn below(attrs: TokenStream2) -> syn::Result<String> {
        let item: ItemStruct = syn::parse_quote! { #attrs struct P(u8); };
        let out = checked_attrs(&item.attrs, true)?;
        Ok(quote! { #(#out)* }.to_string())
    }

    /// Everything that a refined type offers. Another function could hand out the value
    /// mutably or build one.
    #[test]
    fn a_refined_type_has_these_functions_only() {
        let functions = |input: ItemStruct, pred: Expr| {
            let out = expand_refined(pred, true, input).unwrap();
            let file: syn::File = syn::parse2(out).unwrap();
            let mut found = Vec::new();
            for item in file.items {
                let syn::Item::Impl(item) = item else {
                    continue;
                };
                let of = item
                    .trait_
                    .map(|(_, path, _)| path.segments.last().unwrap().ident.to_string() + "::");
                for part in item.items {
                    if let syn::ImplItem::Fn(f) = part {
                        let sig = f.sig.to_token_stream().to_string().replace(' ', "");
                        found.push(of.clone().unwrap_or_default() + &sig);
                    }
                }
            }
            found
        };
        let traits = [
            "Debug::fnfmt(&self,f:&mut::core::fmt::Formatter<'_>)->::core::fmt::Result",
            "Display::fnfmt(&self,f:&mut::core::fmt::Formatter<'_>)->::core::fmt::Result",
            "Serialize::fnserialize<S:::serde::Serializer>(&self,serializer:S)->::core::result::Result<S::Ok,S::Error>",
            "Deserialize::fndeserialize<D:::serde::Deserializer<'de>>(deserializer:D)->::core::result::Result<Self,D::Error>",
        ];
        let all = |own: &[&str], from: &str| {
            let mut all = vec![traits[0].to_owned()];
            all.extend(own.iter().map(|f| (*f).to_owned()));
            all.extend(traits[1..].iter().map(|f| (*f).to_owned()));
            all.push(format!(
                "TryFrom::fntry_from(value:{from})->::core::result::Result<Self,Self::Error>"
            ));
            all
        };
        let int = functions(
            syn::parse_quote! { struct P(u8); },
            syn::parse_quote! { value >= 1 },
        );
        let of_int = [
            "constfncheck(value:u8)->bool",
            "constfnlit<constV:u8>()->Self",
            "constfntry_new(value:u8)->::core::option::Option<Self>",
            "constfnget(self)->u8",
            "constfninto_inner(self)->u8",
        ];
        assert_eq!(int, all(&of_int, "u8"));
        let string = functions(
            syn::parse_quote! { struct P(String); },
            syn::parse_quote! { value.len() >= 1 },
        );
        let of_string = [
            "fncheck(value:&String)->bool",
            "fntry_new(value:String)->::core::option::Option<Self>",
            "fnget(&self)->&String",
            "fninto_inner(self)->String",
        ];
        assert_eq!(string, all(&of_string, "String"));
    }

    /// An attribute that is accepted must not get lost.
    #[test]
    fn accepted_attributes_are_emitted_again() {
        let attrs = quote! {
            #[doc = "x"] #[must_use] #[repr(transparent)] #[deprecated] #[non_exhaustive]
            #[cfg(all())] #[allow(dead_code)] #[warn(dead_code)] #[deny(dead_code)]
            #[forbid(dead_code)] #[expect(dead_code)]
        };
        assert_eq!(below(attrs.clone()).unwrap(), attrs.to_string());
    }

    #[test]
    fn accepted_markers_are_emitted_under_their_full_path() {
        let full = quote! {
            #[::tauten::persisted] #[::tauten::must_finish] #[::tauten::non_suspendable]
        };
        let short = quote! { #[persisted] #[must_finish] #[tauten::non_suspendable] };
        assert_eq!(below(short).unwrap(), full.to_string());
        assert_eq!(below(full.clone()).unwrap(), full.to_string());
    }

    #[test]
    fn other_attributes_are_refused() {
        for attrs in [
            quote! { #[derive_where] },
            quote! { #[serde(transparent)] },
            quote! { #[forge::persisted] },
            quote! { #[persisted(x)] },
            quote! { #[startup] },
            quote! { #[rustfmt::other] },
            quote! { #[forge::skip] },
            quote! { #[derive(forge::fmt::Debug)] },
            quote! { #[derive(std::clone::Debug)] },
            quote! { #[derive(std::default::Default)] },
        ] {
            assert!(below(attrs.clone()).is_err(), "{attrs}");
        }
    }
}
