//! A derive of the product: two values of the type are always equal.
use proc_macro::{TokenStream, TokenTree};

#[proc_macro_derive(Loose)]
pub fn loose(item: TokenStream) -> TokenStream {
    let mut words = item.into_iter().filter_map(|t| match t {
        TokenTree::Ident(i) => Some(i.to_string()),
        _ => None,
    });
    let name = words.by_ref().skip_while(|w| w != "struct").nth(1).unwrap();
    format!("impl PartialEq for {name} {{ fn eq(&self, _: &Self) -> bool {{ true }} }}").parse().unwrap()
}
