//! What each command of a product owes before it may end with 0, read from the syntax: every value that `start` can return
//! is a `Command`, so the list is the variants of that type. The compiler refuses a program that leaves one out of
//! `owes`. It cannot refuse an arm for all the others, under which a new command says nothing; this does.
use quote::ToTokens;
use std::collections::BTreeMap;
use syn::{Expr, ImplItem, Item, Pat, Stmt};

const PRODUCTS: &[(&str, &str)] = &[("sketch-batch", "batch/src/kernel.rs"), ("sketch-interactive", "interactive/src/kernel.rs"), ("sketch-draft", "draft/src/kernel.rs"), ("sketch-cargo-tauten", "cargo-tauten/src/kernel.rs")];
/// A tool that got a second command, which its author did not think of.
const PLANTED: &str = "enum Command { Check, Repair } impl Kernel for Tool { type Command = Command;
    fn owes(c: &Command) -> Owes { match c { Command::Check => Owes::APass, _ => Owes::Nothing { because: \"the rest only prints\" } } } }";

fn named(pat: &Pat, all: &mut Vec<String>) {
    let mut last = |p: &syn::Path| all.extend(p.segments.last().filter(|_| p.segments.len() > 1).map(|s| s.ident.to_string()));
    match pat {
        Pat::Path(p) => last(&p.path),
        Pat::TupleStruct(p) => last(&p.path),
        Pat::Struct(p) => last(&p.path),
        Pat::Or(p) => p.cases.iter().for_each(|p| named(p, all)),
        Pat::Reference(p) => named(&p.pat, all),
        _ => {}
    }
}
/// Each command with what it owes; nothing for one that no arm names.
fn commands(text: &str) -> BTreeMap<String, Option<String>> {
    let items = syn::parse_file(text).unwrap().items;
    let parts = items.iter().find_map(|i| match i { Item::Impl(i) if i.trait_.as_ref().is_some_and(|(_, t, _)| t.segments.last().unwrap().ident == "Kernel") => Some(&i.items), _ => None }).expect("a kernel");
    let command = parts.iter().find_map(|i| match i { ImplItem::Type(t) if t.ident == "Command" => Some(t.ty.to_token_stream().to_string()), _ => None }).expect("a type of commands");
    let owes = parts.iter().find_map(|i| match i { ImplItem::Fn(f) if f.sig.ident == "owes" => Some(&f.block.stmts), _ => None }).expect("the compiler asks for it");
    let variants: Option<Vec<String>> = items.iter().find_map(|i| match i { Item::Enum(e) if e.ident == command => Some(e.variants.iter().map(|v| v.ident.to_string()).collect()), _ => None });
    let said = |e: &Expr| e.to_token_stream().to_string().replace(" :: ", "::");
    match (variants, &owes[..]) {
        (Some(all), [Stmt::Expr(Expr::Match(m), _)]) => all.into_iter().map(|v| {
            let arm = m.arms.iter().find(|a| { let mut names = vec![]; named(&a.pat, &mut names); names.contains(&v) });
            (v, arm.map(|a| said(&a.body)))
        }).collect(),
        (Some(all), _) => all.into_iter().map(|v| (v, None)).collect(),
        // One command, and so one answer.
        (None, [Stmt::Expr(e, _)]) => [(command, Some(said(e)))].into(),
        (None, _) => [(command, None)].into(),
    }
}
fn print(title: &str, text: &str) -> bool {
    let all = commands(text);
    for (command, owes) in &all { println!("  {title:<20} {command:<12} {}", owes.as_deref().unwrap_or("REFUSED: no arm of `owes` names it")); }
    all.values().all(Option::is_some)
}
pub fn run() -> bool {
    println!("what each command owes, by the type that `start` returns:");
    let fine = PRODUCTS.iter().fold(true, |ok, (title, file)| print(title, &std::fs::read_to_string(crate::sketch().join(file)).unwrap()) && ok);
    fine & !print("planted", PLANTED)
}
