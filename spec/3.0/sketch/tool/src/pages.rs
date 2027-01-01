//! Every fenced block of the pages, taken mechanically. A Rust block is compiled twice against the interface crate:
//! as printed, and after the page's own ellipses are filled in (a body `{ .. }`, a signature without a body, a value
//! `= ..`, the imports of a nested module). A TOML block is parsed. Then every item of a block is compared with the interface crate's copy of it.

use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};
use pulldown_cmark::{CodeBlockKind, Event, Parser, Tag, TagEnd};
use quote::{ToTokens, quote};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

struct Block { page: String, line: usize, lang: String, text: String }

fn blocks() -> Vec<Block> {
    let docs = crate::sketch().join("../../../docs");
    let mut files: Vec<PathBuf> = vec![docs.join("architecture/3.0.md")];
    for dir in ["architecture/3.0", "wiki/3.0"] {
        files.extend(std::fs::read_dir(docs.join(dir)).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "md")));
    }
    files.sort();
    println!("{} pages", files.len());
    let mut all = vec![];
    for file in files {
        let text = std::fs::read_to_string(&file).unwrap();
        let stem = file.file_stem().unwrap().to_string_lossy().into_owned();
        let page = if file.to_string_lossy().contains("wiki") { format!("w{}", stem.trim_start_matches("3.0-")) } else { stem };
        let mut open: Option<Block> = None;
        for (event, range) in Parser::new(&text).into_offset_iter() {
            match event {
                Event::Start(Tag::CodeBlock(kind)) => {
                    let lang = match kind { CodeBlockKind::Fenced(l) => l.to_string(), CodeBlockKind::Indented => String::new() };
                    open = Some(Block { page: page.clone(), line: text[..range.start].matches('\n').count() + 1, lang, text: String::new() });
                }
                Event::Text(t) => if let Some(b) = &mut open { b.text += &t },
                Event::End(TagEnd::CodeBlock) => all.extend(open.take()),
                _ => {}
            }
        }
    }
    all
}

fn is(t: Option<&TokenTree>, s: &str) -> bool { t.is_some_and(|t| t.to_string() == s) }
/// A group that holds the ellipsis of the page and nothing after it.
fn elided(g: &Group) -> bool { g.delimiter() == Delimiter::Brace && matches!(g.stream().to_string().replace(' ', "").as_str(), ".." | "...") }

fn statics(t: TokenStream) -> TokenStream {
    t.into_iter().flat_map(|t| match &t {
        TokenTree::Group(g) => TokenTree::Group(Group::new(g.delimiter(), statics(g.stream()))).into(),
        t if is(Some(t), "&") => quote!(&'static),
        t => t.clone().into(),
    }).collect()
}

/// Fills in what the page leaves out. Nothing else is changed.
fn complete(tokens: TokenStream, in_trait: bool) -> TokenStream {
    let t: Vec<TokenTree> = tokens.into_iter().collect();
    let mut out = TokenStream::new();
    let mut i = 0;
    let dots = |i: usize| is(t.get(i), ".") && is(t.get(i + 1), ".");
    while i < t.len() {
        if is(Some(&t[i]), "fn") && matches!(t.get(i + 1), Some(TokenTree::Ident(_))) {
            // A signature: up to its body, its semicolon, or the next item.
            let end = (i + 1..t.len()).find(|&j| matches!(&t[j], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace) || is(Some(&t[j]), ";") || is(Some(&t[j]), "pub"));
            let end = end.unwrap_or(t.len());
            out.extend(t[i..end].iter().cloned());
            match t.get(end) {
                Some(TokenTree::Group(g)) if elided(g) => { out.extend(quote!({ todo!() })); i = end + 1 }
                Some(TokenTree::Group(g)) => { let body = complete(g.stream(), false); out.extend(quote!({ #body })); i = end + 1 }
                Some(s) if s.to_string() == ";" => { out.extend(if in_trait { quote!(;) } else { quote!({ todo!() }) }); i = end + 1 }
                _ => { out.extend(quote!({ todo!() })); i = end }
            }
        } else if is(Some(&t[i]), "const") && (i..t.len()).any(|j| is(t.get(j), "=") && dots(j + 1) && !(i..j).any(|k| is(t.get(k), ";"))) {
            // `const X: T = ..;` has no value to compile; the type and the lifetimes still are.
            let eq = (i..t.len()).find(|&j| is(t.get(j), "=")).unwrap();
            // An elided lifetime is `'static` in a constant and an error in an extern static.
            let typed: TokenStream = statics(t[i + 1..eq].iter().cloned().collect());
            out.extend(quote!(unsafe extern "C" { static #typed; }));
            i = eq + 4;
        } else if is(Some(&t[i]), "mod") && matches!(t.get(i + 2), Some(TokenTree::Group(_))) {
            // The page shows no `use`; a nested module would otherwise see nothing that the page names.
            let Some(TokenTree::Group(g)) = t.get(i + 2) else { unreachable!() };
            let (name, body) = (&t[i + 1], complete(g.stream(), false));
            out.extend(quote!(mod #name { use tauten::prelude::*; #body }));
            i += 3;
        } else if (0..3).all(|k| is(t.get(i + k), ".")) {
            out.extend(quote!(todo!()));
            i += 3;
        } else if let TokenTree::Group(g) = &t[i] {
            let is_trait = (0..i).rev().take_while(|&j| !matches!(&t[j], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace) && !is(t.get(j), ";")).any(|j| is(t.get(j), "trait"));
            let inner = if elided(g) { TokenStream::new() } else { complete(g.stream(), is_trait) };
            out.extend([TokenTree::Group(Group::new(g.delimiter(), inner))]);
            i += 1;
        } else {
            out.extend([t[i].clone()]);
            i += 1;
        }
    }
    out
}

/// Name to tokens, for every type, trait, function and constant, without attributes and bodies.
fn items(file: &syn::File) -> Vec<(String, String)> {
    struct Strip;
    impl Strip {
        fn walk(items: &[syn::Item], out: &mut Vec<(String, String)>) {
            for item in items {
                let mut add = |name: String, t: String| out.push((name, t));
                match item.clone() {
                    syn::Item::Struct(mut s) => { s.attrs.clear(); s.fields.iter_mut().for_each(|f| f.attrs.clear()); add(s.ident.to_string(), s.to_token_stream().to_string()) }
                    syn::Item::Enum(mut s) => { s.attrs.clear(); add(s.ident.to_string(), s.to_token_stream().to_string()) }
                    syn::Item::Trait(mut s) => { s.attrs.clear(); add(s.ident.to_string(), s.to_token_stream().to_string()) }
                    syn::Item::Fn(s) => add(s.sig.ident.to_string(), s.sig.to_token_stream().to_string()),
                    syn::Item::Const(s) => add(s.ident.to_string(), s.ty.to_token_stream().to_string()),
                    syn::Item::Impl(s) => {
                        let of = s.self_ty.to_token_stream().to_string().split(['<', ' ']).next().unwrap_or_default().to_string();
                        for i in s.items { if let syn::ImplItem::Fn(f) = i { add(format!("{of}::{}", f.sig.ident), f.sig.to_token_stream().to_string()) } }
                    }
                    syn::Item::Mod(m) => if let Some((_, items)) = m.content { Self::walk(&items, out) },
                    _ => {}
                }
            }
        }
    }
    let mut out = vec![];
    Strip::walk(&file.items, &mut out);
    // Trailing commas are layout.
    out.into_iter().map(|(n, t)| (n, t.replace(", }", " }").replace(" ,}", " }").replace(", )", ")"))).collect()
}

pub fn run(strict: bool) -> bool {
    let all = blocks();
    let dir = crate::built().join("sketch-snippets");
    std::fs::create_dir_all(&dir).unwrap();
    let iface = std::fs::read_to_string(crate::sketch().join("iface/src/lib.rs")).unwrap();
    let named = std::fs::read_to_string(crate::sketch().join("iface/src/named_only.rs")).unwrap();
    let mut copied: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (n, t) in items(&syn::parse_file(&iface).unwrap()) { copied.entry(n).or_default().push(t); }
    let mut undefined: BTreeSet<String> = items(&syn::parse_file(&named).unwrap()).into_iter().map(|(n, _)| n).filter(|n| !n.contains("::") && n != "init" && n != "step").collect();

    let mut defined = BTreeSet::new();
    let (mut rust, mut verbatim, mut completed, mut toml, mut toml_ok) = (0, 0, 0, 0, 0);
    let (mut same, mut different, mut examples, mut used) = (0, vec![], vec![], BTreeSet::new());
    let mut other: BTreeMap<String, usize> = BTreeMap::new();
    for b in &all {
        let id = format!("{}:{}", b.page, b.line);
        match b.lang.as_str() {
            "rust" => {
                rust += 1;
                // One line in front, so that a reported line is the line of the block plus one.
                let try_it = |kind: &str, text: &str| {
                    let file = dir.join(format!("{}-{kind}.rs", id.replace([':', '.'], "-")));
                    std::fs::write(&file, format!("#![allow(unused)] use tauten::prelude::*;\n{text}")).unwrap();
                    crate::compile(&file, false)
                };
                let first = try_it("as-printed", &b.text);
                if first.is_empty() { verbatim += 1; }
                println!("{id:<32} as printed: {}", if first.is_empty() { "compiles".into() } else { format!("{} errors, first: {}", first.len(), first[0]) });
                match b.text.parse::<TokenStream>() {
                    Err(e) => println!("{:<32} not Rust tokens: {e}", ""),
                    Ok(tokens) => {
                        used.extend(words(&tokens));
                        let text = complete(tokens, false).to_string();
                        let second = if first.is_empty() { vec![] } else { try_it("filled-in", &text) };
                        if second.is_empty() { completed += 1; }
                        if !first.is_empty() {
                            println!("{:<32} filled in:  {}", "", if second.is_empty() { "compiles".into() } else { format!("{} errors", second.len()) });
                            for e in &second { println!("{:<32}   {}", "", e.split_once(' ').unwrap().1.split_once(' ').unwrap().1); }
                        }
                        if let Ok(file) = syn::parse_str::<syn::File>(&text) {
                            for (name, t) in items(&file) {
                                defined.insert(name.clone());
                                match copied.get(&name) {
                                    Some(c) if c.contains(&t) => same += 1,
                                    Some(c) => different.push(format!("{id} {name}\n    page:  {t}\n    crate: {}", c.join("\n           "))),
                                    None => examples.push(name),
                                }
                            }
                        }
                    }
                }
            }
            "toml" => {
                toml += 1;
                let r = b.text.parse::<toml::Table>();
                if r.is_ok() { toml_ok += 1; }
                println!("{id:<32} toml: {}", r.map_or_else(|e| format!("does not parse: {}", e.message()), |_| "parses".into()));
            }
            l => *other.entry(if l.is_empty() { "no language".into() } else { l.into() }).or_default() += 1,
        }
    }
    println!("\nrust blocks: {rust}; compile as printed: {verbatim}; compile once the ellipses are filled in: {completed}");
    println!("toml blocks: {toml}; parse: {toml_ok}");
    println!("other blocks, not checked: {}", other.iter().map(|(l, n)| format!("{n} {l}")).collect::<Vec<_>>().join(", "));
    println!("items of blocks found unchanged in the interface crate: {same}; changed: {}", different.len());
    different.iter().for_each(|d| println!("  {d}"));
    examples.sort();
    examples.dedup();
    println!("items that are a product's example and not an interface: {}", examples.join(" "));
    // Whatever the interface crate had to add by itself and some block uses.
    undefined.extend(copied.keys().cloned());
    used.retain(|w| undefined.contains(w) && !defined.contains(w));
    println!("names the blocks use and no page defines: {}", used.len());
    println!("  {}", used.into_iter().collect::<Vec<_>>().join(" "));
    different.is_empty() && (!strict || (completed == rust && toml_ok == toml))
}

fn words(t: &TokenStream) -> BTreeSet<String> {
    t.clone().into_iter().flat_map(|t| match t {
        TokenTree::Ident(i) => BTreeSet::from([i.to_string()]),
        TokenTree::Group(g) => words(&g.stream()),
        _ => BTreeSet::new(),
    }).collect()
}
