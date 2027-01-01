//! Every fenced block of the pages, taken mechanically. A Rust block is compiled twice against the interface crate:
//! as printed, and after the page's own ellipses are filled in (a body `{ .. }`, a signature without a body, a value
//! `= ..`, the imports of a nested module). A TOML block is parsed. Then every item of a block is compared with the interface crate's copy of it.
//! What is found goes to one file for each page that has blocks, so that a change to one page changes one recorded file. A block is
//! named by its place among the blocks of its page, so that a change of words changes none. The totals are printed and not recorded.
//!
//! Strict is the state to reach. There the checker fills in nothing that the page does not show as left out. A Rust
//! block either compiles as printed, or its fence says `rust,elided` and it shows each place where something is left
//! out as `..` or `...`; only those places are filled in. No block may use a name that `iface/src/named_only.rs` guesses,
//! unless a page defines it. A block that the page generator took from a compiled source is not compiled again.

use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};
use pulldown_cmark::{CodeBlockKind, Event, Parser, Tag, TagEnd};
use quote::{ToTokens, quote};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

struct Block { page: String, number: usize, lang: String, elided: bool, from: Option<String>, text: String }

fn blocks(docs: &Path) -> Vec<Block> {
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
        let mut number = 0;
        // The generator's mark above the block, if that is where it comes from; `pages/build.sh` checks that it is so.
        let mut from = None;
        // The same for a whole statement, which can have several blocks.
        let mut statement: Option<String> = None;
        for event in Parser::new(&text) {
            match event {
                Event::Start(Tag::CodeBlock(kind)) => {
                    let info = match kind { CodeBlockKind::Fenced(l) => l.to_string(), CodeBlockKind::Indented => String::new() };
                    let (lang, rest) = info.split_once(',').unwrap_or((&info, ""));
                    number += usize::from(matches!(lang, "rust" | "toml"));
                    open = Some(Block { page: page.clone(), number, lang: lang.into(), elided: rest == "elided", from: from.take().or_else(|| statement.clone()), text: String::new() });
                }
                Event::Text(t) => if let Some(b) = &mut open { b.text += &t },
                Event::End(TagEnd::CodeBlock) => all.extend(open.take()),
                Event::Html(h) => {
                    let mark = |kind: &str| h.trim().strip_prefix(kind).and_then(|h| h.strip_suffix(" -->")).map(str::to_owned);
                    from = mark("<!-- code ");
                    statement = mark("<!-- stmt ").map(|label| format!("the statement {label}")).or(statement.filter(|_| h.trim() != "<!-- end -->"));
                }
                Event::Start(_) => from = None,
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

/// Fills in what the page leaves out. Nothing else is changed. `shown`: only where the page shows that it leaves something out.
fn complete(tokens: TokenStream, in_trait: bool, shown: bool) -> TokenStream {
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
                Some(TokenTree::Group(g)) => { let body = complete(g.stream(), false, shown); out.extend(quote!({ #body })); i = end + 1 }
                Some(s) if s.to_string() == ";" => { out.extend(if in_trait || shown { quote!(;) } else { quote!({ todo!() }) }); i = end + 1 }
                _ => { if !shown { out.extend(quote!({ todo!() })); } i = end }
            }
        } else if is(Some(&t[i]), "const") && (i..t.len()).any(|j| is(t.get(j), "=") && dots(j + 1) && !(i..j).any(|k| is(t.get(k), ";"))) {
            // `const X: T = ..;` has no value to compile; the type and the lifetimes still are.
            let eq = (i..t.len()).find(|&j| is(t.get(j), "=")).unwrap();
            // An elided lifetime is `'static` in a constant and an error in an extern static.
            let typed: TokenStream = statics(t[i + 1..eq].iter().cloned().collect());
            out.extend(quote!(unsafe extern "C" { static #typed; }));
            i = eq + 4;
        } else if !shown && is(Some(&t[i]), "mod") && matches!(t.get(i + 2), Some(TokenTree::Group(_))) {
            // The page shows no `use`; a nested module would otherwise see nothing that the page names.
            let Some(TokenTree::Group(g)) = t.get(i + 2) else { unreachable!() };
            let (name, body) = (&t[i + 1], complete(g.stream(), false, shown));
            out.extend(quote!(mod #name { use tauten::prelude::*; #body }));
            i += 3;
        } else if (0..3).all(|k| is(t.get(i + k), ".")) {
            out.extend(quote!(todo!()));
            i += 3;
        } else if let TokenTree::Group(g) = &t[i] {
            let is_trait = (0..i).rev().take_while(|&j| !matches!(&t[j], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace) && !is(t.get(j), ";")).any(|j| is(t.get(j), "trait"));
            let inner = if elided(g) { TokenStream::new() } else { complete(g.stream(), is_trait, shown) };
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

/// A name that only the interface crate's list of guesses has. Strict mode refuses it unless a page defines it.
fn guessed(names: &BTreeSet<String>, used: &BTreeSet<String>, defined: &BTreeSet<String>) -> Vec<String> {
    used.iter().filter(|w| names.contains(*w) && !defined.contains(*w)).cloned().collect()
}

pub fn run(strict: bool, out: &Path) -> bool { check(strict, out, &crate::sketch().join("../../../docs")) }

fn check(strict: bool, out: &Path, docs: &Path) -> bool {
    let all = blocks(docs);
    let mut refused: Vec<String> = vec![];
    let mut uses: Vec<(String, BTreeSet<String>)> = vec![];
    let mut found: BTreeMap<String, String> = BTreeMap::new();
    let dir = crate::built().join("sketch-snippets");
    std::fs::create_dir_all(&dir).unwrap();
    let iface = std::fs::read_to_string(crate::sketch().join("iface/src/lib.rs")).unwrap();
    let named = std::fs::read_to_string(crate::sketch().join("iface/src/named_only.rs")).unwrap();
    let mut copied: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (n, t) in items(&syn::parse_file(&iface).unwrap()) { copied.entry(n).or_default().push(t); }
    let mut undefined: BTreeSet<String> = items(&syn::parse_file(&named).unwrap()).into_iter().map(|(n, _)| n).filter(|n| !n.contains("::") && n != "init" && n != "step").collect();

    let guesses = undefined.clone();
    let mut defined = BTreeSet::new();
    let (mut rust, mut verbatim, mut completed, mut toml, mut toml_ok) = (0, 0, 0, 0, 0);
    let (mut same, mut different, mut examples, mut used) = (0, vec![], vec![], BTreeSet::new());
    let mut other: BTreeMap<String, usize> = BTreeMap::new();
    for b in &all {
        let id = format!("{}:{}", b.page, b.number);
        match b.lang.as_str() {
            "rust" => {
                rust += 1;
                let say = found.entry(b.page.clone()).or_default();
                // One line in front, so that a reported line is the line of the block plus one.
                let try_it = |kind: &str, text: &str| {
                    let file = dir.join(format!("{}-{kind}.rs", id.replace([':', '.'], "-")));
                    std::fs::write(&file, format!("#![allow(unused)] use tauten::prelude::*;\n{text}")).unwrap();
                    crate::compile(&file, false)
                };
                if let (Some(from), Ok(tokens)) = (&b.from, b.text.parse::<TokenStream>()) {
                    (verbatim, completed) = (verbatim + 1, completed + 1);
                    let _ = writeln!(say, "{id:<32} taken from {from}");
                    defined.extend(syn::parse2::<syn::File>(tokens).iter().flat_map(|f| items(f)).map(|(n, _)| n));
                    continue;
                }
                let first = try_it("as-printed", &b.text);
                if first.is_empty() { verbatim += 1; }
                let _ = writeln!(say, "{id:<32} as printed: {}", if first.is_empty() { "compiles".into() } else { format!("{} errors, first: {}", first.len(), first[0]) });
                match b.text.parse::<TokenStream>() {
                    Err(e) => { refused.push(format!("{id}: not Rust tokens: {e}")); let _ = writeln!(say, "{:<32} not Rust tokens: {e}", ""); }
                    Ok(tokens) => {
                        used.extend(words(&tokens));
                        uses.push((id.clone(), words(&tokens)));
                        if !first.is_empty() {
                            let errors = if b.elided { try_it("as-shown", &complete(tokens.clone(), false, true).to_string()) } else { first.clone() };
                            if let Some(e) = errors.first() {
                                refused.push(format!("{id}: {}: {e}", if b.elided { "does not compile with only what it shows as left out filled in" } else { "does not compile as printed, and is not marked `rust,elided`" }));
                            }
                        } else if b.elided { refused.push(format!("{id}: marked `rust,elided`, and compiles as printed")); }
                        let text = complete(tokens, false, false).to_string();
                        let second = if first.is_empty() { vec![] } else { try_it("filled-in", &text) };
                        if second.is_empty() { completed += 1; }
                        if !first.is_empty() {
                            let _ = writeln!(say, "{:<32} filled in:  {}", "", if second.is_empty() { "compiles".into() } else { format!("{} errors", second.len()) });
                            for e in &second { let _ = writeln!(say, "{:<32}   {}", "", e.split_once(' ').unwrap().1.split_once(' ').unwrap().1); }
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
                if r.is_ok() { toml_ok += 1; } else { refused.push(format!("{id}: does not parse")); }
                let _ = writeln!(found.entry(b.page.clone()).or_default(), "{id:<32} toml: {}", r.map_or_else(|e| format!("does not parse: {}", e.message()), |_| "parses".into()));
            }
            l => *other.entry(if l.is_empty() { "no language".into() } else { l.into() }).or_default() += 1,
        }
    }
    std::fs::create_dir_all(out).unwrap();
    for (page, text) in &found { std::fs::write(out.join(format!("{page}.txt")), text).unwrap(); }
    println!("rust blocks: {rust}; compile as printed: {verbatim}; compile once the ellipses are filled in: {completed}");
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
    for (id, used) in &uses {
        let names = guessed(&guesses, used, &defined);
        if !names.is_empty() { refused.push(format!("{id}: uses names that only `iface/src/named_only.rs` guesses: {}", names.join(" "))); }
    }
    println!("reasons for strict mode to refuse a block: {}", refused.len());
    if strict { refused.iter().for_each(|r| println!("  {r}")); }
    different.is_empty() && (!strict || refused.is_empty())
}

fn words(t: &TokenStream) -> BTreeSet<String> {
    t.clone().into_iter().flat_map(|t| match t {
        TokenTree::Ident(i) => BTreeSet::from([i.to_string()]),
        TokenTree::Group(g) => words(&g.stream()),
        _ => BTreeSet::new(),
    }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One wiki page with this text, under the strict rules. Green or red, and nothing else differs between the tests.
    fn strict(name: &str, page: &str) -> bool {
        let dir = crate::built().join("sketch-strict-tests").join(name);
        for d in ["architecture/3.0", "wiki/3.0"] { std::fs::create_dir_all(dir.join(d)).unwrap(); }
        std::fs::write(dir.join("architecture/3.0.md"), "").unwrap();
        // A name of its own, because the snippets of all pages are compiled in one directory.
        std::fs::write(dir.join(format!("wiki/3.0/3.0-{name}.md")), page).unwrap();
        check(true, &dir.join("out"), &dir)
    }

    #[test]
    fn a_block_that_compiles_as_printed_is_green() { assert!(strict("plain", "```rust\npub fn one() -> u32 { 1 }\n```\n")); }

    #[test]
    fn a_guessed_name_is_red() {
        assert!(!strict("guess", "```rust\npub fn same(e: EntryName) -> EntryName { e }\n```\n"));
        assert!(strict("defined", "```rust\npub struct EntryName;\npub fn same(e: EntryName) -> EntryName { e }\n```\n"));
    }

    #[test]
    fn a_body_that_the_checker_would_fill_in_is_red() {
        // Without the mark, both the missing body and the visible ellipsis.
        assert!(!strict("bodiless", "```rust\npub fn one() -> u32;\n```\n"));
        assert!(!strict("unmarked", "```rust\npub fn one() -> u32 { .. }\n```\n"));
        // With the mark, only what is visibly left out is filled in.
        assert!(!strict("invisible", "```rust,elided\npub fn one() -> u32;\n```\n"));
        assert!(strict("visible", "```rust,elided\npub fn one() -> u32 { .. }\n```\n"));
    }

    #[test]
    fn a_mark_with_nothing_left_out_is_red() { assert!(!strict("needless", "```rust,elided\npub fn one() -> u32 { 1 }\n```\n")); }

    /// A statement can show an item of the sketch, which the generator put there. It was compiled where it stands.
    #[test]
    fn a_block_of_a_statement_is_not_compiled_again() {
        let item = "```rust\npub fn same(e: NowhereDefined) -> NowhereDefined { e }\n```\n";
        assert!(strict("statement", &format!("<!-- stmt same -->\n\n**same** (definition). 1.1: words.\n\n{item}\n<!-- end -->\n")));
        assert!(!strict("after-it", &format!("<!-- stmt same -->\n\n**same** (definition).\n\n<!-- end -->\n\n{item}")));
    }
}
