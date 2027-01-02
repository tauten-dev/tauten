//! What an engine may not rely on in a product's code. Each case is a product of one file, judged by the skeleton up to
//! the tier of a merge. Beside what its engines say stands what their first program said: it gave the function a copy made by the
//! product's `Clone`, asked a case about its outcome and about no law, and held every value of a type as text.
use quote::ToTokens;
use sketch_cargo_tauten::{engines::listed, kernel::*, site::{self, *}, witness};
use std::{collections::BTreeMap, sync::mpsc, thread, time::Duration};
use tauten::design::{explore::follow, *};

#[derive(Debug, PartialEq, Eq, Hash, Data)]
struct Nothing;
impl<K: Kernel> History<K> for Nothing {
    fn begin() -> Self { Nothing }
    fn told(self, _: &Input<K::Command, K::Event>, _: &Action<K::Pass>) -> Self { self }
}
fn said(ended: &Ended) -> String {
    match (ended.code, String::from_utf8_lossy(&ended.out)) {
        (Some(0), out) if out == "held" => "held".into(),
        (Some(1), witness) => format!("refuted by {witness}"),
        (_, out) => out.lines().find_map(|l| l.strip_prefix("error: ")).map_or("no answer".into(), |l| format!("no answer: {l}")),
    }
}
/// The loop over inputs as the first version wrote it, for a function `f` and one claim about it.
fn first(source: &str, from: &str, holds: &str) -> String {
    let source: String = source.lines().filter(|l| !l.starts_with("#[tauten::")).map(|l| format!("{l}\n")).collect();
    said(&site::run(&format!("#![allow(warnings)]\n{source}fn main() {{ for x in {from} {{ if !({holds}) {{ print!(\"{{x:?}}\"); std::process::exit(1) }} }} print!(\"held\") }}")))
}
fn case(what: &str, source: &str, before: Option<(&str, &str)>) {
    println!("{what}");
    if let Some((from, holds)) = before { println!("  the first program: {}", first(source, from, holds)); }
    let mut files = files_of("draft");
    files.retain(|name, _| !name.starts_with("src/"));
    files.insert("src/lib.rs".into(), source.into());
    let mut site = Site::of(&files, &BTreeMap::new(), 1);
    let inv = Invocation { args: vec!["tauten".into(), "merge".into()], vars: [(SERVER, "1".into())].into() };
    let status = follow::<CargoTauten, _, Nothing>(&inv, &mut site, |_, _| ()).expect("a run ends").number();
    for program in &site.engines { println!("  the program now:   {}", said(&site::run(program))); }
    println!("  status {status}");
}

/// Two parts, and a `Clone` that loses the second.
const PAIR: &str = "
pub struct Pair(pub bool, pub bool);
impl Clone for Pair { fn clone(&self) -> Pair { Pair(self.0, false) } }
impl std::fmt::Debug for Pair { fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::process::abort() } }
pub fn f(pair: Pair) -> bool { pair.1 }
#[tauten::law(of = f)]
pub fn never(_: &Pair, out: &bool) -> bool { !*out }
#[tauten::case(of = f, gives = false)]
pub fn no() -> Pair { Pair(true, false) }
#[tauten::case(of = f, gives = true)]
pub fn yes() -> Pair { Pair(false, true) }
";
/// Its second case gives the outcome that it names, and the law rejects that answer. The draws are made by a generator
/// that never makes this input, so nothing else would notice.
const REJECTED: &str = "
pub fn f(x: bool) -> bool { x }
#[tauten::law(of = f)]
pub fn never(_: &bool, out: &bool) -> bool { !*out }
#[tauten::generator(of = f)]
pub fn only_false(_: u64) -> bool { false }
#[tauten::case(of = f, gives = false)]
pub fn no() -> bool { false }
#[tauten::case(of = f, gives = true)]
pub fn yes() -> bool { true }
";
/// Every implementation of a standard trait ends the process, and one input is taken and one is lent.
const ABORTS: &str = "
pub struct X(pub bool);
impl std::fmt::Debug for X { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(\"X\") } }
impl Clone for X { fn clone(&self) -> X { std::process::abort() } }
impl Drop for X { fn drop(&mut self) { std::process::abort() } }
impl Default for X { fn default() -> X { std::process::abort() } }
impl PartialEq for X { fn eq(&self, _: &X) -> bool { std::process::abort() } }
impl Eq for X {}
impl PartialOrd for X { fn partial_cmp(&self, _: &X) -> Option<std::cmp::Ordering> { std::process::abort() } }
impl Ord for X { fn cmp(&self, _: &X) -> std::cmp::Ordering { std::process::abort() } }
impl std::hash::Hash for X { fn hash<H: std::hash::Hasher>(&self, _: &mut H) { std::process::abort() } }
impl std::ops::Deref for X { type Target = bool; fn deref(&self) -> &bool { std::process::abort() } }
pub fn f(taken: X, lent: &X) -> bool { let x = std::mem::ManuallyDrop::new(taken); (*x).0 && lent.0 }
#[tauten::law(of = f)]
pub fn both(x: &X, y: &X, out: &bool) -> bool { *out == (x.0 && y.0) }
#[tauten::case(of = f, gives = false)]
pub fn no() -> (X, X) { (X(true), X(false)) }
#[tauten::case(of = f, gives = true)]
pub fn yes() -> (X, X) { (X(true), X(true)) }
";

fn wide() -> String {
    let fields: String = (0..32).map(|i| format!("pub b{i}: bool, ")).collect();
    format!("
#[derive(Debug, Clone)]
pub struct Wide {{ {fields}}}
pub fn f(x: &Wide) -> bool {{ x.b0 && x.b31 }}
#[tauten::law(of = f)]
pub fn needs_the_first(x: &Wide, out: &bool) -> bool {{ x.b0 || !*out }}
#[tauten::case(of = f, gives = false)]
pub fn no() -> Wide {{ __nth(0) }}
#[tauten::case(of = f, gives = true)]
pub fn yes() -> Wide {{ __nth(1) }}
pub fn __nth(all: u8) -> Wide {{ let b = all == 1; Wide {{ {} }} }}
", (0..32).map(|i| format!("b{i}: b, ")).collect::<String>())
}
/// Types that each hold the one below twice: the last has as many parts as `2` to the power of 32.
fn levels() -> BTreeMap<String, String> {
    (0..33).map(|i| (format!("D{i}"), match i { 0 => "struct D0;".into(), _ => format!("struct D{i}(D{0}, D{0});", i - 1) })).collect()
}

/// An answer that can only be right, by its type.
const NEVER: &str = "
#[derive(Debug, Clone)]
pub enum Never {}
pub fn f(x: bool) -> Result<bool, Never> { Ok(x) }
#[tauten::law(of = f)]
pub fn same(x: &bool, out: &Result<bool, Never>) -> bool { matches!(out, Ok(y) if y == x) }
#[tauten::case(of = f, gives = Ok(false))]
pub fn no() -> bool { false }
#[tauten::case(of = f, gives = Ok(true))]
pub fn yes() -> bool { true }
";
/// A type whose name is a word of the language. Its law is broken by one input.
const WORD: &str = "
#[derive(Debug, Clone)]
pub struct r#type { pub r#fn: bool }
pub fn f(x: &r#type) -> bool { x.r#fn }
#[tauten::law(of = f)]
pub fn never(_: &r#type, out: &bool) -> bool { !*out }
#[tauten::case(of = f, gives = false)]
pub fn no() -> r#type { r#type { r#fn: false } }
#[tauten::case(of = f, gives = true)]
pub fn yes() -> r#type { r#type { r#fn: true } }
";
/// Types of the product with the names of integers. The first prints as another value, and the program of an engine counts with the second.
const INTEGERS: &str = "
pub struct u8(pub bool);
impl std::fmt::Display for u8 { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(\"0\") } }
pub struct u64;
pub fn f(x: &u8, _: &u64) -> bool { x.0 }
#[tauten::law(of = f)]
pub fn never(_: &u8, _: &u64, out: &bool) -> bool { !*out }
#[tauten::case(of = f, gives = false)]
pub fn no() -> (u8, u64) { (u8(false), u64) }
#[tauten::case(of = f, gives = true)]
pub fn yes() -> (u8, u64) { (u8(true), u64) }
";
/// Kinds of types that are easy to forget, with a value of each and how it has to be written. The writer is compiled and run, and what
/// it wrote is read back.
fn written() {
    println!("a value of each kind of type, as the tool writes it and reads it back");
    for (what, of, types, value, expected) in [
        ("no input", "", "", "", "()"),
        ("an enum without variants beside it", "bool", "enum Never {}", "true", "true"),
        ("a variant that holds one without variants", "Answer", "enum Never {} enum Answer { Is(bool), Not(Never) }", "Answer::Is(true)", "Answer::Is(true)"),
        ("a struct that holds one without variants, beside it", "bool", "enum Never {} struct Holds { a: bool, b: Never }", "true", "true"),
        ("an enum with one variant", "One", "enum One { Only }", "One::Only", "One::Only"),
        ("a unit struct", "Unit", "struct Unit;", "Unit", "Unit"),
        ("a struct with no fields in braces", "Braces", "struct Braces {}", "Braces {}", "Braces {  }"),
        ("a struct with no fields in parentheses", "Parens", "struct Parens();", "Parens()", "Parens()"),
        ("variants with no fields in braces and in parentheses", "Two, Two", "enum Two { A {}, B() }", "Two::A {}, Two::B()", "(Two::A {  }, Two::B())"),
        ("a field without a size", "Tagged", "struct Mark; struct Tagged { mark: Mark, n: i8 }", "Tagged { mark: Mark, n: -128 }", "Tagged { mark: Mark, n: -128i8 }"),
        ("a name and a field that are words of the language", "r#type", "struct r#type { r#fn: bool }", "r#type { r#fn: true }", "r#type { r#fn: true }"),
        ("a product with a type called `String`", "String", "struct String(bool);", "String(true)", "String(true)"),
        ("a product with its own type called `u8`, which prints as `0`", "u8", "struct u8(bool); impl std::fmt::Display for u8 { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(\"0\") } }", "u8(true)", "u8(true)"),
        ("a product with its own type called `bool`", "bool", "enum bool { Yes }", "bool::Yes", "bool::Yes"),
        ("an enum of the product called `u8`", "u8", "enum u8 { Low, High(bool) }", "u8::High(true)", "u8::High(true)"),
        ("a field whose type is one called `u8`", "Byte", "struct u8; struct Byte { of: u8 }", "Byte { of: u8 }", "Byte { of: u8 }"),
        ("a reference", "&'static bool", "", "&true", "?"),
        ("a reference to a reference, in a field", "Far", "struct Far(&'static &'static bool);", "Far(&&true)", "Far(?)"),
        ("nothing, as a field", "Empty", "struct Empty(());", "Empty(())", "Empty(?)"),
    ] {
        let inputs: Vec<(syn::Type, bool)> = syn::parse::Parser::parse_str(syn::punctuated::Punctuated::<syn::Type, syn::Token![,]>::parse_terminated, of).expect("types").into_iter().map(|t| (t, false)).collect();
        let items = syn::parse_file(types).expect("items").items;
        let homes = items.iter().filter_map(|i| match i { syn::Item::Struct(s) => Some(&s.ident), syn::Item::Enum(e) => Some(&e.ident), _ => None }).map(|n| (n.to_string(), format!("crate::{n}"))).collect();
        let (writers, expression) = witness::writers(&inputs, &items, &homes);
        let values: syn::punctuated::Punctuated<syn::Expr, syn::Token![,]> = syn::parse::Parser::parse_str(syn::punctuated::Punctuated::parse_terminated, value).expect("values");
        let lets: String = values.iter().zip(&inputs).enumerate().map(|(i, (v, (t, _)))| format!("let x{i}: &{} = &{}; ", t.to_token_stream(), v.to_token_stream())).collect();
        let ended = site::run(&format!("#![allow(warnings)]\n{types}\n{writers}fn main() {{ {lets}print!(\"{{}}\", {expression}) }}"));
        let text = String::from_utf8_lossy(&ended.out).into_owned();
        let said = match (ended.code, text.as_str()) {
            (Some(0), text) if text.replace("crate::", "") != expected => format!("WRONG: {text}"),
            (Some(0), text) => format!("{text}, {}", match witness::read(text.as_bytes(), &inputs, &items, &homes) { Some(again) if again == text.replace("crate::", "") => "read back", Some(_) => "WRONG: read as another", None => "not read back" }),
            _ => said(&ended),
        };
        println!("  {what}: {said}");
    }
}

fn main() {
    // An engine that writes all values of a wide type does not come to an end, and then this program does not either.
    let (done, waits) = mpsc::channel::<()>();
    thread::spawn(move || if waits.recv_timeout(Duration::from_secs(120)) == Err(mpsc::RecvTimeoutError::Timeout) {
        println!("no end within 120 seconds");
        std::process::exit(1)
    });
    case("a `Clone` that gives another value, and a `Debug` that ends the process", PAIR, Some(("[Pair(false, false), Pair(false, true), Pair(true, false), Pair(true, true)]", "never(&x, &f(x.clone()))")));
    case("a case whose answer the law rejects", REJECTED, Some(("[yes()]", "matches!(f(x.clone()), true)")));
    case("implementations of `Clone`, `Drop`, `Default`, `PartialEq`, `PartialOrd`, `Ord`, `Hash` and `Deref` that end the process", ABORTS, Some(("[yes()]", "matches!(f(x.0.clone(), &x.1.clone()), true)")));
    case("an answer with an enum without variants in it", NEVER, None);
    case("a type whose name is a word of the language", WORD, None);
    case("types with the names of integers", INTEGERS, None);
    written();
    case("an input with 32 parts of two values each", &wide(), None);
    let wide = BTreeMap::from([("Wide".into(), format!("struct Wide {{ {} }}", (0..32).map(|i| format!("b{i}: bool, ")).collect::<String>()))]);
    println!("an answer with 32 parts of two values each: {} outcomes are listed", listed("Wide", &wide).unwrap().len());
    println!("an answer with 32 levels, each with two of the one below: {} outcomes are listed", listed("D32", &levels()).unwrap().len());
    println!("the same with 8 levels: {} outcome is listed", listed("D8", &levels()).unwrap().len());
    sweep();
    drop(done);
}
