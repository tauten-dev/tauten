//! What an engine may not rely on in a product's code. Each case is a product of one file, judged by the skeleton up to
//! the tier of a merge. Beside what its engines say stands what their first program said: it gave the function a copy made by the
//! product's `Clone`, asked a case about its outcome and about no law, and held every value of a type as text.
use sketch_cargo_tauten::{engines::outcomes, kernel::*, site::{self, *}};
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
    case("an input with 32 parts of two values each", &wide(), None);
    let wide = BTreeMap::from([("Wide".into(), format!("struct Wide {{ {} }}", (0..32).map(|i| format!("b{i}: bool, ")).collect::<String>()))]);
    println!("an answer with 32 parts of two values each: {} outcomes are listed", outcomes("Wide", &wide).len());
    println!("an answer with 32 levels, each with two of the one below: {} outcomes are listed", outcomes("D32", &levels()).len());
    println!("the same with 8 levels: {} outcome is listed", outcomes("D8", &levels()).len());
    sweep();
    drop(done);
}
