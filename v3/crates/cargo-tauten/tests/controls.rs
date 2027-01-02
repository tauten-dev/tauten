//! Small workspaces, each with one thing in it, and what the command says of them. Each refusal stands beside a twin that is
//! accepted, so that neither a command that accepts everything nor one that refuses everything passes.
mod common;
use common::{CHECKED, check, check_with, directory, last, write};
use std::fs;
use std::path::{Path, PathBuf};
use tauten_rules::{Answer, Cause, Judged, Rule};

fn manifest(name: &str, more: &str) -> String { format!("[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\n{more}") }

/// A workspace with a kernel `k` and a crate `h` that is none, on which `k` depends if it names it.
fn workspace(name: &str, kernel: &str, helpers: &str) -> PathBuf {
    let dir = directory(name);
    let needs = if kernel.contains("h::") { "[dependencies]\nh = { path = \"../h\" }\n" } else { "" };
    write(&dir, &[
        ("Cargo.toml", &format!("{CHECKED}[workspace]\nresolver = \"3\"\nmembers = [\"k\", \"h\"]\n")),
        ("tauten.toml", "kernels = [\"k\"]\n"),
        ("k/Cargo.toml", &manifest("k", needs)),
        ("k/src/lib.rs", kernel),
        ("h/Cargo.toml", &manifest("h", "")),
        ("h/src/lib.rs", helpers),
    ]);
    dir
}

/// The number of the one line that ends with `//~ mark`.
fn line(text: &str, mark: &str) -> u32 {
    let all: Vec<_> = text.lines().enumerate().filter(|(_, l)| l.ends_with(&format!("//~ {mark}"))).collect();
    assert_eq!(all.len(), 1, "lines with the mark {mark}");
    u32::try_from(all[0].0 + 1).unwrap()
}

fn refused_at(f: &Judged, rule: Rule, cause: Cause, file: &str, line: u32) -> bool {
    !f.accepted && f.own.iter().chain(&f.below).any(|r| (r.rule, r.cause, r.at.file.as_str(), r.at.line) == (rule, cause, file, line))
}

const HELPERS: &str = r#"
pub fn first(n: u32) -> u32 { second(n) }
fn second(n: u32) -> u32 {
    std::fs::write("left-behind", "x").unwrap(); //~ helper
    n
}
pub fn free() -> u32 { std::process::id() }
"#;

const KERNEL: &str = r#"
use std::fs::write;

pub fn clean(a: u32, b: u32) -> Option<u32> { if a > b { Some(a.saturating_sub(b) / 2) } else { None } }
pub fn adds(list: &[u32]) -> u32 { let mut all = 0; for n in list { all += *n; } all }

pub fn writes(n: u32) -> u32 {
    write("left-behind", "x").unwrap(); //~ writes
    n
}
pub fn through_helpers(n: u32) -> u32 {
    let n = n + 1;
    h::first(n) //~ through_helpers
}
pub fn on_no_list() -> u32 {
    std::process::id() //~ on_no_list
}

pub fn assembly(mut n: u64) -> u64 {
    unsafe { core::arch::asm!("add {0}, 1", inout(reg) n) }; //~ assembly
    n
}
static mut COUNT: u32 = 0;
pub fn writes_a_static(n: u32) -> u32 {
    unsafe { COUNT = n }; //~ writes_a_static
    n
}
pub fn reads_a_pointer(n: &u32) -> u32 {
    let p: *const u32 = n;
    unsafe { *p } //~ reads_a_pointer
}
unsafe extern "C" {
    static environ: usize;
    fn getpid() -> i32;
}
pub fn reads_a_foreign_static() -> usize {
    unsafe { environ } //~ reads_a_foreign_static
}
pub fn calls_a_foreign_function() -> i32 {
    unsafe { getpid() } //~ calls_a_foreign_function
}

pub struct Loud(pub u32);
impl Drop for Loud {
    fn drop(&mut self) {
        let _ = write("left-behind", "x"); //~ drop
    }
}
pub fn lets_go(n: u32) -> u32 {
    let held = Loud(n);
    held.0
} //~ lets_go

fn touches(n: u32) -> u32 { let _ = write("left-behind", "x"); n }
const TOUCHES: fn(u32) -> u32 = touches;
pub fn through_a_constant(n: u32) -> u32 {
    TOUCHES(n) //~ through_a_constant
}
pub fn hands_on_a_constant(n: u32) -> u32 {
    Some(n).map_or(0, TOUCHES) //~ hands_on_a_constant
}
pub fn through_a_pointer(n: u32) -> u32 {
    let f: fn(u32) -> u32 = touches; //~ takes_a_pointer
    f(n) //~ through_a_pointer
}

pub trait Act { fn act(&self) -> u32; }
impl Act for u32 { fn act(&self) -> u32 { touches(*self) } }
pub fn through_an_object(n: u32) -> u32 {
    let o: &dyn Act = &n; //~ makes_an_object
    o.act() //~ through_an_object
}
pub fn hands_on_a_method(n: u32) -> u32 {
    let o: &dyn Act = &n;
    Some(o).map_or(0, <dyn Act as Act>::act) //~ hands_on_a_method
}
pub fn by_type(n: u32) -> u32 { n.act() } //~ by_type
pub fn in_a_closure(n: u32) -> u32 {
    Some(n).map_or(0, |n| {
        touches(n) //~ in_a_closure
    })
}
"#;

#[test]
fn each_way_to_an_effect_is_refused_where_it_stands() {
    use Cause::*;
    let dir = workspace("ways", KERNEL, HELPERS);
    let ran = check(&dir);
    assert_eq!((ran.code, ran.answer()), (1, &Answer::Refused), "{}{}", ran.out, ran.err);
    let here = "k/src/lib.rs";
    for (function, rule, cause, mark) in [
        ("writes", Rule::B, Effect, "writes"),
        ("through_helpers", Rule::B, Effect, "through_helpers"),
        ("on_no_list", Rule::C, UnlistedFunction, "on_no_list"),
        ("assembly", Rule::C, Construct, "assembly"),
        ("writes_a_static", Rule::B, Effect, "writes_a_static"),
        ("reads_a_pointer", Rule::C, Construct, "reads_a_pointer"),
        ("reads_a_foreign_static", Rule::C, NoBody, "reads_a_foreign_static"),
        ("calls_a_foreign_function", Rule::C, NoBody, "calls_a_foreign_function"),
        ("lets_go", Rule::B, Effect, "lets_go"),
        ("drop", Rule::B, Effect, "drop"),
        ("through_a_constant", Rule::B, Effect, "through_a_constant"),
        ("through_a_constant", Rule::C, Construct, "through_a_constant"),
        ("hands_on_a_constant", Rule::B, Effect, "hands_on_a_constant"),
        ("through_a_pointer", Rule::B, Effect, "takes_a_pointer"),
        ("through_a_pointer", Rule::C, Construct, "through_a_pointer"),
        ("through_an_object", Rule::C, Construct, "through_an_object"),
        ("through_an_object", Rule::B, Effect, "makes_an_object"),
        ("hands_on_a_method", Rule::C, Hidden, "hands_on_a_method"),
        ("by_type", Rule::B, Effect, "by_type"),
        ("in_a_closure", Rule::B, Effect, "in_a_closure"),
    ] {
        let (f, at) = (ran.function(function), line(KERNEL, mark));
        assert!(refused_at(f, rule, cause, here, at), "{function}: {rule:?} {cause:?} at line {at}, and not {f:#?}");
        assert!(ran.out.contains(&format!("{here}:{at}: {}: ", f.name)), "{function} at line {at} is not printed in {}", ran.out);
    }
    for function in ["clean", "adds"] {
        assert!(ran.function(function).accepted, "{:#?}", ran.function(function));
    }
    assert!(!dir.join("left-behind").exists());

    // What stands below says where, and how one comes there.
    let f = ran.function("through_helpers");
    let below = f.below.iter().find(|r| r.cause == Effect).unwrap().below.as_ref().unwrap();
    assert_eq!((below.at.file.as_str(), below.at.line), ("h/src/lib.rs", line(HELPERS, "helper")));
    assert_eq!(below.through, ["h::first", "h::second"]);
    // The crate that is no kernel has a function of the same kind, and nothing is said of it.
    assert!(ran.functions().all(|f| last(&f.definition) != "free" && last(&f.definition) != "first"), "{}", ran.out);
    assert!(ran.out.contains("not marked as kernels, and not judged: h\n"), "{}", ran.out);
    // And that there is such a crate is a fault of its own, by the units of Cargo and by what the compiler linked.
    let faults = ran.faults().join("\n");
    assert!(faults.contains("the kernel `k` depends on `h`, which is no kernel") && faults.contains("the kernel `k` has the crate `h` in its program"), "{faults}");
}

#[test]
fn the_same_code_is_refused_in_a_kernel_only() {
    let call = "pub fn f() -> u32 { std::process::id() }\n";
    let dir = workspace("marked", "pub fn g(n: u32) -> u32 { n }\n", call);
    let ran = check(&dir);
    assert_eq!((ran.code, ran.answer()), (0, &Answer::Accepted), "{}{}", ran.out, ran.err);
    // Marking it is all that changes, and Cargo does not take the crate for fresh.
    fs::write(dir.join("tauten.toml"), "kernels = [\"k\", \"h\"]\n").unwrap();
    let ran = check(&dir);
    assert_eq!((ran.code, ran.answer()), (1, &Answer::Refused), "{}{}", ran.out, ran.err);
    assert!(refused_at(ran.function("f"), Rule::C, Cause::UnlistedFunction, "h/src/lib.rs", 1));
    assert!(ran.function("g").accepted);
}

const CLEAN: &str = r#"
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Step { Wait, Go(u32) }
pub fn next(s: Step, list: &[u32]) -> Step {
    match s { Step::Wait => list.iter().copied().max().map_or(Step::Wait, Step::Go), Step::Go(n) => Step::Go(n.saturating_sub(1)) }
}
pub fn join(a: &str, b: &str) -> String { let mut s = String::new(); s.push_str(a); s.push_str(b); s }
"#;

#[test]
fn a_clean_kernel_is_accepted_and_an_empty_one_is_not() {
    // `Step::Go` as a function is a constructor, which is code of the kernel itself.
    let dir = workspace("clean", &CLEAN.replace("#[derive(Debug, Clone", "#[derive(Clone"), "");
    write(&dir, &[("tauten.toml", "kernels = [\"k\"]\n[[waived]]\nfunction = \"k::next\"\nbecause = \"its laws are not what is tried here\"\n")]);
    let ran = check(&dir);
    assert_eq!((ran.code, ran.answer()), (0, &Answer::Accepted), "{}{}", ran.out, ran.err);
    assert!(ran.functions().count() >= 4, "{}", ran.out);
    assert!(ran.functions().all(|f| f.accepted && f.own.is_empty() && f.below.is_empty() && f.signature.is_empty()));
    assert!(ran.out.ends_with("accepted\n"), "{}", ran.out);

    write(&dir, &[("k/src/lib.rs", "pub struct Empty;\n")]);
    let ran = check(&dir);
    assert_eq!((ran.code, ran.answer()), (2, &Answer::NothingJudged(vec!["k".into()])), "{}{}", ran.out, ran.err);
    assert!(ran.out.contains("no answer: no kernel function in k"), "{}", ran.out);

    write(&dir, &[("tauten.toml", "kernels = []\n")]);
    let ran = check(&dir);
    assert_eq!((ran.code, ran.answer()), (2, &Answer::NothingJudged(vec![])), "{}{}", ran.out, ran.err);
}

/// Of each function: what it is known by, the answer, and each reason without its words, in which the paths differ.
fn answers(dir: &Path) -> Vec<(String, bool, Vec<(Rule, Cause, u32)>)> {
    let ran = check(dir);
    let reasons = |f: &Judged| f.own.iter().chain(&f.below).chain(&f.signature).map(|r| (r.rule, r.cause, r.at.line)).collect();
    ran.functions().map(|f| (f.definition.clone(), f.accepted, reasons(f))).collect()
}

#[test]
fn a_kernel_without_the_standard_library_gets_the_same_answers() {
    let text = r#"#![attribute]
extern crate alloc;
use alloc::{string::{String, ToString}, vec::Vec, collections::BTreeMap, format};
use core::cell::Cell;
pub fn collects(list: &[u32]) -> Vec<u32> { let mut v = Vec::new(); for n in list { v.push(*n + 1); } v }
pub fn same(a: &str, b: &str) -> bool { a == b && a.len() == b.len() }
pub fn prints(n: u32) -> String { format!("{n} and {}", n.to_string()) }
pub fn finds(m: &BTreeMap<u32, String>, k: u32) -> Option<&String> { m.get(&k) }
pub fn room(v: &Vec<u32>) -> usize { v.capacity() }
pub fn turned(v: &mut Vec<u32>) { v.reverse() }
pub fn holds(c: &Cell<u32>) -> u32 { c.get() }
pub fn place(a: &u32, b: &u32) -> bool { core::ptr::eq(a, b) }
pub fn sorts(mut v: Vec<u32>) -> Vec<u32> { v.sort_by(|a, b| b.cmp(a)); v }
"#;
    let twin = |name, attribute| answers(&workspace(name, &text.replace("attribute", attribute), ""));
    let (without, with) = (twin("without-std", "no_std"), twin("with-std", "allow(unused_extern_crates)"));
    assert_eq!(without, with);
    let accepted = |name: &str| without.iter().find(|f| f.0 == name).unwrap().1;
    for name in ["collects", "same", "prints", "finds", "sorts"] { assert!(accepted(name), "{name}: {without:#?}") }
    for name in ["room", "turned", "holds", "place"] { assert!(!accepted(name), "{name}") }
}

/// The one difference that is left is in the code and not in the names: with `debug-assertions` the compiler checks a borrow out of a
/// `Box`, but only where the program has a handler for panics, and a library with `no_std` has none while it is compiled. Its check is on no list (#556).
#[test]
fn the_compiler_checks_a_box_only_where_there_is_a_handler_for_panics() {
    let text = "#![attribute]\nextern crate alloc;\npub fn borrows(b: &alloc::boxed::Box<(u32, u32)>) -> u32 { let r = &(**b).1; *r }\n";
    let twin = |name, attribute| {
        let dir = workspace(name, &text.replace("attribute", attribute), "");
        write(&dir, &[("tauten.toml", "kernels = [\"k\"]\n[[released]]\nprofile = \"dev\"\n")]);
        answers(&dir)
    };
    assert_eq!(twin("box-without-std", "no_std"), [("borrows".into(), true, vec![])]);
    assert_eq!(twin("box-with-std", "allow(unused_extern_crates)"), [("borrows".into(), false, vec![(Rule::C, Cause::Construct, 3)])]);
}

#[test]
fn every_run_reads_the_kernels_again() {
    let dir = workspace("facts", "pub fn g(n: u32) -> u32 { n }\n", "");
    let first = check(&dir);
    assert_eq!(first.code, 0, "{}{}", first.out, first.err);
    let file = fs::read_dir(dir.join("target/tauten/builds/0/facts")).unwrap().map(|e| e.unwrap().path()).find(|p| p.extension().unwrap() == "facts").unwrap();
    let whole = fs::read(&file).unwrap();
    fs::write(&file, &whole[..whole.len() / 2]).unwrap();
    fs::write(file.with_file_name("another.facts"), &whole).unwrap();
    let ran = check(&dir);
    assert!(ran.code == 0 && fs::read(&file).unwrap() == whole && !file.with_file_name("another.facts").exists(), "{}{}", ran.out, ran.err);
    assert_eq!(first.builds, ran.builds);
}

fn released(all: &[&str]) -> String { all.iter().map(|r| format!("[[released]]\n{r}\n")).collect() }

/// A kernel in which each build has a function of its own.
const TWO: &str = "pub fn g(n: u32) -> u32 { n }\n#[cfg(feature = \"more\")]\npub fn writes() { let _ = std::fs::write(\"x\", \"x\"); }\n";

fn with_a_program(name: &str) -> PathBuf {
    let dir = directory(name);
    write(&dir, &[
        ("Cargo.toml", &format!("{CHECKED}[profile.quick]\ninherits = \"release\"\noverflow-checks = false\n[workspace]\nresolver = \"3\"\nmembers = [\"k\", \"app\"]\n")),
        ("tauten.toml", "kernels = [\"k\"]\n"),
        ("k/Cargo.toml", &manifest("k", "[features]\nmore = []\n")),
        ("k/src/lib.rs", TWO),
        ("app/Cargo.toml", &manifest("app", "[features]\nmore = [\"k/more\"]\n[dependencies]\nk = { path = \"../k\" }\n")),
        // What is no kernel is not compiled, so that it cannot is not seen.
        ("app/src/main.rs", "fn main() { nothing of this is Rust }\n"),
    ]);
    dir
}

#[test]
fn each_build_that_is_released_is_judged_as_itself() {
    let dir = with_a_program("released");
    let ran = check(&dir);
    assert_eq!((ran.code, ran.builds.len()), (0, 1), "{}{}", ran.out, ran.err);
    assert_eq!(ran.builds[0].0, ["the program `app` of `app`, profile release"]);
    let plain = ran.builds[0].1.clone();

    let all = released(&["package = \"app\"\nbinary = \"app\"", "package = \"app\"\nbinary = \"app\"\nfeatures = [\"more\"]", "package = \"k\""]);
    write(&dir, &[("tauten.toml", &format!("kernels = [\"k\"]\n{all}"))]);
    let ran = check(&dir);
    assert_eq!(ran.code, 1, "{}{}", ran.out, ran.err);
    let builds: Vec<_> = ran.builds.iter().map(|b| (b.0.len(), b.1 == plain, b.2.clone())).collect();
    // The library by itself is compiled as it is for the program, so the two are one build.
    assert_eq!(builds, [(2, true, Answer::Accepted), (1, false, Answer::Refused)], "{}", ran.out);
    assert!(ran.out.contains("build 2 of 2: the program `app` of `app`, profile release, features more\n  kernels: `k` for ") && ran.out.contains(", features more, overflow checks on, panic unwind"), "{}", ran.out);
}

#[test]
fn a_build_that_nobody_can_judge_is_refused() {
    let dir = with_a_program("unfit");
    let judge = |released: &str| {
        write(&dir, &[("tauten.toml", &format!("kernels = [\"k\"]\n{released}"))]);
        check(&dir)
    };
    let ran = judge(&released(&["package = \"app\"\nbinary = \"app\"\nprofile = \"quick\""]));
    assert!(ran.code == 1 && ran.faults().iter().any(|f| f.contains("the kernel `k` is built without overflow checks")), "{}{}", ran.out, ran.err);
    for (released, why) in [("package = \"q\"", "which the workspace has not"), ("package = \"app\"\nbinary = \"q\"", "has no program `q`"), ("binary = \"app\"", "and not its package"), ("package = \"k\"\nflags = 1", "unknown field")] {
        let ran = judge(&format!("[[released]]\n{released}\n"));
        assert!(ran.code == 2 && ran.result.is_none() && ran.err.contains(why), "{}{}", ran.out, ran.err);
    }
    // A kernel that is in nothing that is released.
    write(&dir, &[("app/Cargo.toml", &manifest("app", ""))]);
    let ran = judge("");
    assert!(ran.code == 1 && ran.faults().iter().any(|f| f.contains("the kernel `k` is a part of no artifact that is released")), "{}{}", ran.out, ran.err);
}

#[test]
fn nothing_stands_between_cargo_and_the_compiler() {
    let dir = workspace("between", "pub fn g(n: u32) -> u32 { n }\n", "");
    let ran = check_with(&dir, &[("RUSTC_WRAPPER", "env")]);
    assert!(ran.code == 1 && ran.faults().iter().any(|f| f.contains("the build goes through `RUSTC_WRAPPER`")), "{}{}", ran.out, ran.err);
    for key in ["rustc-wrapper", "rustc-workspace-wrapper"] {
        write(&dir, &[(".cargo/config.toml", &format!("[build]\n{key} = \"env\"\n"))]);
        let ran = check(&dir);
        assert!(ran.code != 0 && (ran.code == 2 || ran.faults().iter().any(|f| f.contains(&format!("the build goes through `build.{key}`")))), "{}{}", ran.out, ran.err);
    }
}

#[test]
fn what_cannot_be_read_is_no_answer() {
    let dir = workspace("broken", "pub fn g(n: u32) -> u32 { m }\n", "");
    let ran = check(&dir);
    assert!(ran.code == 2 && ran.result.is_none() && ran.err.contains("cannot find value `m`"), "{}{}", ran.out, ran.err);
    for (policy, why) in [("kernels = [\"q\"]\n", "has no package `q`"), ("kernels = [\"k\"]\nkernel = 1\n", "unknown field"), ("", "missing field")] {
        write(&dir, &[("k/src/lib.rs", "pub fn g(n: u32) -> u32 { n }\n"), ("tauten.toml", policy)]);
        let ran = check(&dir);
        assert!(ran.code == 2 && ran.result.is_none() && ran.err.contains(why), "{}{}", ran.out, ran.err);
    }
    fs::remove_file(dir.join("tauten.toml")).unwrap();
    assert_eq!(check(&dir).code, 2);
}
