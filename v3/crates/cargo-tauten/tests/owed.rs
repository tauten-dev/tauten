//! Which functions of a kernel owe a law, what counts as one, and what a waiver does.
mod common;
use common::{CHECKED, Ran, check, directory, write};
use std::path::{Path, PathBuf};
use tauten_rules::{Answer, State};

const MANIFEST: &str = "[package]\nname = \"k\"\nversion = \"0.0.0\"\nedition = \"2024\"\n[profile.release]\noverflow-checks = true\n[workspace]\n[lints.rust]\nunexpected_cfgs = { level = \"warn\", check-cfg = [\"cfg(tauten_reader)\"] }\n";

fn kernel(name: &str, text: &str) -> PathBuf {
    let dir = directory(name);
    write(&dir, &[("Cargo.toml", MANIFEST), ("tauten.toml", "kernels = [\"k\"]\n"), ("src/lib.rs", text)]);
    dir
}

fn again(dir: &Path, text: &str, waivers: &str) -> Ran {
    write(dir, &[("src/lib.rs", text), ("tauten.toml", &format!("kernels = [\"k\"]\n{waivers}"))]);
    check(dir)
}

fn waiver(function: &str, because: &str) -> String { format!("[[waived]]\nfunction = \"{function}\"\nbecause = \"{because}\"\n") }

const MARK: &str = "#[cfg_attr(tauten_reader, tauten::law)]";

#[test]
fn what_another_crate_can_call_and_answers_with_a_choice_owes_a_law() {
    let text = r#"
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Door { Shut, Open }
pub enum Only { One(u32) }
pub struct Wall { pub doors: u32, last: Door }
pub struct Count(pub u32);
pub fn yes(n: u32) -> bool { n > 1 }
pub fn door(n: u32) -> Door { if n > 1 { Door::Open } else { Door::Shut } }
pub fn maybe(n: u32) -> Option<u32> { n.checked_add(1) }
pub fn tries(n: u32) -> Result<u32, ()> { if n > 1 { Ok(n) } else { Err(()) } }
pub fn in_a_tuple(n: u32) -> (u32, bool) { (n, n > 1) }
pub fn in_a_field(n: u32) -> Wall { Wall { doors: n, last: Door::Shut } }
pub fn in_a_box(n: u32) -> Box<bool> { Box::new(n > 1) }
pub fn behind_a_reference(w: &Wall) -> &Door { &w.last }
pub fn by_a_parameter(w: &mut Wall) { w.last = Door::Open; }
pub fn open<T>(t: T) -> T { t }
impl Wall { pub fn is_empty(&self) -> bool { self.doors == 0 } }

pub fn number(n: u32) -> u32 { n / 2 }
pub fn one(n: u32) -> Only { Only::One(n) }
pub fn count(w: &mut Count) { w.0 = 1; }
pub fn reads(d: &Door) -> u32 { match d { Door::Shut => 0, Door::Open => 1 } }
pub fn many(n: u32) -> Vec<bool> { let mut v = Vec::new(); v.push(n > 1); v }
fn hidden(n: u32) -> bool { n > 1 }
pub(crate) fn inside(n: u32) -> bool { hidden(n) }
mod private { pub fn unreachable(n: u32) -> bool { super::inside(n) } }
pub fn uses(n: u32) -> u32 { if private::unreachable(n) { 1 } else { 0 } }
mod shown { pub fn again(n: u32) -> bool { n > 1 } }
pub use shown::again;
"#;
    let ran = check(&kernel("owes", text));
    assert_eq!((ran.code, ran.answer()), (1, &Answer::Refused), "{}{}", ran.out, ran.err);
    let expected = ["Wall::is_empty", "behind_a_reference", "by_a_parameter", "door", "in_a_box", "in_a_field", "in_a_tuple", "many", "maybe", "open", "shown::again", "tries", "yes"];
    let mut owes: Vec<&str> = ran.owed[0].owes.iter().map(|o| o.name.as_str()).collect();
    owes.sort_unstable();
    assert_eq!(owes, expected);
    assert!(ran.owed[0].owes.iter().all(|o| o.state == State::OwesALaw && ran.out.contains(&format!("{}: {}: {}: OWES A LAW", o.at, o.function, o.choice))), "{}", ran.out);
    // Whoever owes nothing is named, and why.
    let nothing = |name: &str| ran.owed[0].nothing.iter().find(|(f, _)| f == name).map_or("", |(_, why)| why);
    for name in ["k::number", "k::one", "k::count", "k::reads", "k::uses"] {
        assert_eq!(nothing(name), "no choice stands in its answer", "{name}: {:#?}", ran.owed[0].nothing);
    }
    for name in ["k::hidden", "k::inside", "k::private::unreachable"] {
        assert_eq!(nothing(name), "no other crate can call it", "{name}: {:#?}", ran.owed[0].nothing);
    }
    assert!(nothing("k::<Door as std::cmp::PartialEq>::eq").contains("derive"), "{:#?}", ran.owed[0].nothing);
}

/// What owes a law in this text, and no more.
fn owing(name: &str, text: &str) -> Vec<String> {
    let ran = check(&kernel(name, text));
    let mut all: Vec<String> = ran.owed[0].owes.iter().map(|o| o.name.clone()).collect();
    all.sort();
    all
}

#[test]
fn whatever_leaves_the_crate_owes_a_law() {
    // Behind an opaque type, and a trait that nobody can name.
    let hidden = "pub trait T { fn ok(&self) -> bool; }\nstruct H(u32);\nimpl T for H { fn ok(&self) -> bool { self.0 == 5 } }\n";
    assert_eq!(owing("opaque", &format!("{hidden}pub fn make(a: u32) -> impl T {{ H(a) }}\n")), ["<H as T>::ok"]);
    assert_eq!(owing("trait", "mod p { pub trait T { fn ok(&self) -> bool; } }\nimpl p::T for u32 { fn ok(&self) -> bool { *self == 5 } }\n"), ["<impl p::T for u32>::ok"]);
    // A type that nobody can name, and whoever gets one can call its methods.
    assert_eq!(owing("unnamed", "mod p { pub struct H(pub u32); impl H { pub fn ok(&self) -> bool { self.0 == 5 } } }\npub fn make(a: u32) -> p::H { p::H(a) }\n"), ["p::H::ok"]);
    // As a value: in a constant, a field, an array, and an argument. A closure of a function is a part of it.
    let inner = "fn inner(n: u32) -> bool { n == 5 }\n";
    for (n, out) in ["pub const G: fn(u32) -> bool = inner;", "pub struct O { pub f: fn(u32) -> bool }\npub static G: O = O { f: inner };", "pub const G: [fn(u32) -> bool; 1] = [inner];", "pub fn f(n: Option<u32>) -> u32 { n.map(inner).map_or(0, |_| 1) }"].iter().enumerate() {
        assert_eq!(owing(&format!("value-{n}"), &format!("{inner}{out}\n")), ["inner"], "{out}");
    }
    assert_eq!(owing("closure", "pub const G: fn(u32) -> bool = |n| n == 5;\n"), ["G::{closure#0}"]);
    assert_eq!(owing("part", "pub fn f(n: Option<u32>) -> u32 { n.map(|n| n == 5).map_or(0, |_| 1) }\n"), [""; 0]);
    // A function that is only called goes nowhere.
    assert_eq!(owing("called", &format!("{inner}pub fn f(n: u32) -> u32 {{ if inner(n) {{ 1 }} else {{ 0 }} }}\n")), [""; 0]);
}

#[test]
fn a_choice_is_found_wherever_it_stands_in_a_type() {
    let text = "
pub enum Door { Open, Shut }
pub struct Row { pub first: (u8, Door) }
pub fn a(n: u32) -> core::cmp::Reverse<bool> { core::cmp::Reverse(n > 3) }
pub fn b(n: u32) -> core::ops::Range<bool> { false..(n > 3) }
pub fn c(n: u32) -> [bool; 1] { [n > 3] }
pub fn d(out: &mut [Door; 1]) { out[0] = Door::Open; }
pub fn e(r: [Row; 2]) -> [Row; 2] { r }
pub fn f(w: &[bool]) -> &[bool] { w }
pub fn g() -> core::marker::PhantomData<bool> { core::marker::PhantomData }
pub fn no(n: u32) -> [(u8, core::cmp::Reverse<u32>); 1] { [(0, core::cmp::Reverse(n))] }
";
    assert_eq!(owing("places", text), ["a", "b", "c", "d", "e", "f", "g"]);
}

#[test]
fn an_effect_in_a_closure_of_a_constant_is_refused() {
    let ran = check(&kernel("constant-effect", "pub const G: fn() = || { let _ = std::fs::write(\"x\", \"x\"); };\npub fn id(n: u32) -> u32 { n }\n"));
    assert_eq!((ran.code, ran.answer()), (1, &Answer::Refused), "{}{}", ran.out, ran.err);
    assert!(ran.out.contains("G::{closure#0}: `std::fs::write` has the effect `fs_write` (rule B)"), "{}", ran.out);
}

#[test]
fn a_kernel_has_no_source_that_its_package_does_not_have() {
    let dir = kernel("script", SUBJECT);
    let dir2 = dir.join("outside");
    write(&dir, &[("build.rs", "fn main() {}\n")]);
    let ran = check(&dir);
    assert!(ran.code == 1 && ran.faults().iter().any(|f| f.contains("`k` has a build script")), "{:?}", ran.faults());
    write(&dir2, &[("Cargo.toml", &format!("{CHECKED}[workspace]\nmembers = [\"k\"]\n")), ("k/Cargo.toml", &MANIFEST.replace("[profile.release]\noverflow-checks = true\n[workspace]\n", "")), ("tauten.toml", "kernels = [\"k\"]\n"), ("k/src/lib.rs", "#[path = \"../../more.rs\"] pub mod more;\n"), ("more.rs", "pub fn n(n: u32) -> u32 { n }\n")]);
    let ran = check(&dir2);
    assert!(ran.code == 1 && ran.faults().iter().any(|f| f.contains("no source of its package")), "{:?}", ran.faults());
}

const SUBJECT: &str = "pub fn over(n: u32) -> bool { n > 1 }\n";

#[test]
fn a_law_counts_for_the_functions_that_it_calls() {
    let law = |body: &str| format!("{SUBJECT}{MARK}\npub fn over_is_right(n: u32) -> bool {{ {body} }}\n");
    let dir = kernel("law", SUBJECT);
    let owes = Some(&State::OwesALaw);
    let ran = check(&dir);
    assert_eq!((ran.code, ran.state("over")), (1, owes), "{}{}", ran.out, ran.err);

    let ran = again(&dir, &law("over(n) == (n >= 2)"), "");
    assert_eq!((ran.code, ran.state("over"), ran.faults().len()), (0, Some(&State::Law(vec!["over_is_right".into()])), 0), "{}{}", ran.out, ran.err);
    // The law is a statement, and owes none itself.
    assert_eq!(ran.state("over_is_right"), None);

    // The same without the mark: two functions that owe a law.
    let ran = again(&dir, &law("over(n) == (n >= 2)").replace(MARK, ""), "");
    assert_eq!((ran.code, ran.state("over"), ran.state("over_is_right")), (1, owes, owes), "{}", ran.out);

    // Its name says what it is about, and it calls nothing.
    let ran = again(&dir, &law("n >= 2 || n < 2"), "");
    assert_eq!((ran.code, ran.state("over")), (1, owes), "{}", ran.out);
    assert!(ran.faults()[0].contains("calls no function of this crate"), "{:?}", ran.faults());

    // It names the function and does not call it.
    let ran = again(&dir, &law("let f: fn(u32) -> bool = over; let _ = f; n >= 2 || n < 2"), "");
    assert_eq!((ran.code, ran.state("over")), (1, owes), "{}", ran.out);

    // It calls another function, which calls this one.
    let through = format!("{}pub fn next(n: u32) -> u32 {{ if over(n) {{ 1 }} else {{ 0 }} }}\n", law("next(n) < 2"));
    let ran = again(&dir, &through, "");
    assert_eq!((ran.code, ran.state("over")), (1, owes), "{}", ran.out);

    // In a closure it calls it too.
    let ran = again(&dir, &law("[n].iter().all(|n| over(*n) == (*n >= 2))"), "");
    assert_eq!(ran.state("over"), Some(&State::Law(vec!["over_is_right".into()])), "{}", ran.out);
}

#[test]
fn a_law_is_about_what_owes_one_and_has_a_name_of_its_own() {
    let law = |name: &str, body: &str| format!("{MARK}\npub fn {name}(n: u32) -> bool {{ {body} }}\n");
    let ran = check(&kernel("about", &format!("{SUBJECT}pub fn tag(n: u32) -> u32 {{ n }}\n{}", law("l", "tag(n) == n && over(n) == (n >= 2)"))));
    assert_eq!(ran.owed[0].laws[0].about.iter().map(|a| a.name.as_str()).collect::<Vec<_>>(), ["over"]);
    // And if nothing that it calls owes one, about all of that.
    let ran = check(&kernel("about-tag", &format!("pub fn tag(n: u32) -> u32 {{ n }}\n{}", law("l", "tag(n) == n"))));
    assert_eq!(ran.owed[0].laws[0].about.len(), 1);
    let ran = check(&kernel("alike", &format!("{SUBJECT}const _: () = {{ {} }};\nconst _: () = {{ {} }};\n", law("l", "over(n)"), law("l", "over(n)"))));
    assert!(ran.code == 1 && ran.faults().iter().any(|f| f.contains("two laws have the name `_::l`")), "{:?}", ran.faults());
}

#[test]
fn a_mark_on_what_is_no_law_is_a_fault() {
    for (name, text, why) in [
        ("no-bool", format!("{MARK} pub fn l(n: u32) -> u32 {{ over(n) as u32 }}\n"), "does not answer with a `bool`"),
        ("open", format!("{MARK} pub fn l<T: Copy>(t: T, n: u32) -> bool {{ let _ = t; over(n) }}\n"), "open parameter"),
        ("unique", format!("{MARK} pub fn l(n: &mut u32) -> bool {{ over(*n) }}\n"), "unique reference"),
        ("used", format!("{MARK} pub fn l(n: u32) -> bool {{ over(n) }}\npub fn user(n: u32) -> u32 {{ if l(n) {{ 1 }} else {{ 0 }} }}\n"), "`user` leads to it"),
    ] {
        let ran = check(&kernel(&format!("fault-{name}"), &format!("{SUBJECT}{text}")));
        assert_eq!((ran.code, ran.state("over")), (1, Some(&State::OwesALaw)), "{name}: {}{}", ran.out, ran.err);
        assert!(ran.faults().iter().any(|f| f.contains(why)), "{name}: {:?}", ran.faults());
    }
}

#[test]
fn a_waiver_is_written_named_and_counted() {
    let dir = kernel("waived", SUBJECT);
    let ran = again(&dir, SUBJECT, &waiver("k::over", "it is an example"));
    assert_eq!((ran.code, ran.state("over")), (0, Some(&State::Waived("it is an example".into()))), "{}{}", ran.out, ran.err);
    assert!(ran.out.contains("k::over: the answer is `bool`: waived: it is an example") && ran.out.contains("0 have one, 1 waived, 0 without"), "{}", ran.out);

    for (waivers, why) in [
        (waiver("k::under", "x") + &waiver("k::over", "x"), "no function with this name owes a law"),
        (waiver("over", "x") + &waiver("k::over", "x"), "no function with this name owes a law"),
        (waiver("k::over", "x") + &waiver("k::over", "y"), "there are two"),
        (waiver("k::over", "  "), "it gives no reason"),
    ] {
        let ran = again(&dir, SUBJECT, &waivers);
        assert_eq!(ran.code, 1, "{waivers}: {}{}", ran.out, ran.err);
        assert!(ran.faults().len() == 1 && ran.faults()[0].contains(why) && ran.out.contains(why), "{waivers}: {:?}", ran.faults());
    }
    let ran = again(&dir, SUBJECT, "[[waived]]\nfunction = \"k::over\"\n");
    assert!(ran.code == 2 && ran.err.contains("because"), "{}{}", ran.out, ran.err);
}
