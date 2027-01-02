//! Which functions of a kernel owe a law, what counts as one, and what a waiver does.
mod common;
use common::{Ran, check, directory, write};
use std::path::{Path, PathBuf};
use tauten_rules::{Answer, State};

const MANIFEST: &str = "[package]\nname = \"k\"\nversion = \"0.0.0\"\nedition = \"2024\"\n[workspace]\n[lints.rust]\nunexpected_cfgs = { level = \"warn\", check-cfg = [\"cfg(tauten_reader)\"] }\n";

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
    let expected = ["Wall::is_empty", "behind_a_reference", "by_a_parameter", "door", "in_a_box", "in_a_field", "in_a_tuple", "maybe", "open", "shown::again", "tries", "yes"];
    let mut owes: Vec<&str> = ran.owed[0].owes.iter().map(|o| o.name.as_str()).collect();
    owes.sort_unstable();
    assert_eq!(owes, expected);
    assert!(ran.owed[0].owes.iter().all(|o| o.state == State::OwesALaw && ran.out.contains(&format!("{}: {}: {}: OWES A LAW", o.at, o.function, o.choice))), "{}", ran.out);
    // The collection that nobody looked into is said.
    let nothing = |name: &str| ran.owed[0].nothing.iter().find(|(f, _)| f == name).map(|(_, stopped)| stopped.len());
    for name in ["k::number", "k::one", "k::count", "k::reads", "k::uses"] {
        assert_eq!(nothing(name), Some(0), "{name}: {:#?}", ran.owed[0].nothing);
    }
    assert_eq!(nothing("k::many"), Some(1), "{:#?}", ran.owed[0].nothing);
    assert_eq!(ran.owed[0].nothing.len(), 6, "{:#?}", ran.owed[0].nothing);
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
