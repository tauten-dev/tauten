#!/usr/bin/env python3
"""Small kernels, each with the answer that `cargo tauten test` has to give. Started by check.sh, in the image.

  cases.py [--on PROGRAM] [--show] [PATTERN...]
  cases.py --many NUMBER SECONDS      one kernel with so many functions, each with its law, and the time that it may take

Each case has the number of the issue that it comes from, and `own` if it stands in none: a further member of the class. A kernel that
is red has to say why, and the words are in the case: red for another reason is no answer. In a source, `@L` is the mark of a law,
`@X` tells the verifier not to look into what follows, and `@S[..]` is a specification. --on takes another program than the one that
was built here, --show prints what each case said.
"""
import json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = os.path.join(HERE, "..", "target", "cases")
MANIFEST = '[package]\nname = "k"\nversion = "0.0.0"\nedition = "2024"\npublish = false\n[lints.rust]\nunexpected_cfgs = "allow"\n'
# A verdict is about the build that is released, and the verifier reasons about a program that panics where a number does not fit.
ROOT = '[profile.release]\noverflow-checks = true\n[workspace]\n'
CASES = []

def written(text):
    text = text.replace("@L", "#[cfg_attr(tauten_reader, tauten::law)]").replace("@X", "#[cfg_attr(verus_keep_ghost, verifier::external_body)]")
    return re.sub(r"@S\[(.*?)\]@", r"#[cfg_attr(verus_keep_ghost, verus_spec(\1))]", text, flags=re.S)

def waive(*names): return "".join('[[waived]]\nfunction = "%s"\nbecause = "it is tried here"\n' % n for n in names)

def case(issue, name, source, *says, green=False, waived=(), own=False, files=None, manifest="", never=(), command="test", status=None, mixed=False):
    """`says`: what the answer has to hold. `never`: what it may not. `mixed`: one build is green and another one red."""
    files = {"src/lib.rs": source, "Cargo.toml": MANIFEST + manifest + ROOT, "tauten.toml": 'kernels = ["k"]\n' + waive(*waived)} | (files or {})
    CASES.append(dict(issue=issue, name=name, files=files, says=says, never=never, green=green, own=own, mixed=mixed, command=command, status=0 if green else 1 if status is None else status))

def red(issue, name, source, *says, **more): case(issue, name, source, *says, **more)
def green(issue, name, source, *says, **more): case(issue, name, source, *says, green=True, **more)

# One function and its law, which hold.
LAW = "@L\npub fn l(x: u32) -> bool { f(x) == (x >= 4) }\n"
GOOD = "pub fn f(x: u32) -> bool { x > 3 }\n" + LAW
ANOTHER = "is another one in "
COPY = ANOTHER + "the copy for the verifier"
FALSE = "the law is not shown"  # in the build that is judged: the verifier has that one
PLACE = "so the program depends on where that happens"
CONDITION = "only the verifier or the reader sets it"
NOTHING = "the law does not depend on the answer of "

# A: the verifier reads the program that is built.
ASK = "macro_rules! ask { ($c:ident, $($a:tt)*) => { $c!($($a)*) } }\n"
red(587, "a condition through a macro", ASK + "pub fn f(x: u32) -> bool { if ask!(cfg, debug_assertions) { x > 3 } else { true } }\n" + LAW, FALSE)
red(587, "a condition of the verifier through a macro", ASK + "pub fn f(x: u32) -> bool { if ask!(cfg, verus_keep_ghost_body) { x > 3 } else { true } }\n" + LAW, CONDITION)
green(587, "a condition on an item through a macro", "macro_rules! on { ($c:ident, $a:ident, $($i:item)*) => { $(#[$c($a)] $i)* } }\nmod p { on!(cfg, debug_assertions, pub const K: u32 = 3;); }\n" + GOOD)
red(587, "a condition on a statement through a macro", "macro_rules! on { ($c:ident, $x:ident, $a:ident) => { #[$c(not($a))] let $x = 9u32; } }\npub fn f(x: u32) -> bool { on!(cfg, x, debug_assertions); x > 3 }\n" + LAW, FALSE)
TEST = "#![allow(explicit_builtin_cfgs_in_flags)]\npub fn f(x: u32) -> bool {\n #[cfg(test)]\n let x = 9u32;\n x > 3 }\n" + LAW
red(587, "a build script sets the condition of tests", TEST, "has a build script", files={"build.rs": 'fn main() { println!("cargo::rustc-cfg=test"); }\n'})
red(587, "a flag sets the condition of tests", TEST, FALSE, files={".cargo/config.toml": '[build]\nrustflags = ["--cfg", "test"]\n'})
green(587, "a module for tests", GOOD + "#[cfg(test)]\nmod tests {\n use super::*;\n #[test]\n fn t() { assert!(l(3)); }\n}\n")
green(587, "a body that is another one in tests", TEST, own=True)
green(587, "a body that asks how a panic ends", 'pub fn f(x: u32) -> bool { if cfg!(panic = "abort") { true } else { x > 3 } }\n' + LAW, "panic unwind", own=True)
green(587, "a condition on the system", "#[cfg(unix)]\npub fn g(x: u32) -> u32 { x }\n" + GOOD, own=True)
green(587, "a condition on the target through a macro", ASK + 'pub fn f(x: u32) -> bool { if ask!(cfg, target_os = "linux") { x > 3 } else { true } }\n' + LAW, own=True)
red(587, "a condition of the verifier on the crate", "#![cfg_attr(verus_only, allow(unused_variables))]\n" + GOOD, CONDITION, own=True)
red(587, "an annotation that says more than one thing", GOOD + "#[cfg_attr(verus_keep_ghost, verifier::external_body, allow(unused))]\npub fn g(x: u32) -> u32 { x }\n", CONDITION, own=True)
red(587, "the library of the verifier is the crate itself", "extern crate self as vstd;\n" + GOOD, "a crate has the name of the library of the verifier", own=True)

COLUMN = "pub fn f(x: u32) -> bool { if column!() == 31 { true } else { x > 3 } }\n"
red(588, "a function that asks for its column", COLUMN + LAW, "column!: not allowed", PLACE)
red(588, "a constant that asks for its column", "pub const K: u32 = if column!() == 23 { 0 } else { 3 };\npub fn f(x: u32) -> bool { x > K }\n" + LAW, "column!: not allowed")
red(588, "the column through a macro", ASK + "pub fn f(x: u32) -> bool { ask!(column,) > 90 || x > 3 }\n" + LAW, "column!: not allowed", own=True)
red(588, "the column as the length of an array", "pub fn f(x: u32) -> bool { let a = [0u8; column!() as usize]; if a.len() > 90 { true } else { x > 3 } }\n" + LAW, "column!: not allowed", own=True)
green(588, "constants in types and in patterns", "pub trait T { fn n(&self) -> u32; }\nimpl T for [u32; 2 + 1] { fn n(&self) -> u32 { self[0] } }\nconst A: usize = 2;\nconst fn up(x: usize) -> usize { x + 1 }\npub fn make(x: u32) -> impl T { [x; up(A)] }\nconst K: u32 = 2 + 1;\npub fn f(x: u32) -> bool { match x { 0..=K => false, _ => true } }\n" + LAW, own=True)
red(588, "the line stays what it is", "pub fn f(x: u32) -> bool { x > line!() + 2 }\n" + LAW, "line!: not allowed", own=True)

red(589, "a pattern becomes a constant", "mod p { const OPEN: u8 = 1; pub fn is_open(x: u8) -> bool { x == OPEN } }\nuse p::*;\npub fn allow(door: u8) -> bool { match door { OPEN => true, _ => false } }\n@L\npub fn only_open(door: u8) -> bool { allow(door) == is_open(door) && allow(door) == (door == 1) }\n", "`allow` " + COPY)
red(589, "a function takes the place of `Some`", "mod p { #[allow(non_snake_case)] fn Some(x: u32) -> Option<u32> { if x < 1 { None } else { None } }\n pub fn go(x: u32) -> Option<u32> { Some(x) } }\npub mod q { use super::p::*;\n pub fn f(x: u32) -> Option<u32> { Some(x) }\n pub fn g(x: u32) -> Option<u32> { go(x) } }\n@L\npub fn l(x: u32) -> bool { q::f(x).is_none() && q::g(x).is_none() }\n", "`q::f` " + COPY)
red(597, "a constant takes the place of a variant", "#[derive(Clone, Copy)]\npub enum Decision { Allow, Deny }\nuse Decision::*;\nmod p { use super::Decision;\n #[allow(non_upper_case_globals)] const Deny: Decision = Decision::Allow;\n pub fn usual() -> Decision { Deny } }\npub fn f(x: u32) -> Decision { use p::*; let _ = usual(); if x > 3 { Allow } else { Deny } }\n@L\npub fn l(x: u32) -> bool { matches!(f(x), Decision::Allow) }\n", "`f` " + COPY)
red(597, "a field hides the one behind `Deref`", "mod p { use core::ops::Deref as AsInner;\n #[derive(Clone, Copy)] pub struct Inner { pub x: u32 }\n #[derive(Clone, Copy)] pub struct Wrapper { x: u32, inner: Inner }\n impl Wrapper { pub fn new(x: u32) -> Wrapper { Wrapper { x, inner: Inner { x: 9 } } }\n  pub fn own(&self) -> u32 { self.x } }\n impl AsInner for Wrapper { type Target = Inner; fn deref(&self) -> &Inner { &self.inner } } }\npub fn f(x: u32) -> bool { let a = p::Wrapper::new(x); a.x > 3 }\n" + LAW, "`f` " + COPY)
red(589, "a constructor takes the place of a function", "mod p { #[derive(Clone, Copy)] pub struct W(u32); impl W { pub fn of(x: u32) -> W { W(x) } pub fn get(self) -> u32 { self.0 } } }\nmod q { #[allow(non_snake_case)] pub fn W(x: u32) -> u32 { x + 0 } }\nuse p::*; use q::*;\npub fn f(x: u32) -> bool { let _ = p::W::of(x).get(); W(x) > 3 }\n" + LAW, "the copy for the verifier", own=True)
red(589, "a private function takes the place of another one", "mod p { fn limit() -> u32 { 3 } pub fn low(x: u32) -> bool { x > limit() } }\nmod q { pub fn limit() -> u32 { 9 } }\nuse p::*; use q::*;\npub fn f(x: u32) -> bool { let _ = low(x); x > limit() }\n" + LAW, "the copy for the verifier", own=True)

LIMIT = "mod limit;\nuse limit::LIMIT;\npub fn f(x: u32) -> bool { x > LIMIT }\n" + LAW
def script(asks): return 'fn main() { let n = if %s { 0 } else { 3 }; std::fs::write("src/limit.rs", format!("pub const LIMIT: u32 = {n};\\n")).unwrap(); }\n' % asks
red(590, "a build script asks for the profile", LIMIT, "the kernel `k` has a build script", files={"src/limit.rs": "pub const LIMIT: u32 = 3;\n", "build.rs": script('std::env::var("PROFILE").unwrap() == "release"')})
red(590, "a build script asks for a file", LIMIT, "the kernel `k` has a build script", files={"src/limit.rs": "pub const LIMIT: u32 = 3;\n", "build.rs": script('std::path::Path::new("/open").exists()')})
red(590, "a source that a build writes", "pub mod limit { include!(concat!(env!(\"OUT_DIR\"), \"/limit.rs\")); }\npub fn f(x: u32) -> bool { x > limit::LIMIT }\n" + LAW, "the kernel `k` has a build script", own=True, files={"build.rs": 'fn main() { let d = std::env::var("OUT_DIR").unwrap(); std::fs::write(format!("{d}/limit.rs"), "pub const LIMIT: u32 = 3;").unwrap(); }\n'})
red(590, "a source beside the package", LIMIT.replace("mod limit;", '#[path = "../../beside.rs"] mod limit;'), "which is no source of its package", own=True, files={"Cargo.toml": ROOT + 'members = ["k"]\nresolver = "3"\n', "k/Cargo.toml": MANIFEST, "k/src/lib.rs": LIMIT.replace("mod limit;", '#[path = "../../beside.rs"] mod limit;'), "beside.rs": "pub const LIMIT: u32 = 3;\n"})

LIVE = '[features]\ndefault = ["live"]\nlive = []\n'
ON = 'macro_rules! on { ($c:ident, $n:literal, $($s:tt)*) => { #[$c(feature = $n)] { $($s)* } } }\n'
red(597, "a feature that is on returns early", ON + 'pub fn f(x: u32) -> bool { on!(cfg, "live", if x == 0 { return true; }); x > 3 }\n' + LAW, "features default live", "NOT CONCLUDED: k::f by k::l", manifest=LIVE)
green(597, "a feature that adds a function", GOOD + '#[cfg(feature = "live")]\npub fn g(x: u32) -> u32 { x }\n', "`k` for x86_64-unknown-linux-gnu, features default live", manifest=LIVE + "more = []\n")
green(597, "a feature that is off changes a constant", '#[cfg(feature = "wide")] const K: u32 = 9;\n#[cfg(not(feature = "wide"))] const K: u32 = 3;\npub fn f(x: u32) -> bool { x > K }\n' + LAW, "no feature", manifest="[features]\nwide = []\n", own=True)
green(597, "a feature that is off changes a type", '#[cfg(feature = "wide")] pub type N = u64;\n#[cfg(not(feature = "wide"))] pub type N = u32;\npub fn f(x: N) -> bool { x > 3 }\n@L\npub fn l(x: N) -> bool { f(x) == (x >= 4) }\n', "no feature", manifest="[features]\nwide = []\n", own=True)

FOUR = "[features]\na = []\nb = []\nc = []\nd = []\n"
green(597, "two features of four together", 'pub fn f(x: u32) -> bool { if cfg!(all(feature = "a", feature = "\\x62", not(any(feature = "c", feature = "d")))) { true } else { x > 3 } }\n' + LAW, "no feature", manifest=FOUR, own=True)
green(597, "more features than are tried", "".join(f'#[cfg(feature = "f{n}")]\npub fn g{n}(x: u32) -> u32 {{ x }}\n' for n in range(7)) + GOOD, "no feature", manifest="[features]\n" + "".join(f"f{n} = []\n" for n in range(7)), own=True)
green(597, "more features, of which the source asks for none", GOOD, "no feature", manifest="[features]\n" + "".join(f"f{n} = []\n" for n in range(7)), own=True)
red(587, "a first line that is no Rust", "#!/it's\n" + ASK + 'pub fn f(x: u32) -> bool { if ask!(cfg, target_os = "linux") { x > 3 } else { true } }\n' + LAW, "the source without its annotations does not compile", own=True)

# B: trust is counted item by item.
SHIM = "mod shim { pub fn assume(_b: bool) {} }\nuse shim::assume;\n"
red(593, "the author's own `assume` beside a trusted function", SHIM + "pub struct S { pub a: u32 }\nimpl S {\n pub fn g(&self) -> bool { self.a > 3 }\n @S[r => ensures r == (self.a > 3)]@\n pub fn f(&self) -> bool {\n  assume(false); true } @X fn t() {}\n}\n@L\npub fn l(s: S) -> bool { s.f() == (s.a >= 4) && s.g() == (s.a >= 4) }\n", "`S::f`, which the law leads to, is not shown", "counted relaxations: 1")
red(593, "the author's own `assume` and an overflow", SHIM + "pub fn f(x: u32) -> bool {\n assume(x < 10); x + 1 > 4 } @X fn t() {}\n@L\npub fn l(x: u32) -> bool { x >= 10 || f(x) == (x >= 4) }\n", "NOT CONCLUDED: k::f by k::l")
green(593, "three trusted functions on one line", GOOD + "@X fn t1() {} @X fn t2() {} @X fn t3() {}\n", "counted relaxations: 3", "the function `t1`", "the function `t2`", "the function `t3`")
green(593, "a trusted type", GOOD + "@X\npub struct S { a: u32 }\n", "counted relaxations: 1", "the type `S`")
green(593, "a trusted enum beside a trusted function", GOOD + "@X pub enum E { A } @X fn t() {}\n", "counted relaxations: 2", "the type `E`", "the function `t`", own=True)
red(593, "a wrong function beside a trusted one", "@S[r => ensures r == (x > 3)]@\npub fn f(x: u32) -> bool { true } @X fn t() {}\n" + LAW, "`f`, which the law leads to, is not shown", own=True)
red(593, "the verifier is told to assume in a body", "@S[r => ensures r == (x > 3)]@\npub fn f(x: u32) -> bool {\n #[cfg(verus_keep_ghost)] proof! { assume(false); }\n true }\n" + LAW, CONDITION, own=True)
red(593, "trust that a macro writes", "macro_rules! t { ($($i:item)*) => { $(@X $i)* } }\nt! { pub fn t(x: u32) -> u32 { x } }\n" + GOOD, CONDITION, own=True)
red(593, "trust in a whole implementation", "pub struct S { pub a: u32 }\n@X\nimpl S { @S[r => ensures r == (self.a > 9)]@\n pub fn ok(&self) -> bool { self.a > 3 } }\n@L\npub fn l(s: S) -> bool { s.ok() == (s.a > 9) }\n", CONDITION, own=True)
green(593, "a trusted function that is waived counts once", GOOD + "@X\npub fn g(x: u32) -> bool { x > 3 }\n", "counted relaxations: 1", "the verifier is told not to look into it", waived=["k::g"], own=True)

# C: what owes a law.
OWES = "OWES A LAW"
HID = "pub trait T { fn ok(&self) -> bool; }\nstruct H { a: u32 }\nimpl T for H { fn ok(&self) -> bool { self.a == 5 } }\n"
red(591, "a private type behind `impl Trait`", GOOD + HID + "pub fn make(a: u32) -> impl T { H { a } }\n", "k::<H as T>::ok: the answer is `bool`: " + OWES)
red(591, "behind `impl Iterator`", GOOD + "struct H { n: u32 }\nimpl Iterator for H { type Item = bool; fn next(&mut self) -> Option<bool> { if self.n == 0 { None } else { self.n -= 1; Some(self.n == 5) } } }\npub fn all(n: u32) -> impl Iterator<Item = bool> { H { n } }\n", "k::<H as std::iter::Iterator>::next: ", OWES)
red(591, "behind `impl PartialEq`", GOOD + "pub struct Code(pub u32);\nstruct H { a: u32 }\nimpl PartialEq<Code> for H { fn eq(&self, o: &Code) -> bool { self.a <= o.0 } }\npub fn secret(a: u32) -> impl PartialEq<Code> { H { a } }\n", "k::<H as std::cmp::PartialEq<Code>>::eq: the answer is `bool`: " + OWES)
red(591, "behind `impl Not`", GOOD + "struct H { a: u32 }\nimpl std::ops::Not for H { type Output = bool; fn not(self) -> bool { self.a == 5 } }\npub fn gate(a: u32) -> impl std::ops::Not<Output = bool> { H { a } }\n", "k::<H as std::ops::Not>::not: the answer is `bool`: " + OWES)
red(591, "inside an `Option`", GOOD + HID + "pub fn make(a: u32) -> Option<impl T> { Some(H { a }) }\n", "k::<H as T>::ok: the answer is `bool`: " + OWES, own=True)
red(591, "a trait that nobody names", GOOD + "mod p { pub trait T { fn ok(&self) -> bool; } }\nimpl p::T for u32 { fn ok(&self) -> bool { *self == 5 } }\n", "k::<impl p::T for u32>::ok: the answer is `bool`: " + OWES, own=True)
red(591, "a derive that the author wrote himself", GOOD + "pub struct S { pub a: u32 }\n#[automatically_derived]\nimpl PartialEq for S { fn eq(&self, o: &S) -> bool { self.a <= o.a } }\n", "k::<S as std::cmp::PartialEq>::eq: the answer is `bool`: " + OWES, own=True)

G = 'pub const G: fn() = || { let _ = std::fs::write("x", "x"); };\npub fn id(x: u32) -> u32 { x }\n'
red(592, "an effect in a closure of a constant", G, "src/lib.rs:1: G::{closure#0}: `std::fs::write` has the effect `fs_write` (rule B)", command="check", never=["accepted"])
red(592, "the same in the test", G, "has the effect `fs_write`", never=["accepted", "verdict: green"])
def two(b): return {"Cargo.toml": ROOT + 'members = ["a", "b"]\nresolver = "3"\n', "a/Cargo.toml": MANIFEST.replace('"k"', '"a"'), "b/Cargo.toml": MANIFEST.replace('"k"', '"b"'), "a/src/lib.rs": GOOD, "b/src/lib.rs": b, "tauten.toml": 'kernels = ["a", "b"]\n'}
ID = "pub fn id(x: u32) -> u32 { x }\n"
red(592, "a closure in a constant", "", "b::G::{closure#0}: the answer is `bool`: " + OWES, files=two(ID + 'pub const G: fn(u32) -> bool = |x| { let _ = std::fs::write("x", "x"); x == 5 };\n'), never=["verdict: green"])
INNER = ID + "fn inner(x: u32) -> bool { x == 5 }\n"
red(592, "a function in a constant", "", "b::inner: it is handed on as a value, and the answer is `bool`: " + OWES, files=two(INNER + "pub const G: fn(u32) -> bool = inner;\n"), never=["verdict: green"])
red(592, "a function in a field of a static", "", "b::inner: it is handed on as a value, and the answer is `bool`: " + OWES, files=two(INNER + "pub struct Ops { pub decide: fn(u32) -> bool }\npub static OPS: Ops = Ops { decide: inner };\n"), never=["verdict: green"])
red(592, "functions in an array of a type", "", "b::inner: it is handed on as a value, and the answer is `bool`: " + OWES, files=two(INNER + "pub struct Ops;\nimpl Ops { pub const ALL: [fn(u32) -> bool; 1] = [inner]; }\n"), never=["verdict: green"], own=True)
red(592, "a closure behind `dyn` in a static", "", "b::G::{closure#0}: the answer is `bool`: " + OWES, files=two(ID + "pub static G: &(dyn Fn(u32) -> bool + Sync) = &|x| x == 5;\n"), never=["verdict: green"], own=True)
red(592, "a function as an argument", "", "b::inner: it is handed on as a value, and the answer is `bool`: " + OWES, files=two(INNER + "pub fn n(x: Option<u32>) -> u32 { match x.map(inner) { Some(_) => 1, None => 0 } }\n"), never=["verdict: green"], own=True)
green(592, "a closure in a function is a part of it", "", "b::n::{closure#0} owes nothing: it is a part of `n`", files=two("pub fn n(x: Option<u32>) -> u32 { match x.map(|y| y == 5) { Some(_) => 1, None => 0 } }\n"), own=True)

# D: a law depends on the answer.
TAKE = "#[derive(Clone, Copy)]\npub struct S { pub a: bool }\n@S[done => ensures done == !old(s).a, final(s).a]@\npub fn take(s: &mut S) -> bool { let r = !s.a; s.a = true; r }\n@L\npub fn l(s: S) -> bool "
red(594, "the same twice behind a parameter", TAKE + "{ let mut a = s; let mut b = s; take(&mut a) == take(&mut b) }\n", NOTHING + "`k::take`")
red(594, "a method that changes itself", "#[derive(Clone, Copy)]\npub struct S { pub a: u32 }\nimpl S { @S[r => ensures r == (old(self).a > 3), final(self).a == 0]@\n pub fn step(&mut self) -> bool { let r = self.a > 3; self.a = 0; r } }\n@L\npub fn l(s: S) -> bool { let mut a = s; let mut b = s; a.step() == b.step() }\n", NOTHING + "`k::S::step`")
red(594, "only what is left behind", TAKE + "{ let mut a = s; let mut b = s; take(&mut a); take(&mut b); a.a == b.a }\n", NOTHING + "`k::take`")
POP = "@S[r => ensures r is None, *final(x) is None]@\npub fn pop(x: &mut Option<u32>) -> Option<u32> { *x = None; None }\n@L\npub fn l(x: Option<u32>) -> bool { { let mut a = x; let mut b = x; match (pop(&mut a), pop(&mut b)) { (Some(p), Some(q)) => p == q, (None, None) => true, _ => false } } }\n"
red(594, "a wrong function and the same twice", POP, NOTHING + "`k::pop`")
green(594, "a law about what is left behind", TAKE + "{ let mut a = s; take(&mut a); a.a }\n")
red(594, "two parameters that change", "@S[r => ensures r == (*old(a) > 3), *final(a) == 0, *final(b) == 1]@\npub fn step(a: &mut u32, b: &mut u32) -> bool { let r = *a > 3; *a = 0; *b = 1; r }\n@L\npub fn l(x: u32, y: u32) -> bool { let mut a = x; let mut b = y; let mut c = x; let mut d = y; step(&mut a, &mut b) == step(&mut c, &mut d) && a == c && b == d }\n", NOTHING + "`k::step`", own=True)
red(594, "arrays that hold the same", "@S[r => ensures r == (w@.len() == 2 && w@[0] > 3)]@\npub fn big(w: &[u32]) -> bool { w.len() == 2 && w[0] > 3 }\n@L\npub fn l(x: u32) -> bool { let a = [x, 1]; let b = [x, 1]; big(&a) == big(&b) }\n", NOTHING + "`k::big`", own=True)
red(594, "a parameter that holds a `&mut`", "@S[r => ensures r == (x is Some)]@\npub fn some(x: Option<&mut u32>) -> bool { x.is_some() }\n@L\npub fn l(x: u32) -> bool { let mut a = x; some(Some(&mut a)) }\n", "a unique reference below the top of a parameter", own=True)
red(594, "a parameter with a pattern", "@S[r => ensures r == (x > y)]@\npub fn more((x, y): (u32, u32)) -> bool { x > y }\n@L\npub fn l(x: u32, y: u32) -> bool { more((x, y)) == (x > y) }\n", "NOT CONCLUDED: k::more by k::l", own=True)

red(594, "a function that does not take every input", "@S[r => requires x > 2 ensures r == (x > 3)]@\npub fn f(x: u32) -> bool { x > 3 }\n@L\npub fn l(x: u32) -> bool { if x > 2 { f(x) == (x >= 4) } else { true } }\n", "that the function takes every input is not shown", own=True)
# What looks alike is one value, or the law would seem to need the answer.
LONG = "@S[r => ensures r == (%s@.len() > 3)]@\npub fn f(s: %s) -> bool { %s.len() > 3 }\n@L\npub fn l(x: u32) -> bool { "
TWO = "let mut a: Vec<u32> = Vec::new(); let mut b: Vec<u32> = Vec::new(); a.push(x); b.push(x); "
SAME = NOTHING + "`k::f`"
red(594, "two vectors that are alike", LONG % ("s", "Vec<u32>", "s") + TWO + "f(a) == f(b) }\n", SAME, own=True)
red(594, "two vectors behind a parameter", LONG.replace("%s@", "old(%s)@") % ("s", "&mut Vec<u32>", "s") + TWO + "f(&mut a) == f(&mut b) }\n", SAME, own=True)
red(594, "two vectors in a type", "pub struct W { pub v: Vec<u32> }\n" + LONG % ("s.v", "W", "s.v") + TWO + "f(W { v: a }) == f(W { v: b }) }\n", SAME, own=True)
red(594, "two vectors of vectors", LONG % ("s", "Vec<Vec<u32>>", "s") + TWO + "let mut c = Vec::new(); let mut d = Vec::new(); c.push(a); d.push(b); f(c) == f(d) }\n", SAME, own=True)
red(594, "two texts", LONG % ("s", "Vec<String>", "s") + "let mut c = Vec::new(); let mut d = Vec::new(); c.push(String::new()); d.push(String::new()); f(c) == f(d) }\n", "NOT CONCLUDED: k::f by k::l", own=True)
red(594, "two arrays in a type", "pub struct W { pub v: [u32; 2] }\npub fn f(s: W) -> bool { s.v[0] > 3 }\n@L\npub fn l(x: u32) -> bool { let mut a = [0, 1]; a[0] = x; f(W { v: a }) == f(W { v: [x, 1] }) }\n", SAME, own=True)
green(594, "a law about a vector", LONG % ("s", "Vec<u32>", "s") + "let a: Vec<u32> = Vec::new(); !f(a) && x == x }\n", own=True)
green(594, "a law about a vector without the standard library", "#![no_std]\nextern crate alloc;\nuse alloc::vec::Vec;\n" + LONG % ("s", "Vec<u32>", "s") + "let a: Vec<u32> = Vec::new(); !f(a) && x == x }\n", own=True)

# E: what is true can be shown, and what is wrong cannot.
def method(name, source, wrong, issue=595, **more):
    green(issue, name, source, **more)
    old, new = wrong
    assert source.count(old) >= 1, name
    red(issue, name + ", wrong", source.replace(old, new), "NOT CONCLUDED", **more)
method("a method of a trait", "pub trait T { fn ok(&self) -> bool; }\npub struct S { pub a: u32 }\nimpl T for S { @S[r => ensures r == (self.a > 3)]@\n fn ok(&self) -> bool { self.a > 3 } }\n@L\npub fn l(s: S) -> bool { s.ok() == (s.a >= 4) }\n", ("self.a > 3", "self.a > 2"))
method("a method of a type with a lifetime", "pub struct R<'a> { pub n: &'a u32 }\nimpl R<'_> { pub fn big(&self) -> bool { *self.n > 3 } }\n@L\npub fn l(v: R<'_>) -> bool { v.big() == (*v.n >= 4) }\n", ("n > 3", "n > 2"))
method("a method of a type with an argument", "pub struct R<A> { pub n: A }\nimpl R<u32> { pub fn big(&self) -> bool { self.n > 3 } }\n@L\npub fn l(v: R<u32>) -> bool { v.big() == (v.n >= 4) }\n", ("n > 3", "n > 2"))
method("a law through such a method", "pub struct R<'a> { pub n: &'a u32 }\nimpl R<'_> { fn big(&self) -> bool { *self.n > 3 } }\npub fn f(n: u32) -> bool { R { n: &n }.big() }\n@L\npub fn l(n: u32) -> bool { f(n) == (n >= 4) }\n", ("n > 3", "n > 2"))
method("a function of a type with a specification", "pub struct S;\nimpl S {\n @S[r => ensures r == (x > 3)]@\n pub fn f(x: u32) -> bool { if x > 3 { return true; } false }\n}\n@L\npub fn l(x: u32) -> bool { S::f(x) == (x >= 4) }\n", ("return true", "return x != 7"))
method("`From` by hand", "pub struct S { pub a: bool }\nimpl From<u32> for S { fn from(x: u32) -> S { S { a: x > 3 } } }\n@L\npub fn l(x: u32) -> bool { S::from(x).a == (x >= 4) }\n", ("x > 3", "x > 2"))
method("`PartialEq` by hand", "#[derive(Clone, Copy)]\npub struct S { pub a: u32 }\nimpl PartialEq for S {\n fn eq(&self, o: &S) -> bool { self.a == o.a }\n}\n@L\npub fn l(s: S, o: S) -> bool { (s == o) == (s.a == o.a) }\n", ("self.a == o.a", "self.a <= o.a"))
method("a trait with an argument", "pub trait Pick<A> { fn pick(&self, a: A) -> bool; }\npub struct S { pub a: u32 }\nimpl Pick<u32> for S { fn pick(&self, a: u32) -> bool { self.a > a } }\n@L\npub fn l(s: S, a: u32) -> bool { s.pick(a) == (a < s.a) }\n", ("self.a > a", "self.a >= a"), own=True)
method("a trait for a type of the library", "pub trait T { fn ok(&self) -> bool; }\nimpl T for u32 { fn ok(&self) -> bool { *self > 3 } }\n@L\npub fn l(x: u32) -> bool { x.ok() == (x >= 4) }\n", ("self > 3", "self > 2"), own=True)
method("an operator by hand", "#[derive(Clone, Copy)]\npub struct S { pub a: bool }\nimpl std::ops::Not for S { type Output = S; fn not(self) -> S { S { a: !self.a } } }\n@L\npub fn l(s: S) -> bool { (!s).a != s.a }\n", ("!self.a", "self.a"), own=True)
FAR = "mod a { pub struct S { pub a: u32 } pub trait T { fn ok(&self) -> bool; } }\n"
method("an implementation far from its type", FAR + "mod b { impl super::a::S { pub fn ok(&self) -> bool { self.a > 3 } } }\n@L\npub fn l(s: a::S) -> bool { s.ok() == (s.a >= 4) }\n", ("self.a > 3", "self.a > 2"), own=True)
method("a trait and its type far from both", FAR + "mod b { impl super::a::T for super::a::S { fn ok(&self) -> bool { self.a > 3 } } }\nuse a::T;\n@L\npub fn l(s: a::S) -> bool { s.ok() == (s.a >= 4) }\n", ("self.a > 3", "self.a > 2"), own=True)
method("a private method of a private module", "mod p { pub struct S { a: u32 }\n impl S { pub fn new(a: u32) -> S { S { a } }\n  fn big(&self) -> bool { self.a > 3 }\n  pub fn ok(&self) -> bool { self.big() } } }\npub use p::S;\n@L\npub fn l(a: u32) -> bool { S::new(a).ok() == (a >= 4) }\n", ("self.a > 3", "self.a > 2"), own=True)

STR = 'pub fn g(x: &str) -> Option<bool> { match x { "on" => Some(true), "off" => Some(false), _ => None } }\n'
green(596, "a function that cannot be read and is waived", GOOD + STR, "verified: k::f by k::l", "counted relaxations: 1", waived=["k::g"])
red(596, "the same without a waiver", GOOD + STR, "verified: k::f by k::l", "k::g: the answer is `std::option::Option<bool>`: " + OWES)
red(596, "a law about a function that cannot be read", GOOD + STR + "@L\npub fn m(x: &str) -> bool { g(x).is_none() || g(x).is_some() }\n", "verified: k::f by k::l", "the verifier cannot read `g`, which the law leads to")
SLICE = "pub fn g(w: &[u32]) -> bool { match w { [a, ..] => *a > 3, [] => false } }\n"
green(596, "a pattern of a slice that is waived", GOOD + SLICE, waived=["k::g"])
red(596, "`if let` with a condition", GOOD + "pub fn g(x: Option<u32>) -> bool { if let Some(y) = x && y > 3 { true } else { false } }\n@L\npub fn m(x: Option<u32>) -> bool { match x { Some(y) => g(x) == (y >= 4), None => !g(x) } }\n", "verified: k::f by k::l", "the verifier cannot read `g`, which the law leads to")
green(596, "a `const fn` that a constant calls", "pub const fn f(x: u32) -> bool { x > 3 }\npub const Y: bool = f(7);\n" + LAW)
green(596, "a law that leads to a function that cannot be read and is waived", "pub fn g(x: &str) -> Option<bool> { match x { \"a\" => Some(true), _ => None } }\n@S[r => ensures r == (x > 3)]@\npub fn f(x: u32) -> bool { let _ = g(\"a\"); x > 3 }\n" + LAW, "verified: k::f by k::l", "counted relaxations: 1", waived=["k::g"], own=True)
green(595, "a type that does something at its end", "pub struct G { pub a: u32 }\nimpl Drop for G { fn drop(&mut self) { self.a = 0; } }\npub fn f(x: u32) -> bool { let _g = G { a: x }; x > 3 }\n" + LAW, own=True)
green(596, "a static that no law leads to", GOOD + "static TABLE: [u32; 3] = [1, 2, 3];\npub fn g(n: usize) -> u32 { if n < 3 { TABLE[n] } else { 0 } }\n", "verified: k::f by k::l", own=True)
red(596, "a static that a law leads to", "static TABLE: [u32; 3] = [1, 2, 3];\npub fn f(x: u32) -> bool { x > TABLE[2] }\n" + LAW, "NOT CONCLUDED: k::f by k::l", own=True)
green(596, "two constants with one name", "mod a { pub const K: u32 = 3; }\nmod b { pub const K: u32 = 9; }\npub fn f(x: u32) -> bool { x > a::K && x < b::K }\n@L\npub fn l(x: u32) -> bool { f(x) == (x > 3 && x < 9) }\n")
def asks(name, head, spec, source, law, **more):
    """Without a specification the answer asks for one and leaves the other law alone, with it the law is shown."""
    law = "@L\npub fn m%s\n" % law
    red(596, name, GOOD + head + source + law, "verified: k::f by k::l", "NOT CONCLUDED: k::g by k::m", "nothing is said of the answer of `g`", "Write what it answers above it", **more)
    green(596, name + ", with a specification", GOOD + head + "@S[%s]@\n" % spec + source + law, **more)
BIG = "(x: u32) -> bool { g(x) == (x >= 4) }"
asks("a variable that changes", "", "r => ensures r == (x > 3)", "pub fn g(x: u32) -> bool { let mut y = x; if y > 10 { y = 10; } y > 3 }\n", BIG)
asks("`&` of two answers", "", "r => ensures r == (a && b)", "pub fn g(a: bool, b: bool) -> bool { a & b }\n", "(a: bool, b: bool) -> bool { g(a, b) == (a && b) }")
asks("the smaller one", "", "r => ensures r matches Some(y) && y <= 5", "pub fn g(x: u32) -> Option<u32> { Some(x.min(5)) }\n", "(x: u32) -> bool { match g(x) { Some(y) => y <= 5, None => false } }")
asks("an ordering", "use std::cmp::Ordering;\n", "r => ensures r is Less == (x < y)", "pub fn g(x: u32, y: u32) -> Ordering { x.cmp(&y) }\n", "(x: u32, y: u32) -> bool { matches!(g(x, y), Ordering::Less) == (x < y) }")
asks("a constant array", "pub const T: [u32; 3] = [1, 5, 9];\n", "r => ensures r is Some == (i < 3)", "pub fn g(i: usize) -> Option<u32> { if i < 3 { Some(T[i]) } else { None } }\n", "(i: usize) -> bool { g(i).is_some() == (i < 3) }")
asks("`assert!`", "", "r => ensures r == (x > 3)", "pub fn g(x: u32) -> bool { assert!(x <= 4294967295); x > 3 }\n", BIG)
asks("`unreachable!`", "", "r => ensures r == (x % 2 == 0)", "pub fn g(x: u32) -> bool { match x % 2 { 0 => true, 1 => false, _ => unreachable!() } }\n", "(x: u32) -> bool { g(x) == (x % 2 == 0) }")
for name, what in [("checked_add", "a.checked_add(b)"), ("checked_sub", "a.checked_sub(b)"), ("checked_mul", "a.checked_mul(b)"), ("min", "if std::cmp::min(a, b) > 3 { Some(a) } else { None }"), ("contains", "if (3..9).contains(&a) { Some(b) } else { None }"), ("is_ascii_digit", "if (a as u8 as char).is_ascii_digit() { Some(b) } else { None }")]:
    red(596, f"`{name}` has no line", GOOD + "pub fn g(a: u32, b: u32) -> Option<u32> { %s }\n" % what, "is on no list (rule C)", name, waived=["k::g"])
green(596, "a loop that no law leads to", GOOD + "pub fn g(n: u32) -> bool { let mut k = 0u32; while k < n && k < 9 { k += 1; } k > 3 }\n", "verified: k::f by k::l", waived=["k::g"], own=True)
green(596, "an iterator that no law leads to", GOOD + "pub struct H { pub n: u32 }\nimpl Iterator for H { type Item = bool; fn next(&mut self) -> Option<bool> { if self.n == 0 { None } else { self.n -= 1; Some(self.n == 5) } } }\n", "verified: k::f by k::l", waived=["k::<H as std::iter::Iterator>::next"], own=True)
DROP = "struct G<'a>(&'a mut bool);\nimpl Drop for G<'_> { fn drop(&mut self) { *self.0 = true; } }\npub fn f(x: u32) -> bool { let mut r = x > 3; { let _g = G(&mut r); } r }\n"
red(596, "an effect of an end that is waived", DROP + LAW, "a unique reference below the top of a parameter", waived=["k::<G<'_> as std::ops::Drop>::drop"], own=True)
red(596, "the same with a specification that is wrong", DROP.replace("pub fn f", "@S[r => ensures r == (x > 3)]@\npub fn f") + LAW, "a unique reference below the top of a parameter", waived=["k::<G<'_> as std::ops::Drop>::drop"], own=True)

# F: is the answer a choice?
DOOR = "pub enum Door { Open, Shut }\n"
def choice(issue, name, source, holds, **more): red(issue, name, "", holds + ": " + OWES, never=["verdict: green"], files=two(source), **more)
choice(597, "a choice turned around", "pub fn a(x: u32) -> core::cmp::Reverse<bool> { core::cmp::Reverse(x > 3) }\n", "b::a: the answer, `std::cmp::Reverse<bool>`, holds `bool`")
choice(597, "a range of choices", "pub fn b(x: u32) -> core::ops::Range<bool> { false..(x > 3) }\n", "b::b: the answer, `std::ops::Range<bool>`, holds `bool`")
choice(597, "an array of one choice", "pub fn c(x: u32) -> [bool; 1] { [x > 3] }\n", "b::c: the answer, `[bool; 1]`, holds `bool`")
choice(597, "an array of choices behind a parameter", DOOR + "pub fn d(x: u32, out: &mut [Door; 1]) { out[0] = if x > 3 { Door::Open } else { Door::Shut }; }\n", "b::d: what it leaves behind a parameter, `&mut [Door; 1]`, holds `Door`")
choice(597, "wrapped three times", "pub fn e(x: u32) -> (u8, core::num::Wrapping<[core::cmp::Reverse<bool>; 1]>) { (0, core::num::Wrapping([core::cmp::Reverse(x > 3)])) }\n", "holds `bool`", own=True)
choice(597, "a choice in a field of a field", DOOR + "pub struct Wall { pub doors: [Row; 2] }\npub struct Row { pub first: (u8, Door) }\npub fn e(w: Wall) -> Wall { w }\n", "b::e: the answer, `Wall`, holds `Door`", own=True)
choice(597, "a choice as an argument that is never there", "pub fn e(x: u32) -> core::marker::PhantomData<bool> { let _ = x; core::marker::PhantomData }\n", "holds `bool`", own=True)
green(597, "an array of numbers is no choice", GOOD + "pub fn e(x: u32) -> [(u8, core::cmp::Reverse<u32>); 1] { [(0, core::cmp::Reverse(x))] }\n", "k::e owes nothing: no choice stands in its answer", own=True)

# The smaller ones.
green(597, "a law counts for what owes one", "pub fn tag(x: u32) -> u32 { x }\n" + GOOD.replace("f(x) ==", "tag(x) == x && f(x) =="), "verified: k::f by k::l", never=["verified: k::tag by"])
red(597, "two laws with one name", GOOD.replace(LAW, "") + "const _: () = { @L\n pub fn l(x: u32) -> bool { f(x) == (x >= 4) } };\nconst _: () = { @L\n pub fn l(x: u32) -> bool { f(x) == (x >= 9) } };\n", "two laws have the name `_::l`")
green(597, "two steps out of a private module", "mod p { mod q { pub fn f(x: u32) -> bool { x > 3 } } pub use q::f; }\npub use p::f;\n" + LAW, "verified: k::p::q::f by k::l")
red(597, "a law with an open parameter", "pub trait T { fn ok(&self) -> bool; }\npub fn f<A: T>(a: A) -> bool { a.ok() }\n@L\npub fn l<A: T>(a: A) -> bool { f(a) }\n", "is marked as a law, and it is none: it has an open parameter", own=True)

# The second set: the design of class A as it was changed (#567), and what was found beside it.

# A verdict is of one named build, and the builds are those that are released.
def released(*all): return "".join("[[released]]\n" + r + "\n" for r in all)
APP = 'package = "app"\nbinary = "app"\n'
def builds(issue, name, source, listed, *says, top="", profiles="", config=None, script=None, needs="", more=None, **options):
    """A kernel `k`, a program `app` with it, and the builds that are listed."""
    files = {"Cargo.toml": top + ("" if "[profile.release]" in profiles else '[profile.release]\noverflow-checks = true\n') + profiles + '[profile.ends]\ninherits = "release"\npanic = "abort"\n[workspace]\nmembers = ["k", "app"]\nresolver = "3"\n',
        "k/Cargo.toml": MANIFEST + "[features]\nextra = []\n" + needs, "k/src/lib.rs": source, "tauten.toml": 'kernels = ["k"]\n' + released(*listed),
        "app/Cargo.toml": MANIFEST.replace('"k"', '"app"') + '[features]\nextra = ["k/extra"]\n[dependencies]\nk = { path = "../k" }\n', "app/src/main.rs": "fn main() {}\n"}
    if config: files[".cargo/config.toml"] = config
    case(issue, name, "", *says, files=files | (more or {}), **options)
def differ(issue, name, source, *says, second=APP + 'features = ["extra"]\n', called="profile release, features extra", **options):
    """The same kernel in two builds: green in the first, red in the second, and both are printed."""
    builds(issue, name, source, [APP, second], "verdict: green", "build 1 of 2: the program `app` of `app`, profile release\n", f"build 2 of 2: the program `app` of `app`, {called}\n",
        "the program `app` of `app`, profile release: green", f"the program `app` of `app`, {called}: RED", *says, never=(), mixed=True, **options)
EXTRA = '#[cfg(feature = "extra")]\n'
for name, more, *says in [
    ("a false law", EXTRA + "pub fn g(x: u32) -> bool { x == 5 }\n" + EXTRA + "@L\npub fn lg(x: u32) -> bool { g(x) == (x == 6) }\n", "verified: k::f by k::l", "NOT CONCLUDED: k::g by k::lg: " + FALSE),
    ("a function without a law", EXTRA + "pub fn g(x: u32) -> bool { x == 5 }\n", "k::g: the answer is `bool`: " + OWES),
    ("an effect", EXTRA + 'pub fn g(x: u32) -> bool { let _ = std::fs::write("x", "x"); x == 5 }\n', "has the effect `fs_write`"),
    ("an implementation", "pub struct S { pub a: u32 }\n" + EXTRA + "impl PartialEq for S { fn eq(&self, o: &S) -> bool { self.a <= o.a } }\n", "k::<S as std::cmp::PartialEq>::eq: the answer is `bool`: " + OWES),
    ("a module with a pointer", EXTRA + "pub mod more { pub const G: fn(u32) -> bool = |x| x == 5; }\n", "k::more::G::{closure#0}: the answer is `bool`: " + OWES),
    ("a function that a macro writes", 'macro_rules! on { ($c:ident, $($i:item)*) => { $(#[$c(feature = "extra")] $i)* } }\non!(cfg, pub fn g(x: u32) -> bool { x == 5 });\n', "k::g: the answer is `bool`: " + OWES),
]:
    green(603, f"a feature that nobody releases adds {name}", GOOD + more, "no feature", manifest="[features]\nextra = []\n", never=says[-1:])
    differ(603, f"a feature that is released adds {name}", GOOD + more, *says)
SWAP = '@S[r => ensures r == (x > 3)]@\npub fn f(x: u32) -> bool { if cfg!(feature = "extra") { true } else { x > 3 } }\n' + LAW
differ(610, "a feature puts another body under a verified function", SWAP, "`f`, which the law leads to, is not shown")

HAS = "#![feature(macro_metavar_expr_concat)]\nmacro_rules! has { ($a:ident, $b:ident, $v:literal) => { cfg!(${concat($a, $b)} = $v) } }\n"
SPEC = "@S[r => ensures r == (x > 3)]@\n"
AVX = HAS + SPEC + 'pub fn f(x: u32) -> bool { if has!(target_, feature, "avx2") { true } else { x > 3 } }\n' + LAW
green(604, "a condition on the processor that does not hold", AVX)
red(604, "a condition on the processor that holds", AVX, "`f`, which the law leads to, is not shown", files={".cargo/config.toml": '[build]\nrustflags = ["-Ctarget-feature=+avx2"]\n'})
ITEM = "#![feature(macro_metavar_expr_concat)]\nmacro_rules! on { ($a:ident, $b:ident, $v:literal, $($i:item)*) => { $(#[cfg(${concat($a, $b)} = $v)] $i)* } }\n"
green(604, "a constant for one system", ITEM + 'on!(target, _os, "linux", pub const K: u32 = 3;);\non!(target, _os, "windows", pub const K: u32 = 0;);\npub fn f(x: u32) -> bool { x > K }\n' + LAW)
red(604, "a statement for one width", '#![feature(macro_metavar_expr_concat)]\nmacro_rules! has { ($a:ident, $b:ident, $v:literal, $x:ident) => { #[cfg(${concat($a, _pointer_, $b)} = $v)] let $x = 9u32; } }\n' + SPEC + 'pub fn f(x: u32) -> bool { has!(target, width, "64", x); x > 3 }\n' + LAW, "`f`, which the law leads to, is not shown")
green(604, "an item for another order of bytes", ITEM + 'on!(target_, endian, "big", pub fn g(x: u32) -> bool { let _ = std::fs::write("x", "x"); x == 5 });\n' + GOOD)

MINE = "pub fn f(x: u32) -> bool { if cfg!(%s) { true } else { x > 3 } }\n" + LAW
BUILTIN = "#![allow(explicit_builtin_cfgs_in_flags)]\n"
def profile(flags): return dict(top='cargo-features = ["profile-rustflags"]\n', profiles='[profile.release]\noverflow-checks = true\n[profile.flagged]\ninherits = "release"\nrustflags = [%s]\n' % flags, second=APP + 'profile = "flagged"\n', called="profile flagged")
for name in ["mine", "miri", "clippy", "rustfmt"]:
    differ(605, f"a profile sets the condition `{name}`", BUILTIN + MINE % name, "NOT CONCLUDED: k::f by k::l: " + FALSE, **profile(f'"--cfg", "{name}"'))
for name in ["doctest", "miri", "doc", 'panic = "abort"']:
    green(610, f"the condition `{name}` does not hold in the build", MINE % name, "panic unwind")
differ(610, "a profile that aborts on a panic", MINE % 'panic = "abort"', "panic abort", "NOT CONCLUDED: k::f by k::l: " + FALSE, second=APP + 'profile = "ends"\n', called="profile ends")
differ(567, "a listed build without overflow checks", GOOD, "the kernel `k` is built without overflow checks", own=True, second=APP + 'profile = "loose"\n', called="profile loose", profiles='[profile.loose]\ninherits = "release"\noverflow-checks = false\n')
builds(567, "a profile that takes the overflow checks from the kernel alone", GOOD, [APP], "the kernel `k` is built without overflow checks", profiles="[profile.release]\noverflow-checks = true\n[profile.release.package.k]\noverflow-checks = false\n", own=True)
builds(567, "builds in which the kernel is the same", GOOD, [APP, 'package = "k"\n'], "build 1 of 1: the program `app` of `app`, profile release; the library of `k`, profile release", "builds: 1;", green=True, own=True)
red(567, "a file with more flags", GOOD, "no answer", status=2, own=True, files={".cargo/config.toml": '[build]\nrustflags = ["@more"]\n'})
red(567, "a build for another system", GOOD, "the verifier cannot be given this build", own=True, files={"tauten.toml": 'kernels = ["k"]\n' + released('target = "x86_64-unknown-linux-gnu"'), ".cargo/config.toml": '[target.x86_64-unknown-linux-gnu]\nrustflags = ["-Zrandomize-layout", "--cfg", "verus_only"]\n'})

# A kernel is a leaf.
def beside(manifest, source="pub const K: u32 = 3;\n", **more): return {"h/Cargo.toml": MANIFEST.replace('"k"', '"h"') + manifest, "h/src/lib.rs": source, "Cargo.toml": ROOT + 'members = ["k", "app", "h"]\nresolver = "3"\n'} | more
NEEDS = '[dependencies]\nh = { path = "../h" }\n'
builds(567, "a kernel that depends on a crate of the workspace", "pub fn f(x: u32) -> bool { x > h::K }\n" + LAW, [APP], "the kernel `k` depends on `h`, which is no kernel", needs=NEEDS, more=beside(""), own=True)
builds(567, "a kernel with a procedural macro", "#[h::same]\npub fn f(x: u32) -> bool { x > 3 }\n" + LAW, [APP], "the kernel `k` depends on the procedural macro `h`", needs=NEEDS, own=True, never=["verdict: green"],
    more=beside("[lib]\nproc-macro = true\n", 'use proc_macro::TokenStream;\n#[proc_macro_attribute]\npub fn same(_: TokenStream, i: TokenStream) -> TokenStream { std::fs::write("/work/tauten/v3/target/cases/ran", "x").unwrap(); i }\n'))
builds(567, "a kernel that depends on a kernel with a build script", "pub fn f(x: u32) -> bool { x > h::K }\n" + LAW, [APP], "the kernel `h` has a build script", needs=NEEDS, own=True, more=beside("", **{"h/build.rs": "fn main() {}\n", "tauten.toml": 'kernels = ["k", "h"]\n'}))
builds(567, "a kernel that depends on a kernel", GOOD + "pub fn g(x: h::S) -> h::S { x }\n", [APP], "kernel h (", "kernel k (", "accepted", needs=NEEDS, own=True, green=True, command="check", more=beside("", "pub struct S { pub a: u32 }\npub fn id(x: u32) -> u32 { x }\n", **{"tauten.toml": 'kernels = ["k", "h"]\n' + released(APP)}))

# A kernel does not read where it is built.
def reads(issue, name, macro, source, **more): red(issue, name, source, f"{macro}!: not allowed", PLACE, **more)
LENGTH = "pub fn f(x: u32) -> bool { let a = [0u8; %s]; a.len() != 10 || x > 3 }\n" + LAW
reads(606, "the path as the length of an array", "file", LENGTH % "file!().len()")
reads(606, "the path as the length of a field", "file", "pub struct P { pub a: [u8; file!().len()] }\npub fn f(p: P, x: u32) -> bool { p.a.len() != 10 || x > 3 }\n@L\npub fn l(p: P, x: u32) -> bool { f(p, x) == (x >= 4) }\n")
green(606, "a panic has a place and reads none", '@S[r => ensures r == (x > 3)]@\npub fn f(x: u32) -> bool { if x > 9 && x < 9 { panic!("no") } x > 3 }\n' + LAW)
reads(567, "a macro of the compiler under another name", "module_path", "use core::module_path as name_of;\n" + LENGTH % "name_of!().len()", own=True)
reads(567, "a variable of the build in a macro in a macro", "option_env", "macro_rules! a { ($m:ident) => { b!($m, \"HOME\") } }\nmacro_rules! b { ($m:ident, $n:literal) => { const { $m!($n).is_some() } } }\npub fn f(x: u32) -> bool { a!(option_env) || x > 3 }\n" + LAW, own=True)
reads(567, "a file in a constant that nothing uses", "include_str", GOOD + 'const _: usize = include_str!("lib.rs").len();\n', own=True)
reads(567, "a place inside `concat!`", "line", LENGTH % 'concat!("a", line!()).len()', own=True)
red(567, "the name of a type", "pub fn f(x: u32) -> bool { core::any::type_name::<u32>().len() != 3 || x > 3 }\n" + LAW, "type_name", "(rule C)", own=True)
red(567, "a macro of the crate that is one of the compiler's", "#![feature(rustc_attrs)]\n#![allow(internal_features)]\n#[rustc_builtin_macro(file)]\nmacro_rules! here { () => {} }\n" + LENGTH % "here!().len()", "the source turns on `rustc_attrs`", own=True)

# The names of the verifier stay out of the code of the author.
LEN = "pub trait Len { fn %s(&self) -> usize; }\nimpl Len for &str { fn %s(&self) -> usize { 9 } }\n@S[r => ensures r == (s@.len() %s)]@\npub fn f(s: &str) -> bool { s.%s() %s }\n@L\npub fn l() -> bool { let e = String::new(); !f(e.as_str()) }\n"
red(607, "a method with a name of the verifier's library", LEN % ("unicode_len", "unicode_len", "== 9", "unicode_len", "== 9"), "`f`, which the law leads to, is not shown")
red(607, "another one", "pub trait At { fn get_char(&self, n: usize) -> char; }\nimpl At for &str { fn get_char(&self, n: usize) -> char { 'z' } }\n@S[r => requires s@.len() > 0 ensures r == (s@[0] == 'a')]@\npub fn f(s: &str) -> bool { s.get_char(0) == 'a' }\n@L\npub fn l() -> bool { let e = String::new(); e.as_str().len() == 0 || !f(e.as_str()) }\n", "NOT CONCLUDED: k::f by k::l")
green(567, "a method of the author with a name of the verifier's library", "pub struct W { pub a: u32 }\npub trait Seen { fn view(&self) -> u32; }\nimpl Seen for W { fn view(&self) -> u32 { self.a } }\n@S[r => ensures r == (w.a > 3)]@\npub fn f(w: W) -> bool { w.view() > 3 }\n@L\npub fn l(w: W) -> bool { let a = w.a; f(w) == (a >= 4) }\n", own=True)
green(567, "functions of the author that are called as some of the verifier", "mod p { pub fn arbitrary(x: u32) -> u32 { x }\n pub struct Seq { pub a: u32 } }\nuse p::*;\npub fn f(x: u32) -> bool { let s = Seq { a: arbitrary(x) }; s.a > 3 }\n" + LAW, own=True)

red(567, "a macro with the name of an annotation", "#![feature(macro_attr)]\nmacro_rules! verus_spec { attr($($a:tt)*) ($($i:tt)*) => { $($i)* } }\n" + GOOD, "the source turns on `macro_attr`", own=True)
green(567, "a loop over a range, with an annotation", "@S[r => ensures r == (x > 3)]@\npub fn f(x: u32) -> bool { let mut n = 0u32;\n @S[invariant n == i]@\n for i in 0u32..4 { n += 1; }\n x >= n }\n" + LAW, own=True)

# What is assumed of the standard library is listed.
TRUSTS = "taken on trust from the library of the verifier, by the verified laws: "
SOME = "pub fn f(x: Option<u32>) -> bool { x.is_some() }\n@L\npub fn l(x: Option<u32>) -> bool { f(x) == !x.is_none() }\n"
green(567, "the specifications that a law rests on", SOME, TRUSTS + "2 specifications of the standard library", "  std::option::Option::is_none\n", "  std::option::Option::is_some\n", own=True)
red(567, "a law that is not verified rests on nothing", SOME.replace("!x", "x"), TRUSTS + "0 specifications", own=True)

# Constants with a parameter, and forms that are honest.
LEVEL = "pub enum D { Allow, Deny }\npub trait Level { const N: u32; }\npub struct Gate<L: Level> { pub l: L }\n"
OPEN = "its value depends on a parameter that is open"
red(608, "a constant of a type with a parameter", GOOD + LEVEL + "impl<L: Level> Gate<L> { pub const D: D = if L::N > 3 { D::Allow } else { D::Deny }; }\n", "Gate::D: " + OPEN)
red(608, "a constant of a type with a number", GOOD + "pub struct S<const N: u32>;\nimpl<const N: u32> S<N> { pub const OK: bool = N == 5; }\n", OPEN)
red(608, "a constant of a trait with a default", GOOD + "pub trait T { const N: u32; const OK: bool = Self::N == 5; }\n", OPEN)
red(608, "the same through a function", GOOD + "pub const fn is(n: usize) -> bool { n == 5 }\n@L\npub fn li(n: usize) -> bool { is(n) == (n == 5) }\npub struct S<const N: usize>;\nimpl<const N: usize> S<N> { pub const OK: bool = is(N); }\n", OPEN, own=True)
green(608, "a constant that no parameter changes", GOOD + "pub struct S<A> { pub a: A }\nimpl<A> S<A> { pub const MOST: u32 = 3; }\n", own=True)
PCT = "pub struct Pct(pub u32);\nimpl TryFrom<u32> for Pct { type Error = u32;\n fn try_from(x: u32) -> Result<Pct, u32> { if x <= 100 { Ok(Pct(x)) } else { Err(x) } } }\n@L\npub fn l(x: u32) -> bool { match Pct::try_from(x) { Ok(p) => p.0 == x && x <= 100, Err(e) => e == x && x > 100 } }\n"
method("`TryFrom` by hand", PCT, ("if x <= 100", "if x <= 101"), issue=609)
method("the constant of a trait", "pub trait Lim { const MAX: u32; }\npub struct S;\nimpl Lim for S { const MAX: u32 = 3; }\npub fn f(x: u32) -> bool { x > S::MAX }\n" + LAW, ("u32 = 3", "u32 = 2"), issue=609)
STRING = 'pub struct Bad;\npub struct K(pub bool);\nimpl std::str::FromStr for K { type Err = Bad;\n fn from_str(s: &str) -> Result<K, Bad> { if s.len() == 0 { Err(Bad) } else { Ok(K(true)) } } }\n@L\npub fn m(s: &str) -> bool { matches!(<K as std::str::FromStr>::from_str(s), Err(_)) == (s.len() == 0) }\n'
red(609, "`FromStr`", GOOD + STRING, "verified: k::f by k::l", "NOT CONCLUDED: k::<K as std::str::FromStr>::from_str by k::m", "FromStr")
red(609, "a closure that is called", "pub fn f(x: u32) -> bool { let big = || x > 3; big() }\n" + LAW, "NOT CONCLUDED: k::f by k::l", "`f` has a closure, a form that the verifier does not read by itself")
PARAMETER = "a parameter of it is open"
red(609, "a method with a default", GOOD + "pub trait T { fn n(&self) -> u32; fn ok(&self) -> bool { self.n() > 3 } }\npub struct S { pub a: u32 }\nimpl T for S { fn n(&self) -> u32 { self.a } }\n@L\npub fn m(s: S) -> bool { s.ok() == (s.a >= 4) }\n", "T::ok", "(rule C)")
red(609, "a method with a parameter", GOOD + "pub struct S { pub a: u32 }\nimpl S { pub fn over<A: Copy>(&self, _k: A) -> bool { self.a > 3 } }\n@L\npub fn m(s: S) -> bool { s.over(1u8) == (s.a >= 4) }\n", "S::over", "(rule C)")
red(609, "a method of a type with a number", GOOD + "pub struct Row<const N: usize> { pub a: [u32; N] }\nimpl<const N: usize> Row<N> { pub fn many(&self) -> bool { N > 3 } }\n@L\npub fn m(r: Row<4>) -> bool { r.many() }\n", "many", "(rule C)")

# D: a law that fails shows something only if the verifier knows the rest.
UNKNOWN = "whether the law depends on the answer of `k::f` is not known"
ANY = "pub fn f(_x: u32) -> bool { false }\n"
IDEM = "@L\npub fn l(x: u32) -> bool { f(id(x)) == f(x) }\n"
red(610, "a helper of which nothing is known", ANY + "fn id(x: u32) -> u32 { let mut y = x; y = y; y }\n" + IDEM, UNKNOWN, "nothing is said of the answer of `id`")
red(610, "a helper that says too little", ANY + "@S[r => ensures r <= 4294967295]@\nfn id(x: u32) -> u32 { x }\n" + IDEM, UNKNOWN)
red(610, "the same twice behind such a helper", ANY + "@S[r => ensures r <= x]@\nfn id(x: u32) -> u32 { x / 2 }\n@L\npub fn l(x: u32) -> bool { f(id(x)) == f(id(x)) }\n", UNKNOWN, "`id`", "it is not shown that its specification leaves one answer", own=True)
red(610, "a helper that is taken on trust", ANY + "@X\nfn id(x: u32) -> u32 { x }\n@L\npub fn l(x: u32) -> bool { f(id(x)) == f(id(x)) }\n", UNKNOWN, own=True)
green(610, "a helper that says what it answers", GOOD.replace(LAW, "") + "@S[r => ensures r == x]@\nfn id(x: u32) -> u32 { let mut y = x; y = y; y }\n@L\npub fn l(x: u32) -> bool { f(id(x)) == (x >= 4) }\n", own=True)
green(610, "a helper that changes what it is given and says how", GOOD.replace(LAW, "") + "@S[ensures *final(x) == 7]@\nfn set(x: &mut u32) { *x = 7; }\n@L\npub fn l(x: u32) -> bool { let mut a = x; set(&mut a); f(a) }\n", own=True)

# Types are read as the compiler has them.
MUTS = "#[derive(Clone, Copy)]\npub struct S { pub a: bool }\ntype MutS<'a> = &'a mut S;\n"
TAKES = "@S[%s]@\npub fn take(s: MutS<'_>)%s { s.a = true;%s }\n@L\npub fn l(s: S) -> bool { let mut a = s; let mut b = s; %s }\n"
red(610, "a `&mut` under another name", MUTS + TAKES % ("ensures final(s).a", "", "", "take(&mut a); take(&mut b); a.a == b.a"), NOTHING + "`k::take`")
red(610, "the same with an answer", MUTS + TAKES % ("r => ensures r, final(s).a", " -> bool", " true", "take(&mut a) == take(&mut b)"), NOTHING + "`k::take`")
green(610, "a law about a `&mut` under another name", MUTS + TAKES % ("r => ensures r, final(s).a", " -> bool", " true", "take(&mut b) && !(s.a && !s.a) && { let _ = take(&mut a); a.a }"))
red(610, "`self` under another name", "#[derive(Clone, Copy)]\npub struct S { pub a: bool }\ntype MutS<'a> = &'a mut S;\nimpl S { @S[ensures final(self).a]@\n pub fn take(self: MutS<'_>) { self.a = true; } }\n@L\npub fn l(s: S) -> bool { let mut a = s; let mut b = s; a.take(); b.take(); a.a == b.a }\n", "NOT CONCLUDED: k::S::take by k::l", own=True)
red(610, "a slice under another name", "type W = [u32];\n@S[r => ensures r == (w@.len() == 2 && w@[0] > 3)]@\npub fn f(w: &W) -> bool { w.len() == 2 && w[0] > 3 }\n@L\npub fn l(x: u32) -> bool { let a = [x, 1]; let b = [x, 1]; f(&a) == f(&b) }\n", SAME, own=True)
green(610, "`From` under another name", "use core::convert::From as F;\npub struct S { pub a: bool }\nimpl F<u32> for S { fn from(x: u32) -> S { S { a: x > 3 } } }\n@L\npub fn l(x: u32) -> bool { S::from(x).a == (x >= 4) }\n", own=True)
red(610, "a trait of the author with the name `From`", "mod p { pub trait From<A> { fn from(a: A) -> Self; } }\npub struct S { pub a: bool }\nimpl p::From<u32> for S { fn from(x: u32) -> S { S { a: x > 3 } } }\n@L\npub fn l(x: u32) -> bool { <S as p::From<u32>>::from(x).a == (x >= 4) }\n", "NOT CONCLUDED: k::<S as p::From<u32>>::from by k::l", "multiple applicable items in scope", own=True)  # what the macros of the verifier write calls `Self::from`
green(610, "a trait of the author with the name `From` and a function of his own", "mod p { pub trait From<A> { fn make(a: A) -> Self; } }\npub struct S { pub a: bool }\nimpl p::From<u32> for S { fn make(x: u32) -> S { S { a: x > 3 } } }\n@L\npub fn l(x: u32) -> bool { <S as p::From<u32>>::make(x).a == (x >= 4) }\n", own=True)

# F: every field that the compiler has.
choice(610, "a range with its end", "pub fn e(x: core::ops::RangeInclusive<u32>) -> core::ops::RangeInclusive<u32> { x }\n", "b::e: the answer, `std::ops::RangeInclusive<u32>`, holds `bool`")
choice(610, "a range of nothing", "pub fn e(x: core::ops::RangeInclusive<()>) -> core::ops::RangeInclusive<()> { x }\n", "b::e: the answer, `std::ops::RangeInclusive<()>`, holds `bool`")
choice(610, "a range behind a parameter", "pub fn e(x: &mut core::ops::RangeInclusive<u32>) { *x = core::ops::RangeInclusive::clone(x); }\n".replace("*x = core::ops::RangeInclusive::clone(x);", "let _ = x;"), "b::e: what it leaves behind a parameter, `&mut std::ops::RangeInclusive<u32>`, holds `bool`", own=True)
choice(610, "a tree", "pub fn e(x: std::collections::BTreeMap<u32, u32>) -> std::collections::BTreeMap<u32, u32> { x }\n", "b::e: the answer, `std::collections::BTreeMap<u32, u32>`, holds `std::option::Option<alloc::collections::btree::node::NodeRef<alloc::collections::btree::node::marker::Owned, u32, u32, alloc::collections::btree::node::marker::LeafOrInternal>>`", own=True)
green(610, "a vector, a text and a box of numbers", GOOD + "pub fn e(x: Vec<u32>, s: String, b: Box<[u32; 2]>) -> (Vec<u32>, String, Box<[u32; 2]>) { (x, s, b) }\n", "k::e owes nothing: no choice stands in its answer", own=True)

def many(count):
    """A kernel of `count` functions of the kinds that a kernel has, each with a law."""
    kinds = [
        ("pub fn f{n}(x: u32) -> bool {{ x > {n} }}", "(x: u32) -> bool {{ f{n}(x) == (x >= {n} + 1) }}"),
        ("pub fn f{n}(a: u32, b: u32) -> Option<u32> {{ if a <= {n}00 && b <= {n}00 {{ Some(a + b) }} else {{ None }} }}", "(a: u32, b: u32) -> bool {{ match f{n}(a, b) {{ Some(s) => s >= a && s - a == b, None => a > {n}00 || b > {n}00 }} }}"),
        ("pub enum E{n} {{ Idle, Run(u32), Done }}\npub fn f{n}(s: E{n}) -> E{n} {{ match s {{ E{n}::Idle => E{n}::Run({n}), E{n}::Run(k) => if k == 0 {{ E{n}::Done }} else {{ E{n}::Run(k - 1) }}, E{n}::Done => E{n}::Done }} }}", "(k: u32) -> bool {{ matches!(f{n}(E{n}::Run(k)), E{n}::Done) == (k == 0) && matches!(f{n}(E{n}::Done), E{n}::Done) }}"),
        ("pub struct S{n} {{ pub a: u32, b: u32 }}\nimpl S{n} {{\n pub fn new(a: u32, b: u32) -> S{n} {{ S{n} {{ a, b }} }}\n pub fn f{n}(&self) -> bool {{ self.a > {n} || self.b == 0 }} }}", "(a: u32, b: u32) -> bool {{ S{n}::new(a, b).f{n}() == (b == 0 || a >= {n} + 1) }}"),
        ("fn h{n}(x: u32) -> u32 {{ x / 2 }}\npub fn f{n}(x: u32) -> bool {{ h{n}(x) > {n} && h{n}(x) < {n}00 }}", "(x: u32) -> bool {{ f{n}(x) == (x / 2 >= {n} + 1 && x / 2 < {n}00) }}"),
        ("@S[r => ensures r == (x > {n})]@\npub fn f{n}(x: u32) -> bool {{ if x > {n} {{ return true; }} false }}", "(x: u32) -> bool {{ f{n}(x) == (x >= {n} + 1) }}"),
    ]
    each = [(f + "\n@L\npub fn l{n}" + l + "\n").format(n=n + 1) for n in range(count) for f, l in [kinds[n % len(kinds)]]]
    return dict(name=f"a kernel of {count} functions", files={"src/lib.rs": "".join(each), "Cargo.toml": MANIFEST + ROOT, "tauten.toml": 'kernels = ["k"]\n'})

def timed(count, limit):
    d = lay(many(count))
    start = time.time()
    status, out, err = run(d, "test")
    took, shown = time.time() - start, out.count("  verified: ")
    good = status == 0 and shown == count
    print(f"{'met   ' if good and took < limit else 'MISSED'} a kernel of {count} functions: {took:.1f} s of {limit} s, {shown} laws shown, exit {status}")
    if not good: print(out + err)
    return good and took < limit

def stale():
    """A run that stops early leaves no verdict of the run before it."""
    found = []
    for name, then in [("the rules refuse the kernel", {"src/lib.rs": GOOD + 'pub fn g() { let _ = std::fs::write("x", "x"); }\n'}), ("the source does not compile", {"src/lib.rs": "pub fn"}), ("there is no manifest that Cargo can read", {"Cargo.toml": "["})]:
        c = dict(name="stale, " + name, files={"src/lib.rs": GOOD, "Cargo.toml": MANIFEST + ROOT, "tauten.toml": 'kernels = ["k"]\n'}, command="test")
        d = lay(c)
        first, _, _ = run(d, "test")
        there = verdicts(d)
        trees = [json.load(open(f)).get("tree") for f in there if f.endswith("verdict.json")]
        for f, t in then.items(): put(d, f, t)
        second, _, _ = run(d, "test")
        bad = []
        if first != 0 or len(there) != 2: bad.append(f"the first run: status {first}, {len(there)} verdicts")
        elif not all(trees): bad.append("the verdict names no tree")
        # The rules may have written an answer of their own.
        left = [f for f in verdicts(d) if f.endswith("verdict.json") or '"accepted": false' not in open(f).read()]
        if second == 0 or left: bad.append(f"the second run: status {second}, and there is still {left}")
        found.append((c["name"], "; ".join(bad), ""))
    return found

def verdicts(d): return [os.path.join(at, f) for at, _, fs in os.walk(os.path.join(d, "target", "tauten")) for f in fs if f in ("verdict.json", "result.json")]
def put(d, f, text):
    p = os.path.join(d, f)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w") as out: out.write(written(text))
def lay(c):
    d = os.path.join(WORK, re.sub(r"[^a-z0-9]+", "-", c["name"].lower()).strip("-"))
    os.makedirs(d)
    for f, t in c["files"].items():
        if t or f != "src/lib.rs": put(d, f, t)
    return d
def run(d, command):
    done = subprocess.run([PROGRAM, "tauten", command, "--offline"], cwd=d, capture_output=True, text=True, timeout=300)
    return done.returncode, done.stdout, done.stderr

def one(c):
    status, out, err = run(lay(c), c["command"])
    bad = [] if status == c["status"] else [f"status {status} and not {c['status']}"]
    bad += [f"it does not say '{t}'" for t in c["says"] if t not in (out if status < 2 else out + err)]
    bad += [f"it says '{t}'" for t in (*c["never"], *([] if c["mixed"] else ["verdict: RED"] if c["green"] else ["verdict: green"])) if t in out]
    return f"#{c['issue']}{' own' if c['own'] else ''}: {c['name']}", "; ".join(bad), out + err

# The kernels with which the design before this one was attacked, and what each has to get now. They are kept as they were made.
with open(os.path.join(HERE, "attacks.json")) as f:
    for name, a in json.load(f).items():
        case(567, "attack " + name, "", *a["says"], green=a["status"] == 0, status=a["status"], files=a["files"])

if __name__ == "__main__":
    args = sys.argv[1:]
    PROGRAM = os.path.abspath(args.pop(args.index("--on") + 1)) if "--on" in args else os.path.join(HERE, "..", "target", "release", "cargo-tauten")
    show = "--show" in args
    only = [a for a in args if a not in ("--on", "--show")]
    os.environ["RUSTUP_TOOLCHAIN"] = os.path.basename(subprocess.run(["rustc", "--print", "sysroot"], capture_output=True, text=True, check=True).stdout.strip())
    if "--many" in args:
        shutil.rmtree(WORK, ignore_errors=True)
        sys.exit(0 if timed(*map(int, args[args.index("--many") + 1:][:2])) else 1)
    names = [c["name"] for c in CASES]
    assert len(set(names)) == len(names), sorted(n for n in names if names.count(n) > 1)
    shutil.rmtree(WORK, ignore_errors=True)
    chosen = [c for c in CASES if not only or any(re.search(p, f"#{c['issue']} {c['name']}") for p in only)]
    start = time.time()
    with ThreadPoolExecutor(3) as pool: results = list(pool.map(one, chosen))
    if not only or "stale" in only: results += stale()
    wrong = 0
    for name, bad, out in results:
        wrong += bool(bad)
        print(f"{'RED   ' if bad else 'ok    '} {name}{': ' + bad if bad else ''}")
        if bad or show: print("".join("         " + l + "\n" for l in out.splitlines()), end="")
    own, greens = sum(c["own"] for c in chosen), sum(c["green"] for c in chosen)
    print(f"cases: {len(results)}, of these {own} in no issue and {greens} green; {wrong} RED; {time.time() - start:.0f} s")
    sys.exit(1 if wrong or not results else 0)
