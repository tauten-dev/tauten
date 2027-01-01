//! `TAU-U004`, one function per way rustc lowers an operation that can panic,
//! end to end through `tauten-v2 check` (`#274`).
//!
//! rustc turns `v[i]` on a `Vec` into a call of `Index::index`, and `s[i]` on a
//! slice or array into a bounds check without any call. A rule that looks at one
//! of the two misses the other.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

use serde_json::Value;

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl Fixture {
    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_tauten-v2"))
            .arg(args[0])
            .arg("--manifest-path")
            .arg(self.0.join("Cargo.toml"))
            .args(&args[1..])
            .env("TAUTEN_DRIVER_BIN", env!("CARGO_BIN_EXE_tauten-driver"))
            .output()
            .expect("spawn tauten-v2")
    }

    /// Run `check` with `args`: `(item without "app::", message)` of every finding,
    /// sorted.
    fn check(&self, args: &[&str]) -> Vec<(String, String)> {
        let out = self.run(&[&["check", "--json"], args].concat());
        let stdout = String::from_utf8_lossy(&out.stdout);
        let report: Value = serde_json::from_str(&stdout).unwrap_or_else(|e| {
            panic!("{e}\n{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
        });
        let mut found: Vec<_> = report["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter()
            .map(|d| {
                assert_eq!(d["rule"], "TAU-U004", "{d}");
                let item = d["item"].as_str().expect("item");
                (
                    item.strip_prefix("app::").unwrap_or(item).to_owned(),
                    d["message"].as_str().expect("message").to_owned(),
                )
            })
            .collect();
        found.sort();
        assert_eq!(out.status.success(), found.is_empty());
        found
    }
}

/// A crate `app` with `config` and the source `lib`.
fn fixture(name: &str, config: &str, lib: &str) -> Fixture {
    let fx =
        Fixture(std::env::temp_dir().join(format!("tauten-panics-{name}-{}", std::process::id())));
    let dir = &fx.0;
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir.join("src")).expect("mkdir");
    fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write");
    fs::write(dir.join("tauten.v2.toml"), config).expect("write");
    fs::write(dir.join("src/lib.rs"), lib).expect("write");
    fx
}

/// The findings of `check` on such a crate.
fn check(name: &str, config: &str, lib: &str) -> Vec<(String, String)> {
    fixture(name, config, lib).check(&[])
}

/// Every function of module `found` must have a finding, and nothing else may.
fn assert_found(found: &[(String, String)], expected: &[&str]) {
    let items: Vec<&str> = found.iter().map(|(item, _)| item.as_str()).collect();
    let mut expected: Vec<String> = expected.iter().map(|e| format!("found::{e}")).collect();
    expected.sort();
    assert_eq!(items, expected, "{found:#?}");
}

const DENY_INDEXING: &str = "[structure]\ndeny_panics = true\ndeny_indexing = true\n";
const DENY_PANICS: &str = "[structure]\ndeny_panics = true\n";

const INDEXING: &str = r#"
pub const TABLE: [u32; 3] = [1, 2, 3];
pub const LAST: usize = TABLE.len() - 1;
pub enum Color { Red, Green }

pub mod found {
    use std::collections::HashMap;
    use std::ops::{Deref, Index};
    use std::rc::Rc;
    use std::sync::LazyLock;

    pub fn slice(s: &[u32], i: usize) -> u32 { s[i] }
    pub fn slice_by_constant(s: &[u32]) -> u32 { s[0] }
    pub fn slice_write(s: &mut [u32], i: usize) { s[i] = 1; }
    pub fn slice_borrow(s: &[u32], i: usize) -> &u32 { &s[i] }
    pub fn array(a: [u32; 4], i: usize) -> u32 { a[i] }
    pub fn array_by_variable(a: [u32; 4]) -> u32 { let mut i = 0; bump(&mut i); a[i] }
    fn bump(i: &mut usize) { *i ^= 9; }
    pub fn array_in_loop(a: [u32; 4]) -> u32 { let mut i = 0; while a[i] > 0 { i ^= 1; } 0 }
    pub fn array_by_branch(a: [u32; 4], c: bool) -> u32 { a[if c { 0 } else { 9 }] }
    pub fn array_by_call_or_constant(a: [u32; 4], c: bool) -> u32 {
        a[if c { 0 } else { std::env::args().count() }]
    }
    pub fn array_by_sum(a: [u32; 4]) -> u32 { a[super::LAST - 1] }
    pub fn array_by_cast(a: [u32; 4]) -> u32 { a[super::Color::Green as usize] }
    pub fn array_by_let(a: [u32; 4]) -> u32 { let i = 1; a[i] }
    #[allow(unconditional_panic)]
    pub fn array_past_the_end(a: [u32; 4]) -> u32 { a[4] }
    pub fn array_generic<const N: usize>(a: [u32; N]) -> u32 { a[0] }
    pub fn vec(v: &Vec<u32>, i: usize) -> u32 { v[i] }
    pub fn vec_write(v: &mut Vec<u32>, i: usize) { v[i] += 1; }

    pub fn range_of_slice(s: &[u32], a: usize, b: usize) -> &[u32] { &s[a..b] }
    pub fn range_of_array(a: &[u32; 4], b: usize) -> &[u32] { &a[..b] }
    pub fn range_of_vec(v: &Vec<u32>, a: usize) -> &[u32] { &v[a..] }
    pub fn range_of_str(s: &str, a: usize) -> &str { &s[a..] }

    pub struct Board { pub rows: Vec<[u32; 3]> }
    pub fn nested_arrays(m: &[[u32; 3]; 3], i: usize, j: usize) -> u32 { m[i][j] }
    pub fn nested_vecs(m: &Vec<Vec<u32>>, i: usize, j: usize) -> u32 { m[i][j] }
    pub fn nested_fields(b: &Board, i: usize, j: usize) -> u32 { b.rows[i][j] }

    pub fn by_reference(s: &&&[u32], i: usize) -> u32 { s[i] }
    pub fn by_box(b: &Box<[u32]>, i: usize) -> u32 { b[i] }
    pub fn by_rc(r: &Rc<[u32]>, i: usize) -> u32 { r[i] }
    pub struct Bytes(Vec<u8>);
    impl Deref for Bytes {
        type Target = [u8];
        fn deref(&self) -> &[u8] { &self.0 }
    }
    pub fn by_deref(b: &Bytes, i: usize) -> u8 { b[i] }

    pub fn map(m: &HashMap<u32, u32>, k: u32) -> u32 { m[&k] }
    pub fn generic<T: Index<usize, Output = u32>>(t: &T, i: usize) -> u32 { t[i] }
    pub struct Grid;
    impl Index<usize> for Grid {
        type Output = u32;
        fn index(&self, _: usize) -> &u32 { &7 }
    }
    pub fn own_index_impl(g: &Grid) -> u32 { g[0] }

    pub fn closure(s: &[u32]) -> impl Fn(usize) -> u32 + '_ { move |i| s[i] }
    pub async fn future(s: &[u32], i: usize) -> u32 { s[i] }
    pub async fn future_array(c: bool) -> u32 {
        let mut i = 0;
        if c { i = std::env::args().count() }
        [1, 2, 3][i]
    }
    pub async fn future_array_by_let(a: [u32; 4]) -> u32 { let i = 1; a[i] }
    pub const fn const_fn(s: &[u32], i: usize) -> u32 { s[i] }
    pub static LAZY: LazyLock<u32> = LazyLock::new(|| super::TABLE[std::env::args().count()]);

    pub fn macro_argument(s: &[u32], i: usize) -> String { format!("{}", s[i]) }
}

pub mod clean {
    use super::{LAST, TABLE};

    pub fn iterator(s: &[u32]) -> u32 { s.iter().zip(TABLE).map(|(a, b)| a ^ b).max().unwrap_or(0) }
    pub fn for_loop(s: &[u32]) -> u32 { let mut x = 0; for v in s { x ^= v; } x }
    pub fn get(s: &[u32], i: usize) -> Option<&u32> { s.get(i) }
    pub fn get_range(s: &str) -> Option<&str> { s.get(1..) }
    pub fn slice_pattern(s: &[u32]) -> u32 { if let [first, .., last] = s { first ^ last } else { 0 } }
    pub fn array_pattern([a, b, c]: [u32; 3]) -> u32 { a ^ b ^ c }
    pub fn array_by_literal(a: [u32; 3]) -> u32 { a[0] ^ a[2] }
    pub fn array_by_constant(a: &[u32; 3]) -> u32 { a[LAST] }
    pub fn array_by_const_block(a: [u32; 3]) -> u32 { a[const { LAST - 1 }] }
    pub async fn future(a: [u32; 3]) -> u32 { std::future::ready(()).await; a[0] ^ a[LAST] }
    pub const SLICE: &[u32] = &TABLE;
    pub const ITEM: u32 = SLICE[LAST];
    pub static STATIC: u32 = SLICE[LAST];
    pub fn inline_const() -> u32 { const { SLICE[LAST] } }
    #[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
    pub struct Derived { pub a: [u32; 3], pub b: Vec<u32> }
}
"#;

const INDEXING_FOUND: &[&str] = &[
    "slice",
    "slice_by_constant",
    "slice_write",
    "slice_borrow",
    "array",
    "array_by_variable",
    "array_in_loop",
    "array_by_branch",
    "array_by_call_or_constant",
    "array_by_sum",
    "array_by_cast",
    "array_by_let",
    "array_past_the_end",
    "array_generic",
    "vec",
    "vec_write",
    "range_of_slice",
    "range_of_array",
    "range_of_vec",
    "range_of_str",
    "nested_arrays",
    "nested_vecs",
    "nested_fields",
    "by_reference",
    "by_box",
    "by_rc",
    "by_deref",
    "map",
    "generic",
    "own_index_impl",
    "closure::{closure#0}",
    "future::{closure#0}",
    "future_array::{closure#0}",
    "future_array_by_let::{closure#0}",
    "const_fn",
    "LAZY::{closure#0}",
    "macro_argument",
];

#[test]
fn every_lowering_of_indexing_is_found() {
    let found = check("indexing", DENY_INDEXING, INDEXING);
    assert_found(&found, INDEXING_FOUND);
    for (item, message) in &found {
        let sites = if item.contains("nested") { 2 } else { 1 };
        assert!(
            message.contains(&format!("({sites} site(s))")),
            "{item}: {message}"
        );
    }
}

/// `x[..]` cannot panic on the standard types (`#347`). Other ranges can, and so can
/// `x[..]` on any other type, which runs the code of its `Index`.
#[test]
fn the_whole_range_of_a_standard_type_is_not_reported() {
    let lib = r#"
pub mod found {
    use std::ops::{Deref, Index, IndexMut, RangeFull};
    use std::slice::SliceIndex;

    pub fn slice_from(s: &[u32], a: usize) -> &[u32] { &s[a..] }
    pub fn slice_to(s: &[u32], b: usize) -> &[u32] { &s[..b] }
    pub fn slice_between(s: &[u32], a: usize, b: usize) -> &[u32] { &s[a..b] }
    pub fn slice_through(s: &[u32], b: usize) -> &[u32] { &s[..=b] }
    pub fn slice_between_through(s: &[u32], a: usize, b: usize) -> &[u32] { &s[a..=b] }
    pub fn slice_from_zero(s: &[u32]) -> &[u32] { &s[0..] }
    pub fn array_from(x: &[u32; 4], a: usize) -> &[u32] { &x[a..] }
    pub fn array_to(x: &[u32; 4], b: usize) -> &[u32] { &x[..b] }
    pub fn array_between(x: &[u32; 4], a: usize, b: usize) -> &[u32] { &x[a..b] }
    pub fn array_through(x: &mut [u32; 4], b: usize) -> &mut [u32] { &mut x[..=b] }
    pub fn vec_from(v: &Vec<u32>, a: usize) -> &[u32] { &v[a..] }
    pub fn vec_to(v: &mut Vec<u32>, b: usize) -> &mut [u32] { &mut v[..b] }
    pub fn vec_between(v: &Vec<u32>, a: usize, b: usize) -> &[u32] { &v[a..b] }
    pub fn vec_through(v: &Vec<u32>, b: usize) -> &[u32] { &v[..=b] }
    pub fn string_from(s: &String, a: usize) -> &str { &s[a..] }
    pub fn string_to(s: &String, b: usize) -> &str { &s[..b] }
    pub fn string_between(s: &String, a: usize, b: usize) -> &str { &s[a..b] }
    pub fn string_through(s: &String, b: usize) -> &str { &s[..=b] }
    pub fn str_from(s: &str, a: usize) -> &str { &s[a..] }
    pub fn str_to(s: &str, b: usize) -> &str { &s[..b] }
    pub fn str_between(s: &str, a: usize, b: usize) -> &str { &s[a..b] }
    pub fn str_through(s: &str, b: usize) -> &str { &s[..=b] }
    pub fn bounds(s: &[u32], b: (std::ops::Bound<usize>, std::ops::Bound<usize>)) -> &[u32] { &s[b] }
    pub fn whole_then_element(s: &[u32], i: usize) -> u32 { s[..][i] }

    pub fn generic_index<I: SliceIndex<[u32], Output = [u32]>>(s: &[u32], i: I) -> &[u32] { &s[i] }
    pub fn generic_value<T: Index<RangeFull, Output = [u32]>>(t: &T) -> &[u32] { &t[..] }

    // Names of the standard library, on a project's own types.
    pub struct Vec2(pub Vec<u32>);
    impl Index<RangeFull> for Vec2 {
        type Output = [u32];
        fn index(&self, _: RangeFull) -> &[u32] { self.0.get(1..).expect("x") }
    }
    impl IndexMut<RangeFull> for Vec2 {
        fn index_mut(&mut self, _: RangeFull) -> &mut [u32] { self.0.get_mut(1..).expect("x") }
    }
    pub fn own_type(v: &Vec2) -> &[u32] { &v[..] }
    pub fn own_type_write(v: &mut Vec2) { v[..].reverse() }
    pub struct Wraps(pub Vec2);
    impl Deref for Wraps { type Target = Vec2; fn deref(&self) -> &Vec2 { &self.0 } }
    pub fn own_type_by_deref(w: &Wraps) -> &[u32] { &w[..] }
    pub mod own_range {
        pub struct RangeFull;
        impl std::ops::Index<RangeFull> for super::Vec2 {
            type Output = [u32];
            fn index(&self, _: RangeFull) -> &[u32] { self.0.get(2..).unwrap_or(&[]) }
        }
        pub mod string {
            pub struct String(pub [u32; 2]);
            impl std::ops::Index<std::ops::RangeFull> for String {
                type Output = [u32];
                fn index(&self, _: std::ops::RangeFull) -> &[u32] { self.0.get(1..).unwrap_or(&[]) }
            }
        }
    }
    pub fn own_range_type(v: &Vec2) -> &[u32] { &v[own_range::RangeFull] }
    pub fn own_string_type(s: &own_range::string::String) -> &[u32] { &s[..] }
}

pub mod clean {
    use std::ops::{Deref, Index, RangeFull};
    use std::rc::Rc;
    use std::vec::Vec as Renamed;

    pub fn slice(s: &[u32]) -> &[u32] { &s[..] }
    pub fn slice_mut(s: &mut [u32]) -> &mut [u32] { &mut s[..] }
    pub fn slice_method(s: &mut [u32]) { s[..].reverse() }
    pub fn array(a: &[u32; 4]) -> &[u32] { &a[..] }
    pub fn array_mut(a: &mut [u32; 4]) -> &mut [u32] { &mut a[..] }
    pub fn array_generic<T, const N: usize>(a: &[T; N]) -> &[T] { &a[..] }
    pub fn vec(v: &Vec<u32>) -> &[u32] { &v[..] }
    pub fn vec_mut(v: &mut Vec<u32>) -> &mut [u32] { &mut v[..] }
    pub fn vec_generic<T>(v: &Vec<T>) -> &[T] { &v[..] }
    pub fn vec_renamed(v: &Renamed<u32>) -> &[u32] { &v[..] }
    pub fn string(s: &String) -> &str { &s[..] }
    pub fn string_mut(s: &mut String) -> &mut str { &mut s[..] }
    pub fn str(s: &str) -> &str { &s[..] }
    pub fn str_mut(s: &mut str) -> &mut str { &mut s[..] }
    pub fn by_reference<'a>(s: &&'a mut &[u32]) -> &'a [u32] { let _ = &s[..]; &[] }
    pub fn by_box(s: &Box<[u32]>) -> &[u32] { &s[..] }
    pub fn by_rc(s: &Rc<str>) -> &str { &s[..] }
    pub struct Bytes(Vec<u8>);
    impl Deref for Bytes { type Target = Vec<u8>; fn deref(&self) -> &Vec<u8> { &self.0 } }
    pub fn by_deref(b: &Bytes) -> &[u8] { &b[..] }
    pub fn by_variable(s: &[u32]) -> &[u32] { let whole = ..; &s[whole] }
    pub fn by_name(s: &[u32]) -> &[u32] { &s[RangeFull] }
    pub fn by_trait(s: &[u32]) -> &[u32] { Index::index(s, ..) }
    pub fn closure() -> impl Fn(&Vec<u32>) -> usize { |v| v[..].len() }
    pub async fn future(v: Vec<u32>) -> usize { v[..].len() }
    pub fn get(s: &[u32], a: usize, b: usize) -> Option<&[u32]> { s.get(a..b) }
    pub fn get_str(s: &str, a: usize) -> Option<&str> { s.get(a..) }
    pub fn get_mut(s: &mut [u32], b: usize) -> Option<&mut [u32]> { s.get_mut(..=b) }
}
"#;
    let found = check("whole-range", "[structure]\ndeny_indexing = true\n", lib);
    let expected: Vec<&str> = lib
        .split("pub mod clean")
        .next()
        .expect("module found")
        .lines()
        .filter_map(|line| line.trim().strip_prefix("pub fn "))
        .filter_map(|rest| rest.split(['(', '<']).next())
        .collect();
    assert_found(&found, &expected);
    for (item, message) in &found {
        assert!(message.contains("(1 site(s))"), "{item}: {message}");
    }
}

/// rustc removes constant branches from async bodies before the driver can read them,
/// unless told not to. Then code there is not seen, in any profile.
const ASYNC: &str = r#"
pub mod found {
    pub async fn unwraps_in_constant_branch(x: Option<u32>) -> u32 {
        let on = false;
        if on { x.unwrap() } else { 0 }
    }
    pub async fn indexes_in_constant_branch(s: &[u32]) -> u32 {
        let on = false;
        if on { s[1] } else { 0 }
    }
    pub async fn holds_across_await(x: Option<u32>) -> u32 {
        std::future::ready(()).await;
        x.unwrap()
    }
}
"#;

#[test]
fn the_profile_does_not_change_the_findings() {
    let fx = fixture(
        "profile",
        DENY_INDEXING,
        &format!("{INDEXING}\nmod a {{{ASYNC}}}"),
    );
    let dev = fx.check(&[]);
    for name in [
        "unwraps_in_constant_branch",
        "indexes_in_constant_branch",
        "holds_across_await",
    ] {
        let item = format!("a::found::{name}::{{closure#0}}");
        assert!(dev.iter().any(|(i, _)| *i == item), "{item}: {dev:#?}");
    }
    assert_eq!(fx.check(&["--", "--release"]), dev);

    let manifest = fx.0.join("Cargo.toml");
    let plain = fs::read_to_string(&manifest).expect("read");
    for level in ["1", "3", "\"s\""] {
        let profile = format!("{plain}\n[profile.dev]\nopt-level = {level}\n");
        fs::write(&manifest, profile).expect("write");
        assert_eq!(fx.check(&[]), dev, "opt-level {level}");
    }
}

/// An effect behind a constant branch of an async function is an effect.
#[test]
fn an_effect_in_a_constant_branch_of_an_async_function_is_found() {
    let lib = "pub async fn save(p: &str) {\n    let on = false;\n    if on { let _ = std::fs::write(p, \"x\"); }\n}\n";
    let config = "[components.app]\nmatch = [\"app\"]\neffects = []\n";
    let fx = fixture("async-effect", config, lib);
    for args in [&["check"][..], &["check", "--", "--release"]] {
        let out = fx.run(args);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            !out.status.success() && stdout.contains("fs.write"),
            "{stdout}"
        );
    }
}

#[test]
fn startup_functions_may_index() {
    let lib = r#"
#[tauten::startup]
pub fn start(s: &[u32], i: usize) -> u32 { s[i] }
pub mod found { pub fn control(s: &[u32], i: usize) -> u32 { s[i] } }
"#;
    let fx = fixture("startup", DENY_INDEXING, lib);
    let tauten = concat!(env!("CARGO_MANIFEST_DIR"), "/../tauten");
    let manifest = fx.0.join("Cargo.toml");
    let with_tauten = format!(
        "{}[dependencies]\ntauten = {{ path = {tauten:?} }}\n",
        fs::read_to_string(&manifest).expect("read")
    );
    fs::write(&manifest, with_tauten).expect("write");
    assert_found(&fx.check(&[]), &["control"]);
}

#[test]
fn excluded_files_may_index() {
    let config = format!("{DENY_INDEXING}exclude_files = [\"src/excluded*\"]\n");
    let index = "pub fn control(s: &[u32], i: usize) -> u32 { s[i] }\n";
    // The second excluded file is a part of a function in a file that is not.
    let lib = "pub mod excluded;\npub mod found;\n\
               pub fn partly(s: &[u32], i: usize) -> u32 { include!(\"excluded_part.rs\") }\n";
    let fx = fixture("excluded", &config, lib);
    fs::write(fx.0.join("src/excluded.rs"), index).expect("write");
    fs::write(fx.0.join("src/excluded_part.rs"), "s[i]\n").expect("write");
    fs::write(fx.0.join("src/found.rs"), index).expect("write");
    assert_found(&fx.check(&[]), &["control"]);
}

/// A macro can use its argument twice. That is one place in the source, unless the
/// argument means something else each time.
#[test]
fn an_argument_that_a_macro_repeats_is_one_site_for_each_type() {
    let lib = r#"
macro_rules! twice { ($e:expr) => { ($e, $e) }; }
macro_rules! in_both { ($x:ident, $a:expr, $b:expr, $e:expr) => {
    ({ let $x = $a; $e }, { let $x = $b; $e })
}; }
pub mod found {
    pub fn repeated(s: &[u32], i: usize) -> (u32, u32) { twice!(s[i]) }
    pub fn two_types(s: &[u32], a: [u32; 4], i: usize) -> (u32, u32) { in_both!(x, s, a, x[i]) }
}
"#;
    let found = check("repeated", DENY_INDEXING, lib);
    assert_found(&found, &["repeated", "two_types"]);
    assert!(found[0].1.contains("(1 site(s))"), "{found:?}");
    assert!(found[1].1.contains("(2 site(s))"), "{found:?}");
}

/// Known gaps, listed in `docs/RULES.md`: tests are not reported, and doc tests are
/// not compiled.
#[test]
fn gap_tests_and_doc_tests_are_not_checked() {
    let lib = r#"
/// ```
/// let s: &[u32] = &[1]; let i = s.len() - 1; assert_eq!(s[i], Some(1).unwrap());
/// ```
pub fn documented() {}

#[cfg(test)]
mod tests {
    #[test]
    fn unit() { let s: &[u32] = &[1]; let i = s.len() - 1; assert_eq!(s[i], Some(1).unwrap()); }
}
"#;
    let fx = fixture("tests", DENY_INDEXING, lib);
    fs::create_dir(fx.0.join("tests")).expect("mkdir");
    let integration = "#[test] fn integration() { let s: &[u32] = &[1]; let i = s.len() - 1; let _ = s[i]; }\nfn helper(x: Option<u32>) -> u32 { x.unwrap() }\n#[test] fn uses_helper() { helper(Some(1)); }\n";
    fs::write(fx.0.join("tests/it.rs"), integration).expect("write");
    assert_eq!(fx.check(&["--all-targets"]), []);
}

#[test]
fn indexing_is_allowed_unless_denied() {
    assert_eq!(check("indexing-off", DENY_PANICS, INDEXING), []);
}

#[test]
fn deny_indexing_works_without_deny_panics() {
    let config = "[structure]\ndeny_indexing = true\n";
    let lib = format!("{INDEXING}\npub fn unwraps(x: Option<u32>) -> u32 {{ x.unwrap() }}\n");
    assert_found(&check("indexing-only", config, &lib), INDEXING_FOUND);
}

#[test]
fn a_ratchet_for_indexing_holds_the_number_of_sites() {
    let config = "[structure]\ndeny_indexing = true\nratchet_file = \"ratchet.toml\"\n";
    let lib = "pub fn f(s: &[u32], x: Option<u32>) -> u32 { s[0] ^ x.unwrap() }\n";
    let fx = fixture("ratchet", config, lib);
    let written = fx.run(&["structure", "--write-ratchet"]);
    assert!(written.status.success(), "{written:?}");
    let passes = fx.run(&["check"]);
    assert!(passes.status.success(), "{passes:?}");

    let more = lib.replace("s[0]", "s[0] ^ s[1]");
    fs::write(fx.0.join("src/lib.rs"), more).expect("write");
    let grown = fx.run(&["check"]);
    assert!(!grown.status.success());
    let stdout = String::from_utf8_lossy(&grown.stdout);
    assert!(stdout.contains("grew from ratchet 1 to 2"), "{stdout}");
}

/// A ratchet written with a switch on stays valid while the switch is off.
#[test]
fn a_ratchet_outlives_its_switch() {
    let on = "[structure]\ndeny_panics = true\nratchet_file = \"ratchet.toml\"\n";
    let lib = "pub fn f(x: Option<u32>) -> u32 { x.unwrap() }\n";
    let fx = fixture("ratchet-off", on, lib);
    let written = fx.run(&["structure", "--write-ratchet"]);
    assert!(written.status.success(), "{written:?}");

    let off = on.replace("deny_panics = true", "deny_panics = false");
    fs::write(fx.0.join("tauten.v2.toml"), off).expect("write");
    assert_eq!(fx.check(&[]), []);

    fs::write(fx.0.join("src/lib.rs"), "pub fn f() {}\n").expect("write");
    let stale = fx.check(&[]);
    assert!(
        stale.iter().any(|(_, m)| m.contains("is stale")),
        "{stale:?}"
    );
}

#[test]
fn every_written_panic_is_found() {
    let lib = r#"
pub mod found {
    pub fn panics() { panic!("x") }
    pub fn panics_with_value(x: u32) { panic!("{x}") }
    pub fn unreachable(x: u32) -> u32 { match x { 0 => 1, _ => unreachable!() } }
    pub fn unreachable_with_message(x: u32) { if x > 1 { unreachable!("{x}") } }
    pub fn todo() { todo!() }
    pub fn unimplemented() { unimplemented!() }
    pub fn unwraps(x: Option<u32>) -> u32 { x.unwrap() }
    pub fn expects(x: Result<u32, ()>) -> u32 { x.expect("x") }
}

pub mod clean {
    pub fn handled(x: Option<u32>) -> Option<u32> { Some(x? ^ 1) }
    pub fn prints(x: u32) { println!("{x}"); }
    pub const ITEM: u32 = Some(1).unwrap();
    pub static STATIC: u32 = Some(1).unwrap();
    pub const CHECKED: () = assert!(size_of::<u32>() == 4);
    pub static ALSO_CHECKED: u32 = { assert!(size_of::<u32>() == 4); 1 };
}
"#;
    let expected = [
        "panics",
        "panics_with_value",
        "unreachable",
        "unreachable_with_message",
        "todo",
        "unimplemented",
        "unwraps",
        "expects",
    ];
    assert_found(&check("panics", DENY_PANICS, lib), &expected);
}

/// Two calls in one chain start at the same column and differ only in their end.
#[test]
fn each_panic_in_a_chain_is_counted() {
    let lib = "pub fn chain(x: Option<Option<u32>>) -> u32 { x.unwrap().unwrap() }\n";
    let found = check("chain", DENY_PANICS, lib);
    assert!(found[0].1.contains("(2 site(s))"), "{found:?}");
}

/// Excluded on purpose since 2.1.0 (`#240`): `assert!`, and everything inside a
/// macro, the crate's own macros included.
#[test]
fn asserts_and_the_inside_of_macros_are_not_reported() {
    let lib = r#"
pub fn asserts(x: u32) { assert!(x > 0); }
pub fn asserts_eq(x: u32) { assert_eq!(x, 1); }
pub fn asserts_ne(x: u32) { assert_ne!(x, 1, "{x}"); }
pub fn debug_asserts(x: u32) { debug_assert!(x > 0); }

macro_rules! at { ($s:expr, $i:expr) => { $s[$i] }; }
macro_rules! fail { () => { panic!() }; }
macro_rules! want { ($x:expr) => { $x.unwrap() }; }
pub fn indexes_in_macro(s: &[u32], i: usize) -> u32 { at!(s, i) }
pub fn indexes_vec_in_macro(v: &Vec<u32>, i: usize) -> u32 { at!(v, i) }
pub fn panics_in_macro() { fail!() }
pub fn unwraps_in_macro(x: Option<u32>) -> u32 { want!(x) }
"#;
    assert_eq!(check("macros", DENY_INDEXING, lib), []);
}

/// Known gaps, listed in `docs/RULES.md`. This fails when one is closed.
#[test]
fn gap_arithmetic_and_library_panics_are_not_found() {
    let lib = r#"
pub fn overflow(a: u32, b: u32) -> u32 { a + b }
pub fn overflow_neg(a: i32) -> i32 { -a }
pub fn overflow_shift(a: u32, b: u32) -> u32 { a << b }
pub fn divide(a: u32, b: u32) -> u32 { a / b }
pub fn remainder(a: u32, b: u32) -> u32 { a % b }
pub fn library_function(s: &[u32], i: usize) -> (&[u32], &[u32]) { s.split_at(i) }
pub fn by_name(x: Option<Option<u32>>) -> Option<u32> { x.map(Option::unwrap) }
"#;
    assert_eq!(check("gaps", DENY_INDEXING, lib), []);
}
