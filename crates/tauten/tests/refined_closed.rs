//! What `#[refined]` refuses so that a value cannot be built or changed without the
//! predicate (`#333`, `#336`): one small program per route, compiled by Cargo.
//!
//! All programs are binaries of one scratch package that is checked once, so a route
//! costs a fraction of a second and needs no further dependency. A route counts as
//! refused only if its own error is among the messages.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

enum Expect {
    /// Compiles.
    Accepted,
    /// Does not compile, and an error contains this text.
    Refused(&'static str),
}
use Expect::{Accepted, Refused};

const DERIVE: &str = "this derive could build or change a #[refined] value";
const ATTRIBUTE: &str = "this attribute is not allowed below #[refined]";
/// Something wrote `P(..)`, and `P` is not a tuple struct.
const NO_TUPLE: &str = "error[E0423]";
/// Something read or wrote `self.0`, and there is no such field.
const NO_FIELD: &str = "error[E0609]";
/// `impl Clone` and the like, twice.
const TWICE: &str = "error[E0119]";
/// A trait is not dyn-compatible.
const NOT_AN_OBJECT: &str = "error[E0038]";
const NOT_FROZEN: &str = "cannot be the inner type of `#[refined]`";

/// Derives of a made-up third-party crate. They write the code that real ones write from
/// the tokens of the struct: `derive_more`, `arbitrary`, `derive_where`, `bytemuck`.
const FORGE: &str = r#"
use proc_macro::{TokenStream, TokenTree};
fn emit(item: TokenStream, body: &str) -> TokenStream {
    let mut tokens = item.into_iter();
    tokens.find(|t| matches!(t, TokenTree::Ident(i) if i.to_string() == "struct"));
    let name = tokens.next().unwrap().to_string();
    body.replace("NAME", &name).parse().unwrap()
}
#[proc_macro_derive(FromInner)]
pub fn from_inner(item: TokenStream) -> TokenStream {
    emit(item, "impl NAME { pub fn forge(x: u8) -> NAME { NAME(x) } }")
}
#[proc_macro_derive(FromStr)]
pub fn from_str(item: TokenStream) -> TokenStream {
    emit(item, "impl ::std::str::FromStr for NAME { type Err = ::std::num::ParseIntError;
        fn from_str(s: &str) -> Result<NAME, Self::Err> { Ok(NAME(s.parse()?)) } }")
}
#[proc_macro_derive(DerefMut)]
pub fn deref_mut(item: TokenStream) -> TokenStream {
    emit(item, "impl NAME { pub fn inner_mut(&mut self) -> &mut u8 { &mut self.0 } }")
}
#[proc_macro_derive(Pod)]
pub fn pod(item: TokenStream) -> TokenStream {
    emit(item, "impl NAME { pub fn from_bits(x: u8) -> NAME { unsafe { ::std::mem::transmute(x) } } }")
}
#[proc_macro_attribute]
pub fn only_the_struct(_: TokenStream, item: TokenStream) -> TokenStream {
    let is_struct = |t: &TokenTree| matches!(t, TokenTree::Ident(i) if i.to_string() == "struct");
    item.into_iter().skip_while(|t| !is_struct(t)).collect()
}
#[proc_macro_attribute]
pub fn derive_where(_: TokenStream, item: TokenStream) -> TokenStream {
    let mut out = item.clone();
    out.extend(from_inner(item));
    out
}
"#;

/// `(route, source, expectation)`. `USED` stands for the macro with `value >= 1`.
const ROUTES: &[(&str, &str, Expect)] = &[
    // Derives below the attribute.
    ("default_below", "USED #[derive(Default)] struct P(u8);", Refused(DERIVE)),
    ("deserialize_below", "USED #[derive(serde::Deserialize)] struct P(u8);", Refused(DERIVE)),
    ("deserialize_below_with_option",
     "#[tauten::refined(value >= 1, serde)] #[derive(serde::Deserialize)] struct P(u8);", Refused(DERIVE)),
    ("serialize_below", "USED #[derive(serde::Serialize)] struct P(u8);", Refused(DERIVE)),
    ("from_inner_below", "USED #[derive(forge::FromInner)] struct P(u8);", Refused(DERIVE)),
    ("from_str_below", "USED #[derive(forge::FromStr)] struct P(u8);", Refused(DERIVE)),
    ("deref_mut_below", "USED #[derive(forge::DerefMut)] struct P(u8);", Refused(DERIVE)),
    ("pod_below", "USED #[derive(forge::Pod)] struct P(u8);", Refused(DERIVE)),
    ("second_in_list", "USED #[derive(Clone, Default)] struct P(u8);", Refused(DERIVE)),
    ("second_attribute", "USED #[derive(Clone)] #[derive(Default)] struct P(u8);", Refused(DERIVE)),
    ("foreign_path_named_clone", "USED #[derive(forge::Clone)] struct P(u8);", Refused(DERIVE)),
    ("cfg_attr_below", "USED #[cfg_attr(all(), derive(Default))] struct P(u8);", Refused(DERIVE)),
    ("cfg_attr_nested_below",
     "USED #[cfg_attr(all(), cfg_attr(all(), doc = \"\", derive(Default)))] struct P(u8);", Refused(DERIVE)),
    // Derives above it, which the macro cannot see.
    ("default_above", "#[derive(Default)] USED struct P(u8);", Refused(NO_TUPLE)),
    ("deserialize_above", "#[derive(serde::Deserialize)] USED struct P(u8);", Refused(NO_TUPLE)),
    ("serialize_above", "#[derive(serde::Serialize)] USED struct P(u8);", Refused(NO_FIELD)),
    ("from_inner_above", "#[derive(forge::FromInner)] USED struct P(u8);", Refused(NO_TUPLE)),
    ("from_str_above", "#[derive(forge::FromStr)] USED struct P(u8);", Refused(NO_TUPLE)),
    ("deref_mut_above", "#[derive(forge::DerefMut)] USED struct P(u8);", Refused(NO_FIELD)),
    ("value_derive_above", "#[derive(Clone)] USED struct P(u8);", Refused(TWICE)),
    ("cfg_attr_above", "#[cfg_attr(all(), derive(Default))] USED struct P(u8);", Refused(NO_TUPLE)),
    // Other attribute macros.
    ("attribute_below", "USED #[forge::derive_where(Default)] struct P(u8);", Refused(ATTRIBUTE)),
    ("attribute_in_cfg_attr", "USED #[cfg_attr(all(), forge::derive_where)] struct P(u8);", Refused(ATTRIBUTE)),
    ("marker_of_another_crate", "USED #[forge::persisted] struct P(u8);", Refused(ATTRIBUTE)),
    ("attribute_imported", "use forge::derive_where; USED #[derive_where] struct P(u8);", Refused(ATTRIBUTE)),
    ("attribute_imported_as_rustfmt_skip",
     "mod rustfmt { pub use forge::derive_where as skip; } USED #[rustfmt::skip] struct P(u8); const _: fn(u8) -> P = P::forge;",
     Refused("error[E0599]")),
    ("attribute_above", "#[forge::derive_where(Default)] USED struct P(u8);", Refused(NO_TUPLE)),
    ("refined_twice", "USED USED struct P(u8);", Refused(ATTRIBUTE)),
    // Names that stand for something else.
    ("derive_imported_as_copy",
     "use forge::FromInner as Copy; LEN #[derive(Copy)] struct P([u8; 2]); const _: fn(u8) -> P = P::forge;",
     Refused("error[E0599]")),
    ("attribute_imported_as_persisted",
     "use forge::derive_where as persisted; USED #[persisted] struct P(u8); const _: fn(u8) -> P = P::forge;",
     Refused("error[E0599]")),
    // By hand, in the module of the type.
    ("constructor", "USED struct P(u8); fn p() -> P { P(0) }", Refused(NO_TUPLE)),
    ("constructor_self", "USED struct P(u8); impl P { fn p() -> Self { Self(0) } }", Refused("the `Self` constructor can only be used with tuple or unit structs")),
    ("constructor_braces", "USED struct P(u8); fn p() -> P { P { 0: 0 } }", Refused("error[E0560]")),
    ("assignment", "USED struct P(u8); fn p(p: &mut P) { p.0 = 0; }", Refused(NO_FIELD)),
    ("from_by_hand", "USED struct P(u8); impl From<u8> for P { fn from(x: u8) -> P { P::try_new(x).unwrap() } }",
     Refused(TWICE)),
    ("field_from_outside", "mod m { USED pub struct P(u8); } fn p() -> m::P { m::P { __set_only_by_try_new: 0 } }",
     Refused("error[E0451]")),
    ("get_mut", "USED struct P(u8); fn p(p: &mut P) { *p.get_mut() = 0; }", Refused("error[E0599]")),
    ("literal", "USED struct P(u8); const P0: P = P::lit::<0>();", Refused("literal violates #[refined] predicate")),
    ("unknown_option", "#[tauten::refined(value >= 1, other)] struct P(u8);", Refused("unknown #[refined] option")),
    // The struct itself.
    ("public_field", "USED pub struct P(pub u8);", Refused("field of a #[refined] type must be private")),
    ("crate_field", "USED pub struct P(pub(crate) u8);", Refused("field of a #[refined] type must be private")),
    ("field_attribute", "USED struct P(#[serde(default)] u8);", Refused("takes no attributes")),
    ("field_attribute_after_doc", "USED struct P(/** Doc. */ #[serde(default)] u8);", Refused("takes no attributes")),
    ("where_clause", "USED struct P(u8) where u8: Copy;", Refused("does not support generic types")),
    ("generic", "USED struct P<const N: usize>(u8);", Refused("does not support generic types")),
    // Interior mutability, and a `Clone` of the project's own.
    ("cell", "#[tauten::refined(value == value)] struct P(std::cell::Cell<u8>);", Refused(NOT_FROZEN)),
    ("ref_cell", "#[tauten::refined(value == value)] struct P(std::cell::RefCell<u8>);", Refused(NOT_FROZEN)),
    ("atomic", "#[tauten::refined(value == value)] struct P(std::sync::atomic::AtomicU8);", Refused(NOT_FROZEN)),
    ("mutex", "#[tauten::refined(value == value)] struct P(std::sync::Mutex<u8>);", Refused(NOT_FROZEN)),
    ("cell_in_vec", "LEN struct P(Vec<std::cell::Cell<u8>>);", Refused(NOT_FROZEN)),
    ("cell_in_arc", "LEN struct P(std::sync::Arc<[std::cell::RefCell<u8>]>);", Refused(NOT_FROZEN)),
    ("cell_in_array", "LEN struct P([std::cell::Cell<u8>; 2]);", Refused(NOT_FROZEN)),
    ("cell_in_reference", "LEN struct P(&'static [std::cell::Cell<u8>]);", Refused(NOT_FROZEN)),
    ("cell_in_map_value", "LEN struct P(std::collections::BTreeMap<u8, std::cell::Cell<u8>>);", Refused(NOT_FROZEN)),
    ("cell_in_map_key", "LEN struct P(std::collections::BTreeMap<std::cell::Cell<u8>, u8>);", Refused(NOT_FROZEN)),
    ("cell_in_set", "LEN struct P(std::collections::BTreeSet<std::cell::Cell<u8>>);", Refused(NOT_FROZEN)),
    ("cell_in_deque", "LEN struct P(std::collections::VecDeque<std::cell::Cell<u8>>);", Refused(NOT_FROZEN)),
    ("cell_in_box", "LEN struct P(Vec<Box<std::cell::Cell<u8>>>);", Refused(NOT_FROZEN)),
    ("cell_in_rc", "LEN struct P(Vec<std::rc::Rc<std::cell::Cell<u8>>>);", Refused(NOT_FROZEN)),
    ("cell_in_option", "LEN struct P(Vec<Option<std::cell::Cell<u8>>>);", Refused(NOT_FROZEN)),
    ("cell_in_pair_first", "LEN struct P(Vec<(std::cell::Cell<u8>, u8)>);", Refused(NOT_FROZEN)),
    ("cell_in_pair_second", "LEN struct P(Vec<(u8, std::cell::Cell<u8>)>);", Refused(NOT_FROZEN)),
    ("cell_in_triple", "LEN struct P(Vec<(u8, u8, std::cell::Cell<u8>)>);", Refused(NOT_FROZEN)),
    ("cell_in_result", "LEN struct P(Vec<Result<u8, std::cell::Cell<u8>>>);", Refused(NOT_FROZEN)),
    ("cell_in_cow", "LEN struct P(std::borrow::Cow<'static, [std::cell::Cell<u8>]>);", Refused(NOT_FROZEN)),
    ("once_lock", "LEN struct P(Vec<std::sync::OnceLock<u8>>);", Refused(NOT_FROZEN)),
    ("rw_lock", "LEN struct P(Vec<std::sync::RwLock<u8>>);", Refused(NOT_FROZEN)),
    ("weak", "LEN struct P(Vec<std::rc::Weak<u8>>);", Refused(NOT_FROZEN)),
    ("raw_pointer", "LEN struct P(Vec<*const u8>);", Refused(NOT_FROZEN)),
    ("cell_behind_alias", "type Bytes = Vec<std::cell::Cell<u8>>; LEN struct P(Bytes);", Refused(NOT_FROZEN)),
    // Everything that the derives of `#[refined]` need is there, so `Frozen` alone refuses it.
    ("cell_in_own_type",
     "#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)] struct Own(std::cell::Cell<u8>);
      impl std::hash::Hash for Own { fn hash<H: std::hash::Hasher>(&self, _: &mut H) {} }
      impl Own { fn len(&self) -> u8 { self.0.get() } }
      LEN struct P(Own);", Refused(NOT_FROZEN)),
    ("own_clone",
     "#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] struct Own(u8);
      impl Clone for Own { fn clone(&self) -> Own { Own(0) } }
      impl Own { fn len(&self) -> u8 { self.0 } }
      LEN struct P(Own);", Refused(NOT_FROZEN)),
    // `Frozen` cannot be implemented by a project, whatever it writes.
    ("own_type_says_frozen",
     "struct Own(std::cell::Cell<u8>); impl tauten::refine::Frozen for Own {}", Refused("error[E0277]")),
    ("own_type_says_sealed",
     "struct Own(std::cell::Cell<u8>); impl tauten::refine::Sealed for Own {}", Refused("error[E0603]")),
    ("own_type_says_private_sealed",
     "struct Own(std::cell::Cell<u8>); impl tauten::refine::private::Sealed for Own {}", Refused("error[E0603]")),
    ("own_type_says_length",
     "struct Own(u8); impl tauten::refine::Length for Own { fn len(&self) -> usize { 1 } }", Refused("error[E0277]")),
    // A trait object would be `Frozen` through its supertrait, and a project may write
    // `impl Clone for Box<dyn Mine>`.
    ("own_clone_of_a_trait_object",
     "use tauten::refine::{Frozen, Length}; trait Mine: Frozen + Length + std::fmt::Debug {}
      impl Mine for String {}
      impl Clone for Box<dyn Mine> { fn clone(&self) -> Self { Box::new(String::new()) } }
      impl PartialEq for dyn Mine { fn eq(&self, o: &Self) -> bool { self.len() == o.len() } } impl Eq for dyn Mine {}
      impl PartialOrd for dyn Mine { fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) } }
      impl Ord for dyn Mine { fn cmp(&self, o: &Self) -> std::cmp::Ordering { self.len().cmp(&o.len()) } }
      impl std::hash::Hash for dyn Mine { fn hash<H: std::hash::Hasher>(&self, h: &mut H) { self.len().hash(h) } }
      LEN struct P(Box<Box<dyn Mine>>);", Refused(NOT_AN_OBJECT)),
    ("frozen_as_an_object", "fn f(_: &dyn tauten::refine::Frozen) {}", Refused(NOT_AN_OBJECT)),
    ("length_as_an_object", "fn f(_: &dyn tauten::refine::Length) {}", Refused(NOT_AN_OBJECT)),
    // So a refined type is not `Frozen` either.
    ("refined_in_refined", "USED struct P(u8); LEN struct Many(Vec<P>);", Refused(NOT_FROZEN)),
    // `.len()` is not a method of the project.
    ("len_added_to_option",
     "trait L { fn len(&self) -> usize; } impl L for Option<u8> { fn len(&self) -> usize { 1 } }
      LEN struct P(Option<u8>);", Refused("has no length that a `#[refined]` predicate can use")),
    // `transmute` needs `unsafe`.
    ("transmute", "USED #[repr(transparent)] struct P(u8); fn p() -> P { std::mem::transmute(0u8) }",
     Refused("error[E0133]")),

    // What stays possible.
    ("plain", "USED struct P(u8); fn p() -> Option<P> { P::try_new(0) }", Accepted),
    ("redundant_derives",
     "USED #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)] struct P(u8);", Accepted),
    ("copy_of_an_array",
     "LEN #[derive(Copy)] struct P([u8; 2]); fn p(p: &P) -> P { *p }", Accepted),
    ("copy_in_cfg_attr",
     "LEN #[cfg_attr(all(), derive(Copy))] struct P([u8; 2]); fn p(p: &P) -> P { *p }", Accepted),
    ("cfg_attr_off", "USED #[cfg_attr(any(), derive(Default))] struct P(u8);", Accepted),
    ("harmless_attributes",
     "/// Doc.\nUSED #[tauten::persisted] #[must_use] #[repr(transparent)] #[allow(dead_code)]
      #[cfg_attr(all(), doc = \"x\", tauten::persisted)] pub struct P(/** Doc. */ u8);", Accepted),
    ("default_by_hand",
     "USED struct P(u8); impl Default for P { fn default() -> P { P::lit::<1>() } }", Accepted),
    ("derives_by_path",
     "USED #[derive(std::fmt::Debug, core::clone::Clone, ::std::marker::Copy, std::cmp::PartialEq, std::hash::Hash)] struct P(u8);",
     Accepted),
    ("rustfmt_skip", "USED #[rustfmt::skip] struct P(u8);", Accepted),
    ("representation", "USED #[repr(align(16))] struct P(u8); const _: () = assert!(size_of::<P>() == 16);", Accepted),
    ("inner_types",
     "LEN struct A(String); LEN struct B(std::sync::Arc<str>); LEN struct C(Box<[(u8, Option<String>)]>);
      LEN struct D(&'static str); LEN struct E(std::collections::BTreeMap<String, Vec<u8>>);
      LEN struct F(std::collections::VecDeque<char>); LEN struct G(std::borrow::Cow<'static, str>);
      LEN struct H(std::ffi::OsString); LEN struct I(std::collections::BTreeSet<i8>); LEN struct J(std::rc::Rc<[bool]>);
      LEN struct M(Vec<std::path::PathBuf>); LEN struct N(Vec<(u8, u8, u8)>);
      LEN struct O(Vec<Result<std::time::Duration, std::net::IpAddr>>);
      LEN struct Q(std::borrow::Cow<'static, [std::num::NonZero<u32>]>); LEN struct R([u8; 2]);
      LEN struct S(Vec<(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8)>);
      #[tauten::refined(!value.is_empty())] struct T(Box<str>);
      #[tauten::refined(!value)] struct K(bool); #[tauten::refined(value != 'x')] struct L(char);", Accepted),

    // Known gaps: these compile, and each gives a way around the predicate. If one of them
    // is refused one day, move it up and correct proofs/TRUST.md.
    ("gap_unsafe_derive_above",
     "#[derive(forge::Pod)] USED #[repr(transparent)] struct P(u8); fn p() -> P { P::from_bits(0) }", Accepted),
    ("gap_unsafe_by_hand",
     "USED #[repr(transparent)] struct P(u8); fn p() -> P { unsafe { std::mem::transmute(0u8) } }", Accepted),
    ("gap_field_named_in_a_child_module",
     "USED struct P(u8); mod child { fn p() -> super::P { super::P { __set_only_by_try_new: 0 } } }", Accepted),
    ("gap_macro_above_drops_the_attribute",
     "#[forge::only_the_struct] USED struct P(u8); fn p() -> P { P(0) }", Accepted),
    // The macro writes `::tauten::refine`, and a crate may call itself `tauten`.
    ("gap_crate_calls_itself_tauten",
     "extern crate tauten as real; extern crate self as tauten;
      pub mod refine {
          pub const fn assert_frozen<T: ?Sized>() {}
          pub trait Length { fn len(&self) -> usize; }
          impl Length for crate::Own { fn len(&self) -> usize { self.0.get() } }
      }
      #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)] pub struct Own(std::cell::Cell<usize>);
      impl std::hash::Hash for Own { fn hash<H: std::hash::Hasher>(&self, _: &mut H) {} }
      #[real::refined(value.len() >= 1)] pub struct P(Own);", Accepted),
    ("gap_field_named_on_purpose",
     "USED struct P(u8); fn p() -> P { P { __set_only_by_try_new: 0 } }", Accepted),
];

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
    fs::write(path, text).expect("write");
}

/// Errors of every route, from one `cargo check`.
fn errors() -> BTreeMap<String, Vec<String>> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("refined_closed");
    let _ = fs::remove_dir_all(dir.join("src"));

    let mut manifest = format!(
        "[package]\nname = \"routes\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[workspace]\n\n\
         [dependencies]\nforge = {{ path = \"forge\" }}\n\
         serde = {{ version = \"1\", features = [\"derive\"] }}\n\
         tauten = {{ path = {:?}, default-features = false }}\n",
        repo.join("crates/tauten")
    );
    for (name, source, _) in ROUTES {
        write!(
            manifest,
            "\n[[bin]]\nname = \"{name}\"\npath = \"src/{name}.rs\"\n"
        )
        .expect("write");
        let source = source
            .replace("USED", "#[tauten::refined(value >= 1)]")
            .replace("LEN", "#[tauten::refined(value.len() >= 1)]");
        write(
            &dir.join(format!("src/{name}.rs")),
            &format!("#![allow(unused)]\n{source}\nfn main() {{}}\n"),
        );
    }
    write(&dir.join("Cargo.toml"), &manifest);
    write(
        &dir.join("forge/Cargo.toml"),
        "[package]\nname = \"forge\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[lib]\nproc-macro = true\n",
    );
    write(&dir.join("forge/src/lib.rs"), FORGE);
    // The versions that this workspace uses, which are therefore downloaded.
    fs::copy(repo.join("Cargo.lock"), dir.join("Cargo.lock")).expect("Cargo.lock");

    let out = Command::new(env!("CARGO"))
        .args([
            "check",
            "--offline",
            "--keep-going",
            "--bins",
            "--message-format=json",
        ])
        .arg("--target-dir")
        .arg(dir.join("target"))
        .current_dir(&dir)
        .output()
        .expect("spawn cargo");
    let stderr = String::from_utf8_lossy(&out.stderr);

    let mut errors: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut compiled = Vec::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let message: serde_json::Value = serde_json::from_str(line).expect("json from cargo");
        let target = message["target"]["name"]
            .as_str()
            .unwrap_or_default()
            .to_owned();
        match message["reason"].as_str() {
            Some("compiler-artifact") => compiled.push(target),
            Some("compiler-message") if message["message"]["level"] == "error" => {
                errors.entry(target).or_default().push(
                    message["message"]["rendered"]
                        .as_str()
                        .unwrap_or_default()
                        .to_owned(),
                )
            }
            _ => {}
        }
    }
    for (name, ..) in ROUTES {
        assert!(
            errors.contains_key(*name) != compiled.iter().any(|c| c == name),
            "{name} neither compiled nor failed:\n{stderr}"
        );
    }
    errors
}

#[test]
fn a_value_is_built_and_changed_only_through_the_predicate() {
    let errors = errors();
    let mut wrong = String::new();
    for (name, source, expect) in ROUTES {
        let got = errors.get(*name).map(|e| e.join("\n"));
        let ok = match (expect, &got) {
            (Accepted, None) => true,
            (Refused(text), Some(got)) => got.contains(text),
            _ => false,
        };
        if !ok {
            let want = match expect {
                Accepted => "should compile".to_owned(),
                Refused(text) => format!("should be refused with `{text}`"),
            };
            let got = got.as_deref().unwrap_or("it compiles");
            writeln!(wrong, "== {name}: {want}\n{source}\n-- {got}").expect("write");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}
