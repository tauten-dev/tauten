//! Cross-crate item identity, end to end through `tauten-v2 check`.
//!
//! `store` defines every item in a private module and re-exports it at its root;
//! `app` uses it only through the re-export. rustc prints such an item as
//! `store::x` at the use and `store::inner::x` at the definition, so a join on
//! printed paths silently loses the edge. Each rule that joins across crates is
//! planted here once, next to a clean control.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

struct Fixture {
    dir: PathBuf,
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

impl Fixture {
    fn new(name: &str) -> Self {
        let dir =
            std::env::temp_dir().join(format!("tauten-identity-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");
        Self { dir }
    }

    fn write(&self, rel: &str, text: &str) -> &Self {
        let path = self.dir.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, text).expect("write fixture file");
        self
    }

    fn package(&self, name: &str, deps: &str, lib: &str) -> &Self {
        self.write(
            &format!("crates/{name}/Cargo.toml"),
            &format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n{deps}"
            ),
        )
        .write(&format!("crates/{name}/src/lib.rs"), lib)
    }

    fn facts_dir(&self) -> PathBuf {
        self.dir.join("target/tauten-v2/facts")
    }

    /// Run `tauten-v2 <args>` on the fixture workspace: `(exit ok, stdout, stderr)`.
    fn run(&self, args: &[&str]) -> (bool, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_tauten-v2"))
            .arg(args[0])
            .arg("--manifest-path")
            .arg(self.dir.join("Cargo.toml"))
            .args(&args[1..])
            .env("TAUTEN_DRIVER_BIN", env!("CARGO_BIN_EXE_tauten-driver"))
            .output()
            .expect("spawn tauten-v2");
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    /// Run `tauten-v2 check --json`: `(exit ok, [(rule, item, message)])`.
    fn check(&self, extra: &[&str]) -> (bool, Vec<(String, String, String)>) {
        let (ok, stdout, stderr) = self.run(&[&["check", "--json"], extra].concat());
        let report: Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("check --json: {e}\nstdout:\n{stdout}\nstderr:\n{stderr}"));
        let text = |d: &Value, k: &str| d[k].as_str().unwrap_or_default().to_owned();
        let found = report["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter()
            .map(|d| (text(d, "rule"), text(d, "item"), text(d, "message")))
            .collect();
        (ok, found)
    }
}

fn tauten_dep() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tauten");
    format!("tauten = {{ path = {:?} }}\n", path.display().to_string())
}

fn rules_and_items(found: &[(String, String, String)]) -> Vec<(&str, &str)> {
    found
        .iter()
        .map(|(rule, item, _)| (rule.as_str(), item.as_str()))
        .collect()
}

const STORE: &str = r#"
mod inner {
    pub fn write_report(path: &str) {
        let _ = std::fs::write(path, b"report");
    }
    pub fn checksum(x: u32) -> u32 {
        x.rotate_left(3)
    }

    pub struct Layout {
        pub columns: u32,
    }

    #[tauten::must_finish]
    pub struct Ticket {
        pub id: u32,
    }
    impl Ticket {
        pub fn finish(self) {
            core::mem::forget(self);
        }
    }
    impl Drop for Ticket {
        fn drop(&mut self) {}
    }

    #[tauten::non_suspendable]
    pub struct Lease(pub Box<u32>);

    pub struct Address {
        pub street: u32,
    }

    pub struct Receipt {
        pub total: u32,
    }
    impl serde::Serialize for Receipt {
        fn serialize(&self) -> u32 {
            self.total
        }
    }
}
pub use inner::{Address, Layout, Lease, Receipt, Ticket, checksum, write_report};
"#;

const APP: &str = r#"
/// May depend on `store`, must be pure.
pub mod pure {
    pub fn plant_effect() {
        store::write_report("out.txt");
    }
    pub fn clean_effect() -> u32 {
        store::checksum(7)
    }
}

/// Must not depend on `store`.
pub mod sealed {
    pub struct PlantDependency {
        pub layout: store::Layout,
    }
    pub struct CleanDependency {
        pub columns: u32,
    }
}

pub mod protocol {
    pub fn plant_must_finish() {
        let _ticket = store::Ticket { id: 1 };
    }
    pub fn clean_must_finish() {
        let ticket = store::Ticket { id: 2 };
        ticket.finish();
    }

    async fn pause() {}
    pub async fn plant_suspend(lease: store::Lease) -> u32 {
        pause().await;
        *lease.0
    }
    pub async fn clean_suspend(lease: store::Lease) -> u32 {
        let v = *lease.0;
        drop(lease);
        pause().await;
        v
    }
}

pub mod schema {
    #[tauten::persisted]
    pub struct Customer {
        pub address: store::Address,
    }

    pub fn plant_boundary(receipt: &store::Receipt) -> u32 {
        serde::to_number(receipt)
    }
}
"#;

const POLICY: &str = r#"
[components.store]
match = ["store", "store::**"]
effects = ["fs.write"]
allowed_deps = []

[components.pure]
match = ["app::pure"]
effects = []
allowed_deps = ["store"]

[components.sealed]
match = ["app::sealed"]
effects = []
allowed_deps = []

[persisted]
require_boundary_annotations = true
"#;

/// `store` + `app`, plus an out-of-workspace stand-in for `serde` (so that the
/// serialization-boundary rule can be planted without the network).
fn reexport_workspace(name: &str) -> Fixture {
    let fx = Fixture::new(name);
    fx.write(
        "Cargo.toml",
        "[workspace]\nresolver = \"3\"\nmembers = [\"crates/store\", \"crates/app\"]\nexclude = [\"vendor\"]\n",
    )
    .write("tauten.v2.toml", POLICY)
    .write(
        "vendor/serde/Cargo.toml",
        "[package]\nname = \"serde\"\nversion = \"9.0.0\"\nedition = \"2024\"\n",
    )
    .write(
        "vendor/serde/src/lib.rs",
        "pub trait Serialize { fn serialize(&self) -> u32; }\n\
         pub fn to_number<T: Serialize>(t: &T) -> u32 { t.serialize() }\n",
    );
    let serde = "serde = { path = \"../../vendor/serde\" }\n";
    fx.package("store", &format!("{}{serde}", tauten_dep()), STORE);
    fx.package(
        "app",
        &format!("{}{serde}store = {{ path = \"../store\" }}\n", tauten_dep()),
        APP,
    );
    fx
}

#[test]
fn violations_through_a_reexport_are_found() {
    let fx = reexport_workspace("rules");
    let (ok, _, stderr) = fx.run(&["persisted", "--record"]);
    assert!(ok, "persisted --record failed: {stderr}");

    // Changing a nested persisted type in the other crate must be seen as drift.
    fx.write(
        "crates/store/src/lib.rs",
        &STORE.replace(
            "pub street: u32,",
            "pub street: u32,\n        pub city: u32,",
        ),
    );
    let (ok, found) = fx.check(&[]);
    println!("exit ok = {ok}; findings = {found:#?}");
    let mut got = rules_and_items(&found);
    got.sort_unstable();
    assert_eq!(
        got,
        [
            ("TAU-A008", "app::protocol::plant_suspend::{closure#0}"),
            ("TAU-E001", "app::pure::plant_effect"),
            ("TAU-M002", "app::sealed"),
            ("TAU-P001", "app::schema::Customer"),
            ("TAU-P002", "store::inner::Receipt"),
            ("TAU-R006", "app::protocol::plant_must_finish"),
        ]
    );
    assert!(!ok, "check must fail");
}

/// Two-crate workspace where `app` must be pure and `store` may write files.
fn pure_app(name: &str, app_deps: &str, store: &str, app: &str) -> Fixture {
    let fx = Fixture::new(name);
    fx.write(
        "Cargo.toml",
        "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\n",
    )
    .write(
        "tauten.v2.toml",
        "[components.app]\nmatch = [\"app\", \"app::**\"]\neffects = []\nallowed_deps = [\"store\"]\n\n\
         [components.store]\nmatch = [\"store\", \"store::**\"]\neffects = [\"fs\"]\n",
    );
    fx.package("store", &tauten_dep(), store);
    fx.package(
        "app",
        &format!("store = {{ path = \"../store\" }}\n{app_deps}"),
        app,
    );
    fx
}

#[test]
fn every_kind_of_item_with_a_body_is_followed() {
    let fx = pure_app(
        "kinds",
        "",
        r#"
mod inner {
    fn touch() { let _ = std::fs::write("f", b""); }

    macro_rules! make { ($n:ident) => { pub fn $n() { touch() } } }
    make!(from_macro);

    pub struct Disk;
    impl Disk {
        pub fn inherent(&self) { touch() }
    }
    pub trait Sink {
        fn required(&self);
        fn defaulted(&self) { touch() }
    }
    impl Sink for Disk {
        fn required(&self) { touch() }
    }
    impl Drop for Lock {
        fn drop(&mut self) {}
    }
    pub struct Lock;
    pub fn generic<T>(_: T) { touch() }
    pub async fn suspended() { touch() }
    pub fn returned() -> impl Fn() { || touch() }
}
pub use inner::*;
"#,
        r#"
use store::Sink;
pub fn via_macro() { store::from_macro() }
pub fn via_inherent(d: &store::Disk) { d.inherent() }
pub fn via_impl(d: &store::Disk) { d.required() }
pub fn via_default(d: &store::Disk) { d.defaulted() }
pub fn via_generic() { store::generic(1u8) }
pub async fn via_async() { store::suspended().await }
pub fn via_closure() { store::returned()() }
pub fn clean(_: &store::Disk) -> u32 { 1 }
"#,
    );
    let (ok, found) = fx.check(&[]);
    assert!(!ok);
    assert!(
        found.iter().all(|(rule, ..)| rule == "TAU-E001"),
        "{found:#?}"
    );
    let mut items: Vec<&str> = found.iter().map(|(_, item, _)| item.as_str()).collect();
    items.sort_unstable();
    assert_eq!(
        items,
        [
            "app::via_async::{closure#0}",
            "app::via_closure",
            "app::via_default",
            "app::via_generic",
            "app::via_impl",
            "app::via_inherent",
            "app::via_macro",
        ]
    );
}

/// A documented gap, pinned so that a change to it is noticed: effects do not
/// flow through a callee chosen by the caller's caller, by a type argument or a
/// trait object. Identity does not help, because inside `drive` the callee *is*
/// the bodiless trait method. Closing it needs edges from instantiations and
/// coercions to the methods of the impl.
#[test]
fn gap_callees_bound_by_the_callers_caller_are_not_followed() {
    let fx = pure_app(
        "gap",
        "",
        r#"
mod inner {
    pub fn write_report() { let _ = std::fs::write("f", b""); }
    pub trait Sink { fn put(&self); }
    pub struct Disk;
    impl Sink for Disk { fn put(&self) { write_report() } }
}
pub use inner::*;
"#,
        r#"
fn drive<S: store::Sink>(s: &S) { s.put() }
pub fn late_bound_method() { drive(&store::Disk) }
fn dispatch(s: &dyn store::Sink) { s.put() }
pub fn trait_object() { dispatch(&store::Disk) }
fn apply(f: impl Fn()) { f() }
pub fn function_by_name() { apply(store::write_report) }
pub fn closure_is_followed() { apply(|| store::write_report()) }
"#,
    );
    let (_, found) = fx.check(&[]);
    assert_eq!(
        rules_and_items(&found),
        [("TAU-E001", "app::closure_is_followed::{closure#0}")],
    );
}

#[test]
fn capabilities_are_recognised_by_definition_not_by_name() {
    let fx = pure_app(
        "caps",
        "",
        r#"
pub mod ports { pub use tauten::cap::{ReadDir, ReadStream}; }
mod inner {
    pub struct WriteDir(pub u32);
    impl WriteDir { pub fn publish(&self) -> u32 { self.0 } }
}
pub use inner::WriteDir;
"#,
        // `app` does not depend on `tauten`: it only sees the re-export.
        r#"
pub fn plant_method(d: &store::ports::ReadDir) -> bool {
    d.read_to_string_bounded("x", 1).is_ok()
}
pub fn plant_trait(s: &mut store::ports::ReadStream, b: &mut [u8]) -> bool {
    std::io::Read::read(s, b).is_ok()
}
pub fn plant_capture(d: store::ports::ReadDir) -> impl Fn() -> usize {
    move || std::mem::size_of_val(&d)
}
pub fn clean_same_name(d: store::WriteDir) -> impl Fn() -> u32 {
    move || d.publish()
}
"#,
    );
    let (_, found) = fx.check(&[]);
    let mut got = rules_and_items(&found);
    got.sort_unstable();
    assert_eq!(
        got,
        [
            ("TAU-E001", "app::plant_capture"),
            ("TAU-E001", "app::plant_capture::{closure#0}"),
            ("TAU-E001", "app::plant_method"),
            ("TAU-E001", "app::plant_trait"),
        ]
    );
}

/// Cargo compiles `store` twice here: for the target, and for the host as a
/// dependency of a proc macro. Both compilations must resolve.
#[test]
fn a_crate_compiled_twice_resolves_to_the_compilation_used() {
    let fx = pure_app(
        "twice",
        "derive = { path = \"../derive\" }\n",
        "mod inner { pub fn write_report() { let _ = std::fs::write(\"f\", b\"\"); } }\npub use inner::*;\n",
        "derive::nothing!();\npub fn plant() { store::write_report() }\n",
    );
    fx.write(
        "crates/derive/Cargo.toml",
        "[package]\nname = \"derive\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
         [lib]\nproc-macro = true\n\n[dependencies]\nstore = { path = \"../store\" }\n",
    )
    .write(
        "crates/derive/src/lib.rs",
        "#[proc_macro]\npub fn nothing(_: proc_macro::TokenStream) -> proc_macro::TokenStream {\n    \
         store::write_report();\n    proc_macro::TokenStream::new()\n}\n",
    );
    let policy = fs::read_to_string(fx.dir.join("tauten.v2.toml")).expect("read policy");
    let policy = policy.replace("[\"store\"]\n\n", "[\"store\", \"derive\"]\n\n");
    fx.write(
        "tauten.v2.toml",
        &format!("{policy}\n[components.derive]\nmatch = [\"derive\"]\neffects = [\"fs\"]\n"),
    );
    let (_, found) = fx.check(&[]);
    assert_eq!(
        rules_and_items(&found),
        [("TAU-E001", "app::plant")],
        "{found:#?}"
    );
    let variants = fs::read_dir(fx.facts_dir().join("variants")).expect("variants");
    let store = variants
        .filter(|e| {
            let name = e.as_ref().expect("entry").file_name();
            name.to_string_lossy().starts_with("store-")
        })
        .count();
    assert_eq!(
        store, 2,
        "expected a host and a target compilation of `store`"
    );
}

fn edit_json(path: &Path, edit: impl FnOnce(&mut Value)) {
    let mut facts: Value =
        serde_json::from_slice(&fs::read(path).expect("read facts")).expect("parse facts");
    edit(&mut facts);
    fs::write(path, facts.to_string()).expect("write facts");
}

#[test]
fn an_unresolved_workspace_reference_is_an_error() {
    let fx = pure_app(
        "unresolved",
        "",
        "mod inner { pub fn checksum() -> u32 { 1 } }\npub use inner::*;\n",
        "pub fn clean() -> u32 { store::checksum() }\n",
    );
    let (ok, found) = fx.check(&[]);
    assert!(ok, "{found:#?}");

    let store = fx.facts_dir().join("store-lib.facts.json");
    let original = fs::read(&store).expect("read facts");
    let unresolved = |why: &str| {
        let (ok, found) = fx.check(&["--no-extract"]);
        assert!(!ok, "{why}");
        assert_eq!(
            rules_and_items(&found),
            [("TAU-I001", "store::checksum")],
            "{why}"
        );
        let message = &found[0].2;
        for part in [
            "crate `app`",
            "`store::checksum`",
            "workspace crate `store`",
        ] {
            assert!(message.contains(part), "{why}: {message}");
        }
    };

    edit_json(&store, |f| f["items"] = Value::Array(Vec::new()));
    unresolved("definition missing from its crate's facts");

    // Nothing may be locked from incomplete facts either.
    for args in [
        &["effects", "--no-extract", "--lock", "--record"][..],
        &["persisted", "--no-extract", "--record"][..],
        &["modules", "--no-extract"][..],
    ] {
        let (ok, _, stderr) = fx.run(args);
        assert!(!ok && stderr.contains("TAU-I001"), "{args:?}: {stderr}");
    }
    assert!(!fx.dir.join("tauten-effects.lock").exists());

    fs::remove_dir_all(fx.facts_dir().join("variants")).expect("remove variants");
    fs::write(&store, &original).expect("restore facts");
    edit_json(&store, |f| f["crate_id"] = "00000000000000aa".into());
    edit_json(&store, |f| {
        f["items"][0]["def_key"] = "00000000000000aa00000000000000bb".into();
    });
    unresolved("facts of a different compilation");

    fs::remove_file(&store).expect("remove facts");
    unresolved("no facts for the workspace crate");
}

#[test]
fn facts_of_another_format_are_refused() {
    let fx = pure_app(
        "format",
        "",
        "pub fn f() {}\n",
        "pub fn g() { store::f() }\n",
    );
    assert!(fx.check(&[]).0);
    edit_json(&fx.facts_dir().join("store-lib.facts.json"), |f| {
        f["format_version"] = 3.into();
        f.as_object_mut().expect("object").remove("crate_id");
    });
    let (ok, _, stderr) = fx.run(&["check", "--no-extract"]);
    assert!(!ok);
    assert!(
        stderr.contains("unsupported format_version 3 (expected 4)"),
        "{stderr}"
    );
}
