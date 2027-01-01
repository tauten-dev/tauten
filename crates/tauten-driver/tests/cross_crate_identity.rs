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
        let mut found: Vec<_> = report["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter()
            .map(|d| (text(d, "rule"), text(d, "item"), text(d, "message")))
            .collect();
        found.sort();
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

/// Documented gaps, pinned so that a change to any of them is noticed: `app` must
/// be pure, every function below writes a file when run, and only the controls
/// are reported. In each case the call that reaches the effect is not in the MIR
/// of `app`, or its callee is the bodiless trait method. Identity does not help;
/// closing them needs edges from instantiations, coercions, drops and statics.
/// The list is repeated in `proofs/TRUST.md`.
#[test]
fn gap_effects_reached_without_a_direct_call_are_not_followed() {
    let fx = pure_app(
        "gap",
        "",
        r#"
mod inner {
    pub fn write_one(_: &u32) { let _ = std::fs::write("f", b""); }
    pub trait Repo { fn save(&self); }
    pub struct DiskRepo;
    impl Repo for DiskRepo { fn save(&self) { write_one(&1) } }
    pub struct Service<R>(pub R);
    impl<R: Repo> Service<R> { pub fn run(&self) { self.0.save() } }
    pub struct Guard;
    impl Drop for Guard { fn drop(&mut self) { write_one(&1) } }
    pub static LAZY: std::sync::LazyLock<u32> =
        std::sync::LazyLock::new(|| { write_one(&1); 1 });
    pub const HOOK: fn(&u32) = write_one;
    pub struct Rows;
    impl Iterator for Rows {
        type Item = u32;
        fn next(&mut self) -> Option<u32> { write_one(&1); None }
    }
}
pub use inner::*;
"#,
        r#"
use store::Repo;

pub fn function_by_name(v: &[u32]) { v.iter().for_each(store::write_one) }
pub fn function_pointer() { (store::HOOK)(&1) }
pub fn type_parameter() { store::Service(store::DiskRepo).run() }
pub fn trait_object() { let r: Box<dyn Repo> = Box::new(store::DiskRepo); r.save() }
pub fn drop_impl() { let _guard = store::Guard; }
pub fn lazy_initialiser() -> u32 { *store::LAZY }
pub fn iterator_adapter() -> usize { store::Rows.count() }

pub fn control_closure(v: &[u32]) { v.iter().for_each(|x| store::write_one(x)) }
pub fn control_method() { store::DiskRepo.save() }
pub fn control_for_loop() { for _ in store::Rows {} }
"#,
    );
    let (_, found) = fx.check(&[]);
    assert_eq!(
        rules_and_items(&found),
        [
            ("TAU-E001", "app::control_closure::{closure#0}"),
            ("TAU-E001", "app::control_for_loop"),
            ("TAU-E001", "app::control_method"),
        ],
    );
}

/// A documented gap: the effects lock is keyed by crate name, so a library and a
/// binary of one name share an entry, and an effect new to one is hidden if the
/// other already has it.
#[test]
fn gap_a_library_and_a_binary_of_one_name_share_a_lock_entry() {
    let fx = pure_app(
        "lock",
        "",
        "",
        "pub fn work() { let _ = std::fs::write(\"f\", b\"\"); }\n",
    );
    fx.write("tauten.v2.toml", "[structure]\ndeny_panics = false\n");
    let main = |body: &str| format!("pub fn work() {{ {body} }}\nfn main() {{}}\n");
    fx.write("crates/app/src/main.rs", &main(""));
    assert!(fx.run(&["effects", "--lock", "--record"]).0);
    fx.write(
        "crates/app/src/main.rs",
        &main("let _ = std::fs::write(\"g\", b\"\");"),
    );
    let (ok, ..) = fx.run(&["effects", "--lock"]);
    assert!(ok, "the gap is closed: update proofs/TRUST.md");
}

/// Not a gap but a decision (#272): `external_deps` judges the dependencies a
/// package declares, so an external crate used only through a permitted workspace
/// crate's re-export is not counted. Its effects are (see
/// [`an_external_effect_behind_a_reexport_is_found`]).
#[test]
fn external_deps_accept_a_crate_behind_a_workspace_reexport() {
    let fx = external(
        "extdeps",
        "pub use tokio;\n",
        "pub struct Plant(pub store::tokio::fs::File);\npub fn plant() { store::tokio::fs::pure() }\n",
    );
    let policy = "[components.app]\nmatch = [\"app\"]\neffects = [\"all\"]\nexternal_deps = []\n";
    fx.write("tauten.v2.toml", policy);
    assert_eq!(rules_and_items(&fx.check(&[]).1), []);

    // The control: the same use, declared.
    fx.package(
        "app",
        "store = { path = \"../store\" }\ntokio = { path = \"../../vendor/tokio\" }\n",
        "pub fn plant() { tokio::fs::pure() }\n",
    );
    let (_, found) = fx.check(&[]);
    assert!(
        matches!(&found[..], [(rule, ..)] if rule == "TAU-M004"),
        "{found:#?}"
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
}

/// `#[refined]` turns its tuple struct into one with a named field. A lock recorded
/// before that must still match, so the shape is that of the tuple struct.
#[test]
fn a_refined_type_has_the_persisted_shape_of_a_tuple_struct() {
    let fx = pure_app(
        "refined-shape",
        "",
        "#[tauten::persisted]\npub struct Plain(u8);\n\
         #[tauten::refined(value >= 1)]\n#[tauten::persisted]\npub struct Bounded(u8);\n",
        "pub fn g() {}\n",
    );
    let (ok, _, stderr) = fx.run(&["persisted", "--record"]);
    assert!(ok, "{stderr}");
    let lock = fs::read_to_string(fx.dir.join("tauten-persisted.lock")).expect("lock");
    let lock: Value = serde_json::from_str(&lock).expect("lock is JSON");
    let fields = |name: &str| {
        let path = format!("store::{name}");
        lock["shapes"][&path]["covered_adts"][&path]["variants"][0]["fields"].clone()
    };
    assert_eq!(
        fields("Plain"),
        serde_json::json!([{ "name": "0", "ty": "u8" }])
    );
    assert_eq!(fields("Bounded"), fields("Plain"));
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
        stderr.contains("unsupported format_version 3 (expected 5)"),
        "{stderr}"
    );
}

/// `app -> top -> mid -> base`: `base` defines, `mid` and `top` re-export.
fn chain(name: &str, mid: &str, top: &str, app: &str) -> Fixture {
    let fx = pure_app(name, "", "", "");
    fs::remove_dir_all(fx.dir.join("crates/store")).expect("drop unused crate");
    fx.package("app", "top = { path = \"../top\" }\n", app)
        .package("top", "mid = { path = \"../mid\" }\n", top)
        .package("mid", "base = { path = \"../base\" }\n", mid)
        .package(
            "base",
            "",
            "mod inner {\n    pub fn write_report() { let _ = std::fs::write(\"f\", b\"\"); }\n    \
             pub fn checksum() -> u32 { 1 }\n}\npub use inner::*;\n",
        )
        .write(
            "tauten.v2.toml",
            "[components.app]\nmatch = [\"app\", \"app::**\"]\neffects = []\n",
        );
    fx
}

#[test]
fn an_item_reexported_twice_is_followed() {
    let app = "pub fn plant() { top::write_report() }\npub fn clean() -> u32 { top::checksum() }\n";
    let by_name = "{checksum, write_report}";
    for (name, mid, top) in [
        (
            "twice-name",
            format!("pub use base::{by_name};\n"),
            format!("pub use mid::{by_name};\n"),
        ),
        (
            "twice-glob",
            "pub use base::*;\n".into(),
            "pub use mid::*;\n".into(),
        ),
    ] {
        let (_, found) = chain(name, &mid, &top, app).check(&[]);
        assert_eq!(
            rules_and_items(&found),
            [("TAU-E001", "app::plant")],
            "{name}"
        );
    }
}

#[test]
fn an_item_reexported_under_another_name_and_as_a_module_is_followed() {
    let fx = chain(
        "renamed",
        "pub use base as storage;\n",
        "pub use mid::storage::write_report as tidy;\npub use mid::storage as deep;\n",
        "pub fn renamed() { top::tidy() }\npub fn module() { top::deep::write_report() }\n\
         pub fn clean() -> u32 { top::deep::checksum() }\n",
    );
    let (_, found) = fx.check(&[]);
    assert_eq!(
        rules_and_items(&found),
        [("TAU-E001", "app::module"), ("TAU-E001", "app::renamed")]
    );
}

#[test]
fn a_generic_instantiated_in_another_crate_is_followed() {
    let fx = pure_app(
        "generic",
        "",
        r#"
mod inner {
    fn touch(b: &[u8]) { let _ = std::fs::write("f", b); }
    pub fn save<T: AsRef<[u8]>>(t: T) { touch(t.as_ref()) }
    pub fn save_nested<T: AsRef<[u8]>>(t: T) { save::<&T>(&t) }
    pub struct Sheet<T>(pub T);
    impl<T: AsRef<[u8]>> Sheet<T> { pub fn store(&self) { touch(self.0.as_ref()) } }
    pub trait Persist { fn persist(&self); }
    impl<T: AsRef<[u8]>> Persist for T { fn persist(&self) { touch(self.as_ref()) } }
    pub fn length<T: AsRef<[u8]>>(t: T) -> usize { t.as_ref().len() }
}
pub use inner::*;
"#,
        r#"
use store::Persist;
pub struct Mine(pub Vec<u8>);
impl AsRef<[u8]> for Mine { fn as_ref(&self) -> &[u8] { &self.0 } }
pub fn blanket_impl() { Mine(vec![]).persist() }
pub fn function() { store::save(Mine(vec![])) }
pub fn method() { store::Sheet(Mine(vec![])).store() }
pub fn nested() { store::save_nested("x") }
pub fn clean() -> usize { store::length(Mine(vec![])) }
"#,
    );
    let (_, found) = fx.check(&[]);
    assert_eq!(
        rules_and_items(&found),
        [
            ("TAU-E001", "app::blanket_impl"),
            ("TAU-E001", "app::function"),
            ("TAU-E001", "app::method"),
            ("TAU-E001", "app::nested"),
        ]
    );
}

/// `TAU-M002` through a call only: no type of `store` appears in `app`.
#[test]
fn a_dependency_through_a_reexported_function_is_found() {
    let fx = pure_app(
        "modcall",
        "",
        "mod inner { pub fn checksum() -> u32 { 1 } }\npub use inner::*;\n",
        "pub mod sealed { pub fn plant() -> u32 { store::checksum() } }\n\
         pub mod open { pub fn clean() -> u32 { store::checksum() } }\n",
    );
    fx.write(
        "tauten.v2.toml",
        "[components.sealed]\nmatch = [\"app::sealed\"]\nallowed_deps = []\n\n\
         [components.open]\nmatch = [\"app::open\"]\nallowed_deps = [\"store\"]\n\n\
         [components.store]\nmatch = [\"store\", \"store::**\"]\n",
    );
    let (_, found) = fx.check(&[]);
    assert_eq!(rules_and_items(&found), [("TAU-M002", "app::sealed")]);
}

/// A capability behind `dyn store::Sink`: the caller and the coercion name the
/// trait by its re-export, and are joined by its identity.
#[test]
fn a_call_through_a_trait_object_reaches_the_coerced_capability() {
    let fx = pure_app(
        "dyn",
        "",
        r#"
mod inner {
    pub trait Sink { fn put(&self); }
    pub trait Other { fn get(&self); }
    struct Disk { _dir: tauten::cap::WriteDir }
    impl Sink for Disk { fn put(&self) {} }
    pub fn sink(dir: tauten::cap::WriteDir) -> Box<dyn Sink> { Box::new(Disk { _dir: dir }) }
}
pub use inner::*;
"#,
        "pub fn plant(s: &dyn store::Sink) { s.put() }\n\
         pub fn clean(s: &dyn store::Other) { s.get() }\n",
    );
    let (_, found) = fx.check(&[]);
    assert_eq!(rules_and_items(&found), [("TAU-E001", "app::plant")]);
}

/// `advise` suggests a proof only for functions that stay free of locks through
/// every call, and a refined type only for types that are deserialized.
#[test]
fn advice_follows_reexported_items() {
    let fx = reexport_workspace("advise");
    fx.write("tauten.v2.toml", "[structure]\ndeny_panics = false\n")
        .write(
            "vendor/serde/src/lib.rs",
            "pub trait Deserialize { fn make() -> Self; }\n\
             pub fn read<T: Deserialize>() -> T { T::make() }\n",
        )
        .write(
            "crates/store/src/lib.rs",
            r#"
mod inner {
    static LOCK: std::sync::Mutex<u32> = std::sync::Mutex::new(1);
    pub fn locked() -> u32 { *LOCK.lock().unwrap() }
    pub fn checksum() -> u32 { 1 }
    pub struct Page { pub limit: u32 }
    impl serde::Deserialize for Page { fn make() -> Self { Page { limit: 1 } } }
    pub struct Unread { pub limit: u32 }
}
pub use inner::*;
"#,
        );
    let branchy = |name: &str, callee: &str| {
        format!(
            "pub fn {name}(x: u32) -> u32 {{\n    \
             if x > 1 {{ if x > 2 {{ if x > 3 {{ return store::{callee}(); }} }} }}\n    x\n}}\n"
        )
    };
    let app = [
        branchy("plant", "locked"),
        branchy("clean", "checksum"),
        "pub fn load() -> store::Page { serde::read() }\n".into(),
    ];
    fx.write("crates/app/src/lib.rs", &app.concat());
    let (ok, stdout, stderr) = fx.run(&["advise", "--json"]);
    assert!(ok, "{stderr}");
    let report: Value = serde_json::from_str(&stdout).expect("advise --json");
    let mut targets: Vec<(&str, &str)> = report["items"]
        .as_array()
        .expect("items")
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i["target"].as_str().unwrap()))
        .filter(|(id, _)| matches!(*id, "ADV-PURE-LEAN" | "ADV-REFINED"))
        .collect();
    targets.sort_unstable();
    assert_eq!(
        targets,
        [
            ("ADV-PURE-LEAN", "app::clean"),
            ("ADV-REFINED", "store::inner::Page"),
        ]
    );
}

/// [`pure_app`] with a local stand-in for `tokio` outside the workspace, whose
/// public names differ from its definitions. Only `store` depends on it.
fn external(name: &str, store: &str, app: &str) -> Fixture {
    let fx = pure_app(name, "", store, app);
    fx.package(
        "store",
        "tokio = { path = \"../../vendor/tokio\" }\n",
        store,
    )
    .write(
        "Cargo.toml",
        "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\nexclude = [\"vendor\"]\n",
    )
    .write(
        "vendor/tokio/Cargo.toml",
        "[package]\nname = \"tokio\"\nversion = \"9.0.0\"\nedition = \"2024\"\n",
    )
    .write(
        "vendor/tokio/src/lib.rs",
        r#"
mod hidden {
    pub fn write() {}
    pub fn pure() {}
    pub struct File;
    impl File { pub fn sync_all(&self) {} }
}
pub mod fs { pub use crate::hidden::{File, pure, write}; }
"#,
    );
    fx
}

/// The effect catalog names an external function by its own crate. `app` can
/// reach it without depending on that crate, and rustc then prints the path
/// through `store`.
#[test]
fn an_external_effect_behind_a_reexport_is_found() {
    let fx = external(
        "external",
        r#"
pub use std::fs::write as std_write;
pub use tokio;
pub use tokio::fs::{File, write as tidy};
pub fn wrapped() { tokio::fs::write() }
pub fn checksum() -> u32 { 1 }
"#,
        r#"
pub fn by_crate() { store::tokio::fs::write() }
pub fn by_name() { store::tidy() }
pub fn by_wrapper() { store::wrapped() }
pub fn capture(f: store::File) -> impl Fn() -> usize { move || std::mem::size_of_val(&f) }
pub fn method(f: &store::File) { f.sync_all() }
pub fn standard() { let _ = store::std_write("f", b""); }
pub fn clean() -> u32 { store::checksum() }
"#,
    );
    let (ok, found) = fx.check(&[]);
    assert!(!ok);
    let mut got = rules_and_items(&found);
    got.sort_unstable();
    assert_eq!(
        got,
        [
            ("TAU-E001", "app::by_crate"),
            ("TAU-E001", "app::by_name"),
            ("TAU-E001", "app::by_wrapper"),
            ("TAU-E001", "app::capture"),
            ("TAU-E001", "app::capture::{closure#0}"),
            ("TAU-E001", "app::method"),
            ("TAU-E001", "app::standard"),
        ]
    );
}

/// Membership of the workspace is not a matter of names: neither a binary nor a
/// library called like an external library makes references to that one
/// unresolved.
#[test]
fn an_external_library_may_share_its_name_with_a_member() {
    let member = |name: &str| {
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n")
    };
    let external = "\n[dependencies]\nfrob = { path = \"../../vendor/frob\" }\n";
    let fx = Fixture::new("samename");
    fx.write(
        "Cargo.toml",
        "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\nexclude = [\"vendor\"]\n",
    )
    .write(
        "vendor/frob/Cargo.toml",
        &member("frob").replace("0.1.0", "9.0.0"),
    )
    .write(
        "vendor/frob/src/lib.rs",
        "pub struct Opts(pub u32);\npub fn run(_: Opts) {}\n",
    )
    .write(
        "crates/frob-cli/Cargo.toml",
        &format!(
            "{}\n[[bin]]\nname = \"frob\"\npath = \"src/main.rs\"\n{external}",
            member("frob-cli")
        ),
    )
    .write(
        "crates/frob-cli/src/main.rs",
        "fn main() { frob::run(frob::Opts(1)) }\n",
    );
    let (ok, found) = fx.check(&["--no-config"]);
    assert!(ok && found.is_empty(), "binary: {found:#?}");

    fx.write("crates/frob/Cargo.toml", &member("frob"))
        .write("crates/frob/src/lib.rs", "pub fn other() {}\n");
    let (ok, found) = fx.check(&["--no-config"]);
    assert!(ok && found.is_empty(), "library: {found:#?}");
}

/// Cargo leaves the facts of a deleted target behind, and two packages may each
/// have a `tests/it.rs`. Neither may leak into a later run, whatever order the
/// compilers finished in: hence the repeats.
#[test]
fn facts_outside_the_current_run_are_not_joined() {
    const STORE: &str = "mod inner {\n    \
        #[derive(Clone, Default)] pub struct P { pub x: u32 }\n    \
        pub fn checksum() -> u32 { 1 }\n}\npub use inner::*;\n";
    let no_unresolved = |fx: &Fixture, args: &[&str], why: &str| {
        let (_, found) = fx.check(args);
        assert!(
            !found.iter().any(|(rule, ..)| rule == "TAU-I001"),
            "{why}: {found:#?}"
        );
    };
    for round in 0..8 {
        let fx = pure_app(
            &format!("stale{round}"),
            "",
            "",
            "pub fn f() -> u32 { store::checksum() }\n",
        );
        fx.package(
            "store",
            "\n[dev-dependencies]\napp = { path = \"../app\" }\n",
            STORE,
        )
        .write(
            "crates/store/tests/it.rs",
            "#[test] fn it() { let _ = store::P::default().clone(); app::f(); }\n",
        )
        .write(
            "crates/app/tests/it.rs",
            "fn helper() { app::f(); }\n#[test] fn it() { helper() }\n",
        );
        no_unresolved(&fx, &["--all-targets"], "all targets");
        let tests = fs::read_dir(fx.facts_dir()).expect("facts").filter(|e| {
            let name = e.as_ref().expect("entry").file_name();
            name.to_string_lossy().starts_with("it-test-")
        });
        assert_eq!(tests.count(), 2, "each `it` has its own facts");
        no_unresolved(&fx, &[], "plain run after it");

        fs::remove_file(fx.dir.join("crates/store/tests/it.rs")).expect("remove test");
        fx.write(
            "crates/store/src/lib.rs",
            &STORE.replace("#[derive(Clone, Default)]", ""),
        );
        no_unresolved(&fx, &[], "plain run after the removal");
        no_unresolved(&fx, &["--all-targets"], "all targets after the removal");
    }
}

/// A fresh unit is not recompiled, so the facts of the features last compiled are
/// not those of this run.
#[test]
fn facts_are_those_of_the_features_of_the_current_run() {
    let fx = pure_app(
        "features",
        "",
        "#[cfg(feature = \"disk\")]\npub fn save() { let _ = std::fs::write(\"f\", b\"\"); }\n\
         #[cfg(not(feature = \"disk\"))]\npub fn save() {}\n",
        "pub fn g() { store::save() }\n",
    );
    for name in ["store", "app"] {
        let manifest = fx.dir.join(format!("crates/{name}/Cargo.toml"));
        let text = fs::read_to_string(&manifest).expect("manifest");
        let enables = if name == "app" { "\"store/disk\"" } else { "" };
        fs::write(
            manifest,
            format!("{text}\n[features]\ndisk = [{enables}]\n"),
        )
        .expect("write manifest");
    }
    let plant = [("TAU-E001", "app::g")];
    let disk = ["--", "--features", "disk"];
    for _ in 0..2 {
        assert_eq!(rules_and_items(&fx.check(&disk).1), plant);
        assert_eq!(rules_and_items(&fx.check(&[]).1), []);
    }
}
