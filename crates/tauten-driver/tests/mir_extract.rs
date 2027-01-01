//! End-to-end MIR extraction tests for `tauten-driver` and `tauten-v2` (#211).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use tauten_facts::{CallKind, CaptureKind, ItemKind, UnsafeKind, load_dir, transitive_adt_graph};

fn scratch_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("tauten-v2-test-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).expect("mkdir");
    dir
}

#[test]
fn extracts_calls_captures_dyn_unsafe_drops_adts_and_await_live() {
    let dir = scratch_dir("full");
    fs::write(
        dir.join("Cargo.toml"),
        r#"[package]
name = "mir_fixture"
version = "0.1.0"
edition = "2024"
"#,
    )
    .expect("write Cargo.toml");

    fs::write(
        dir.join("src/lib.rs"),
        r#"
use std::sync::Mutex;

pub const LIMIT: usize = 1 + 2;
pub static GLOBAL_LIMIT: usize = LIMIT * 2;

pub struct WriteCap {
    pub root: String,
}

impl WriteCap {
    pub fn write(&self, path: &str) -> std::io::Result<()> {
        std::fs::write(path, b"ok")
    }
}

pub type AliasedCap = WriteCap;

pub struct OuterConfig {
    pub nested: InnerConfig,
}

pub struct InnerConfig {
    pub cap: Option<AliasedCap>,
}

pub trait Worker {
    fn work(&self);
}

pub struct RealWorker;
impl Worker for RealWorker {
    fn work(&self) {
        let _ = std::time::SystemTime::now();
    }
}

pub fn call_concrete() {
    let w = RealWorker;
    w.work();
}

pub fn call_generic<W: Worker>(w: &W) {
    w.work();
}

pub fn closure_capture_and_dyn(cap: WriteCap) -> Box<dyn Fn()> {
    let f = move || {
        let _ = cap.write("x");
    };
    Box::new(f)
}

pub unsafe fn danger_fn() {}

pub fn unsafe_ops(p: *const u32) -> u32 {
    unsafe {
        danger_fn();
        *p
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn c_export(x: u32) -> u32 {
    assert!(x > 0);
    x
}

pub struct MustFinishTx(pub u32);
impl Drop for MustFinishTx {
    fn drop(&mut self) {}
}
impl MustFinishTx {
    pub fn commit(self) {
        core::mem::forget(self);
    }
}

pub fn drops_tx_normally() {
    let _tx = MustFinishTx(1);
}

pub fn commits_tx_cleanly() {
    let tx = MustFinishTx(2);
    tx.commit();
}

pub fn drops_tx_on_err(flag: bool) -> Result<(), &'static str> {
    let tx = MustFinishTx(3);
    if flag {
        return Err("boom");
    }
    tx.commit();
    Ok(())
}

async fn yield_once() {}

pub async fn holds_guard_across_await(m: &Mutex<u32>) {
    let _g = m.lock().ok();
    yield_once().await;
}

pub async fn drops_guard_before_await(m: &Mutex<u32>) {
    {
        let _g = m.lock().ok();
    }
    yield_once().await;
}
"#,
    )
    .expect("write src/lib.rs");

    let target_dir = dir.join("target-v2");
    let facts_dir = dir.join("facts");
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let driver = env!("CARGO_BIN_EXE_tauten-driver");

    let out = Command::new(tauten_v2)
        .args([
            "extract",
            "--manifest-path",
            dir.join("Cargo.toml").to_str().unwrap(),
            "--target-dir",
            target_dir.to_str().unwrap(),
            "--facts-dir",
            facts_dir.to_str().unwrap(),
            "--json",
        ])
        .env("TAUTEN_DRIVER_BIN", driver)
        .output()
        .expect("run tauten-v2");

    assert!(
        out.status.success(),
        "tauten-v2 failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let crates = load_dir(&facts_dir).expect("load facts");
    assert_eq!(crates.len(), 1, "expected 1 crate fact file");
    let cf = &crates[0];
    assert_eq!(cf.crate_name, "mir_fixture");

    let item = |suffix: &str| {
        cf.items
            .iter()
            .find(|i| i.def_path == suffix)
            .unwrap_or_else(|| {
                let names: Vec<_> = cf.items.iter().map(|i| i.def_path.as_str()).collect();
                panic!("missing item `{suffix}`; available: {names:#?}")
            })
    };

    // 1. Transitive ADT graph resolves through type aliases (`AliasedCap` -> `WriteCap`).
    let adt_graph = transitive_adt_graph(&crates);
    let outer = cf
        .adts
        .iter()
        .find(|a| a.def_path == "mir_fixture::OuterConfig")
        .expect("OuterConfig");
    let reach = &adt_graph[&outer.def_key];
    assert!(
        reach.iter().any(|d| d.path == "mir_fixture::WriteCap"),
        "expected OuterConfig -> WriteCap via InnerConfig + AliasedCap, got {:?}",
        reach
    );

    // 2. Monomorphic trait call resolves to concrete impl; generic stays at trait method.
    let concrete = item("mir_fixture::call_concrete");
    let work_call = concrete
        .calls
        .iter()
        .find(|c| c.callee.ends_with("::work") && c.kind == CallKind::Direct)
        .unwrap_or_else(|| {
            panic!(
                "expected concrete impl call to ::work, got {:?}",
                concrete.calls
            )
        });
    let impl_item = item(&work_call.callee);
    assert!(
        impl_item
            .calls
            .iter()
            .any(|c| c.callee.contains("SystemTime") && c.callee.ends_with("::now")),
        "expected resolved impl item to call SystemTime::now, got {:?}",
        impl_item.calls
    );
    let generic = item("mir_fixture::call_generic");
    assert!(
        generic
            .calls
            .iter()
            .any(|c| c.kind == CallKind::TraitMethod && c.callee.ends_with("Worker::work")),
        "expected TraitMethod Worker::work, got {:?}",
        generic.calls
    );

    // 3. Closure captures `WriteCap` by value (A55/A68), and parent coerces closure to `dyn Fn`.
    let parent = item("mir_fixture::closure_capture_and_dyn");
    assert!(
        parent
            .dyn_coercions
            .iter()
            .any(|d| d.target_trait.path.ends_with("::Fn")),
        "expected dyn Fn coercion, got {:?}",
        parent.dyn_coercions
    );
    let closure = cf
        .items
        .iter()
        .find(|i| i.kind == ItemKind::Closure && i.def_path.contains("closure_capture_and_dyn"))
        .expect("expected closure item");
    assert!(
        closure.captures.iter().any(|c| {
            c.capture_kind == CaptureKind::ByValue
                && c.ty.defs.iter().any(|d| d.path == "mir_fixture::WriteCap")
        }),
        "expected WriteCap ByValue capture, got {:?}",
        closure.captures
    );
    let write_call = closure
        .calls
        .iter()
        .find(|c| c.callee.ends_with("::write"))
        .unwrap_or_else(|| panic!("expected closure call to ::write, got {:?}", closure.calls));
    let write_impl = item(&write_call.callee);
    assert!(
        write_impl
            .calls
            .iter()
            .any(|c| c.callee == "std::fs::write"),
        "expected WriteCap::write to call std::fs::write, got {:?}",
        write_impl.calls
    );

    // 4. Unsafe block + unsafe call + raw ptr deref (A43) and extern "C" unwind check (A40).
    let u = item("mir_fixture::unsafe_ops");
    assert!(
        u.unsafe_sites
            .iter()
            .any(|s| s.kind == UnsafeKind::UnsafeBlock)
    );
    assert!(
        u.unsafe_sites
            .iter()
            .any(|s| s.kind == UnsafeKind::UnsafeCall)
    );
    assert!(
        u.unsafe_sites
            .iter()
            .any(|s| s.kind == UnsafeKind::RawPtrDeref)
    );

    let c_exp = item("mir_fixture::c_export");
    assert_eq!(c_exp.abi, "C");
    assert!(c_exp.is_exported_extern);
    assert!(c_exp.may_unwind, "assert! in extern C must flag may_unwind");

    // 5. MIR drops: normal drop & error-path drop caught; cleanly committed tx has ZERO drops!
    let has_tx_drop = |name: &str| {
        item(name).drops.iter().any(|d| {
            !d.is_unwind
                && d.ty
                    .defs
                    .iter()
                    .any(|d| d.path == "mir_fixture::MustFinishTx")
        })
    };
    assert!(has_tx_drop("mir_fixture::drops_tx_normally"));
    assert!(!has_tx_drop("mir_fixture::commits_tx_cleanly"));
    assert!(has_tx_drop("mir_fixture::drops_tx_on_err"));

    // 6. Coroutine await-live types (A08): guard held across .await is caught; dropped before is clean!
    let bad_coro = cf
        .items
        .iter()
        .find(|i| i.kind == ItemKind::Coroutine && i.def_path.contains("holds_guard_across_await"))
        .expect("expected coroutine for holds_guard_across_await");
    assert!(
        bad_coro.await_live_types.iter().any(|a| a
            .ty
            .defs
            .iter()
            .any(|d| d.path.ends_with("MutexGuard"))),
        "expected MutexGuard live across await, got {:?}",
        bad_coro.await_live_types
    );
    let good_coro = cf
        .items
        .iter()
        .find(|i| i.kind == ItemKind::Coroutine && i.def_path.contains("drops_guard_before_await"))
        .expect("expected coroutine for drops_guard_before_await");
    assert!(
        !good_coro.await_live_types.iter().any(|a| a
            .ty
            .defs
            .iter()
            .any(|d| d.path.ends_with("MutexGuard"))),
        "expected no MutexGuard live across await, got {:?}",
        good_coro.await_live_types
    );

    let _ = fs::remove_dir_all(&dir);
}
