//! End-to-end MIR -> Analyzer Sovel checks integration tests (`2.0-M2`:
//! `#212`, `#213`, `#214`, `#140`, `#193`).
//!
//! Compiles real Rust crates via `tauten-driver` (`rustc_driver`), runs
//! `tauten-analyzer` directly on the emitted `.facts.json`, and checks both
//! positive Sovel attacks and clean negative controls.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use tauten_analyzer::analyze_workspace;
use tauten_analyzer::config::V2Config;
use tauten_analyzer::persisted::{compute_persisted_lock, write_persisted_lock};
use tauten_facts::load_dir;

fn scratch_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("tauten-sovel-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).expect("mkdir");
    dir
}

fn extract_fixture(dir: &Path) -> Vec<tauten_facts::CrateFacts> {
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");
    let facts_dir = dir.join("facts");
    let target_dir = dir.join("target-v2");

    let out = Command::new(tauten_v2)
        .args(["extract", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--facts-dir")
        .arg(&facts_dir)
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn tauten-v2");

    assert!(
        out.status.success(),
        "tauten-v2 extract failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    load_dir(&facts_dir).expect("load facts")
}

#[test]
fn end_to_end_sovel_attacks_and_clean_controls() {
    let dir = scratch_dir("e2e");
    fs::write(
        dir.join("Cargo.toml"),
        r#"[package]
name = "sovel_fixture"
version = "0.1.0"
edition = "2024"
"#,
    )
    .unwrap();

    fs::write(
        dir.join("src/lib.rs"),
        r#"
use std::sync::Mutex;

// --- #212: Component capability budgets + closure capture (A55/A68) ---
pub mod domain {
    pub fn pure_math(x: u32) -> u32 {
        x.saturating_add(1)
    }

    pub fn sneaky_closure_leak() -> Box<dyn Fn()> {
        Box::new(|| {
            let _ = std::fs::write("/tmp/leak", b"oops");
        })
    }
}

pub mod storage {
    pub fn save_ok(path: &str) -> std::io::Result<()> {
        std::fs::write(path, b"ok")
    }
}

// --- #213: MIR protocol checks (A17/A18, A20, A08, A40) ---
pub struct Tx {
    pub id: u64,
}
impl Tx {
    pub fn commit(self) {
        core::mem::forget(self);
    }
}
impl Drop for Tx {
    fn drop(&mut self) {}
}

pub fn tx_early_question_mark_drops(fail: bool) -> Result<(), &'static str> {
    let tx = Tx { id: 1 };
    if fail {
        Err("boom")?;
    }
    tx.commit();
    Ok(())
}

pub fn tx_clean_commit() {
    let tx = Tx { id: 2 };
    tx.commit();
}

pub fn dropped_thread_handle() {
    let _jh = std::thread::spawn(|| 1 + 1);
}

pub fn joined_thread_handle() {
    let jh = std::thread::spawn(|| 1 + 1);
    let _ = jh.join();
}

pub async fn yield_once() {}

pub async fn bad_guard_across_await(m: &Mutex<u32>) -> u32 {
    let g = m.lock().unwrap();
    yield_once().await;
    *g
}

pub async fn clean_guard_dropped_before_await(m: &Mutex<u32>) -> u32 {
    let val = {
        let g = m.lock().unwrap();
        *g
    };
    yield_once().await;
    val
}

#[unsafe(no_mangle)]
pub extern "C" fn bad_ffi_panic(x: u32) -> u32 {
    assert!(x > 0);
    x
}

#[unsafe(no_mangle)]
pub extern "C" fn clean_ffi_no_unwind(x: u32) -> u32 {
    x.wrapping_add(1)
}

// --- #140: Transitive persisted shape ---
pub struct TapeSeed {
    pub cfg: NestedCfg,
}
pub struct NestedCfg {
    pub retries: u32,
    pub label: String,
}

// --- #193: Intra-crate module cycle + component boundary ---
pub mod alpha {
    pub fn entry() -> u32 {
        crate::beta::helper() + 1
    }
}
pub mod beta {
    pub fn helper() -> u32 {
        crate::alpha::entry().wrapping_add(1)
    }
}
"#,
    )
    .unwrap();

    let cfg: V2Config = toml::from_str(
        r#"
        [components.domain]
        match = ["sovel_fixture::domain::**"]
        effects = []

        [components.storage]
        match = ["sovel_fixture::storage::**"]
        effects = ["fs.write"]

        [components.alpha]
        match = ["sovel_fixture::alpha"]
        allowed_deps = ["beta"]

        [components.beta]
        match = ["sovel_fixture::beta"]
        allowed_deps = []

        [protocol]
        must_finish = ["sovel_fixture::Tx"]

        [persisted]
        types = ["sovel_fixture::TapeSeed"]
        "#,
    )
    .unwrap();

    let crates = extract_fixture(&dir);

    // Record initial persisted lock, then verify clean match and drift detection.
    let pers = compute_persisted_lock(&crates, &cfg);
    assert!(
        pers.lock.shapes["sovel_fixture::TapeSeed"]
            .covered_adts
            .contains_key("sovel_fixture::NestedCfg"),
        "transitive persisted lock must cover NestedCfg"
    );
    write_persisted_lock(&dir.join("tauten-persisted.lock"), &pers.lock).unwrap();

    let report = analyze_workspace(&crates, &cfg, Some(&dir));

    // #212: sneaky_closure_leak caught; pure_math & storage::save_ok clean!
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-E001" && d.item == "sovel_fixture::domain::sneaky_closure_leak"),
        "expected TAU-E001 on sneaky_closure_leak: {:?}",
        report.diagnostics
    );
    assert!(
        !report.diagnostics.iter().any(|d| d.rule == "TAU-E001"
            && (d.item == "sovel_fixture::domain::pure_math"
                || d.item == "sovel_fixture::storage::save_ok")),
        "clean functions must not trigger TAU-E001: {:?}",
        report.diagnostics
    );

    // #213: TAU-R006 catches `?` early drop, does NOT flag clean commit!
    assert!(
        report.diagnostics.iter().any(
            |d| d.rule == "TAU-R006" && d.item == "sovel_fixture::tx_early_question_mark_drops"
        ),
        "expected TAU-R006 on tx_early_question_mark_drops: {:?}",
        report.diagnostics
    );
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-R006" && d.item == "sovel_fixture::tx_clean_commit"),
        "tx_clean_commit must not trigger TAU-R006: {:?}",
        report.diagnostics
    );

    // #213: TAU-A020 catches dropped JoinHandle, does NOT flag joined handle!
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-A020" && d.item == "sovel_fixture::dropped_thread_handle"),
        "expected TAU-A020 on dropped_thread_handle: {:?}",
        report.diagnostics
    );
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-A020" && d.item == "sovel_fixture::joined_thread_handle"),
        "joined_thread_handle must not trigger TAU-A020: {:?}",
        report.diagnostics
    );

    // #213: TAU-A008 catches MutexGuard across .await, does NOT flag guard dropped before .await!
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-A008" && d.item.contains("bad_guard_across_await")),
        "expected TAU-A008 on bad_guard_across_await: {:?}",
        report.diagnostics
    );
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-A008" && d.item.contains("clean_guard_dropped_before_await")),
        "clean_guard_dropped_before_await must not trigger TAU-A008: {:?}",
        report.diagnostics
    );

    // #213: TAU-U003 catches extern "C" panic, does NOT flag wrapping_add!
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U003" && d.item == "sovel_fixture::bad_ffi_panic"),
        "expected TAU-U003 on bad_ffi_panic: {:?}",
        report.diagnostics
    );
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U003" && d.item == "sovel_fixture::clean_ffi_no_unwind"),
        "clean_ffi_no_unwind must not trigger TAU-U003: {:?}",
        report.diagnostics
    );

    // #193: cycle between alpha and beta detected AND boundary violation beta -> alpha flagged!
    assert!(
        report.modules.crates[0]
            .cycles
            .iter()
            .any(|c| c.modules.contains(&"sovel_fixture::alpha".to_owned())
                && c.modules.contains(&"sovel_fixture::beta".to_owned())),
        "expected alpha<->beta module cycle: {:?}",
        report.modules
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-M002" && d.item == "sovel_fixture::beta"),
        "expected TAU-M002 boundary violation on beta -> alpha: {:?}",
        report.diagnostics
    );

    // #140: persisted lock passes cleanly when unchanged.
    assert!(
        !report.diagnostics.iter().any(|d| d.rule == "TAU-P001"),
        "unchanged persisted lock should have no TAU-P001: {:?}",
        report.diagnostics
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn marker_proc_macros_survive_into_after_analysis_without_toml_duplication() {
    // #236: #[tauten::must_finish], #[tauten::startup], #[tauten::persisted],
    // #[tauten::non_suspendable], and #[tauten::pure] must survive macro expansion
    // into tauten-driver's after_analysis without duplicating them in tauten.toml.
    let dir = scratch_dir("markers");
    let workspace_tauten = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("tauten");
    fs::write(
        dir.join("Cargo.toml"),
        format!(
            r#"[package]
name = "marker_fixture"
version = "0.1.0"
edition = "2024"

[dependencies]
tauten = {{ path = "{}" }}
"#,
            workspace_tauten.display()
        ),
    )
    .unwrap();

    fs::write(
        dir.join("src/lib.rs"),
        r#"
#[tauten::must_finish]
pub struct LinearTx(pub u32);
impl Drop for LinearTx {
    fn drop(&mut self) {}
}
impl LinearTx {
    pub fn commit(self) {
        core::mem::forget(self);
    }
}

#[tauten::non_suspendable]
pub struct CustomGuard(pub u32);

#[tauten::persisted]
pub struct SavedState {
    pub version: u32,
}

#[tauten::pure]
pub fn pure_add(a: u32, b: u32) -> u32 {
    a.saturating_add(b)
}

#[tauten::pure]
pub fn impure_marked_pure() -> std::io::Result<()> {
    std::fs::write("/tmp/pure-violation", b"no")
}

#[tauten::pure]
impl SavedState {
    pub fn next_version(&self) -> u32 {
        self.version.saturating_add(1)
    }
}

#[tauten::startup]
pub fn boot() -> tauten::cap::WallClock {
    tauten::cap::WallClock::system()
}

pub fn sneaky_mint() -> tauten::cap::WallClock {
    tauten::cap::WallClock::system()
}

pub fn leak_tx() {
    let _tx = LinearTx(1);
}

pub async fn yield_once() {}

pub async fn bad_await_custom_guard() {
    let g = CustomGuard(7);
    yield_once().await;
    let _ = g.0;
}
"#,
    )
    .unwrap();

    let crates = extract_fixture(&dir);
    let cf = crates
        .iter()
        .find(|c| c.crate_name == "marker_fixture")
        .expect("marker_fixture facts");

    // Verify all 5 marker attributes survived into CrateFacts.
    let tx_adt = cf
        .adts
        .iter()
        .find(|a| a.def_path == "marker_fixture::LinearTx")
        .expect("LinearTx ADT");
    assert!(
        tx_adt.attrs.iter().any(|a| a == "tauten::must_finish"),
        "expected tauten::must_finish on LinearTx, got {:?}",
        tx_adt.attrs
    );
    let guard_adt = cf
        .adts
        .iter()
        .find(|a| a.def_path == "marker_fixture::CustomGuard")
        .expect("CustomGuard ADT");
    assert!(
        guard_adt
            .attrs
            .iter()
            .any(|a| a == "tauten::non_suspendable"),
        "expected tauten::non_suspendable on CustomGuard, got {:?}",
        guard_adt.attrs
    );
    let saved_adt = cf
        .adts
        .iter()
        .find(|a| a.def_path == "marker_fixture::SavedState")
        .expect("SavedState ADT");
    assert!(
        saved_adt.attrs.iter().any(|a| a == "tauten::persisted"),
        "expected tauten::persisted on SavedState, got {:?}",
        saved_adt.attrs
    );
    let boot_fn = cf
        .items
        .iter()
        .find(|i| i.def_path == "marker_fixture::boot")
        .expect("boot item");
    assert!(
        boot_fn.attrs.iter().any(|a| a == "tauten::startup"),
        "expected tauten::startup on boot, got {:?}",
        boot_fn.attrs
    );
    let pure_fn = cf
        .items
        .iter()
        .find(|i| i.def_path == "marker_fixture::pure_add")
        .expect("pure_add item");
    assert!(
        pure_fn.attrs.iter().any(|a| a == "tauten::pure"),
        "expected tauten::pure on pure_add, got {:?}",
        pure_fn.attrs
    );
    let impl_pure = cf
        .items
        .iter()
        .find(|i| i.def_path == "marker_fixture::SavedState::next_version")
        .expect("SavedState::next_version item");
    assert!(
        impl_pure.attrs.iter().any(|a| a == "tauten::pure"),
        "expected tauten::pure propagated onto impl method, got {:?}",
        impl_pure.attrs
    );

    // Zero TOML config: all rules must fire purely from #[tauten::*] attributes!
    let report = analyze_workspace(&crates, &V2Config::default(), Some(&dir));
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-R006" && d.item == "marker_fixture::leak_tx"),
        "expected TAU-R006 from #[tauten::must_finish]: {:?}",
        report.diagnostics
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-A008" && d.item.contains("bad_await_custom_guard")),
        "expected TAU-A008 from #[tauten::non_suspendable]: {:?}",
        report.diagnostics
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-S050" && d.item == "marker_fixture::sneaky_mint"),
        "expected TAU-S050 on sneaky_mint from #[tauten::startup]: {:?}",
        report.diagnostics
    );
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-S050" && d.item == "marker_fixture::boot"),
        "boot marked #[tauten::startup] must not trigger TAU-S050: {:?}",
        report.diagnostics
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-E001" && d.item == "marker_fixture::impure_marked_pure"),
        "expected TAU-E001 on impure #[tauten::pure] item with zero TOML: {:?}",
        report.diagnostics
    );
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-E001" && d.item == "marker_fixture::pure_add"),
        "clean #[tauten::pure] item must not trigger TAU-E001: {:?}",
        report.diagnostics
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-P001" && d.item == "marker_fixture::SavedState"),
        "expected TAU-P001 from #[tauten::persisted]: {:?}",
        report.diagnostics
    );

    let _ = fs::remove_dir_all(&dir);
}
