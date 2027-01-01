//! End-to-end test for `tauten-v2 emit-lean` (Candidate 4B pure-Rust -> Lean 4, `#218`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("tauten-emit-lean-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).expect("mkdir");
    dir
}

#[test]
fn emits_idiomatic_lean4_for_pure_state_machine() {
    let dir = scratch_dir("sm");
    fs::write(
        dir.join("Cargo.toml"),
        r#"[package]
name = "pure_sm"
version = "0.1.0"
edition = "2024"
"#,
    )
    .unwrap();

    fs::write(
        dir.join("src/lib.rs"),
        r#"
#[derive(Clone, Copy)]
pub enum Phase {
    Idle,
    Running,
    Done,
}

pub struct State {
    pub phase: Phase,
    pub count: u32,
}

pub fn step_count(s: State) -> u32 {
    match s.phase {
        Phase::Idle => 0,
        Phase::Running => s.count.saturating_add(1),
        Phase::Done => s.count,
    }
}
"#,
    )
    .unwrap();

    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");
    let out_dir = dir.join("lean-out");
    let target_dir = dir.join("target-v2");

    let out = Command::new(tauten_v2)
        .args(["emit-lean", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .arg("--out-dir")
        .arg(&out_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn tauten-v2 emit-lean");

    assert!(
        out.status.success(),
        "emit-lean failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let lean_file = out_dir.join("PureSm.lean");
    let lean = fs::read_to_string(&lean_file).expect("read PureSm.lean");
    assert!(
        lean.contains("inductive Phase where"),
        "missing Phase:\n{lean}"
    );
    assert!(
        lean.contains("structure State where"),
        "missing State:\n{lean}"
    );
    assert!(
        lean.contains("def step_count"),
        "missing step_count:\n{lean}"
    );
    assert!(
        !lean.contains("Aeneas.Std.Result"),
        "pure emitter must not emit Aeneas Result monad boilerplate:\n{lean}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn emits_escaped_keywords_unicode_escapes_and_contract_predicates() {
    let dir = scratch_dir("contracts");
    let tauten_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("tauten");
    fs::write(
        dir.join("Cargo.toml"),
        format!(
            r#"[package]
name = "contract_demo"
version = "0.1.0"
edition = "2024"

[dependencies]
tauten = {{ path = {:?} }}
"#,
            tauten_path.display()
        ),
    )
    .unwrap();

    fs::write(
        dir.join("src/lib.rs"),
        r#"
#[tauten::refined(value >= 1 && value <= 100)]
pub struct Pct(u8);

impl Pct {
    pub fn same(self) -> Pct {
        Pct { __set_only_by_try_new: self.__set_only_by_try_new }
    }
}

#[tauten::refined(value.len() <= 9 && !value.is_empty())]
pub struct Name(String);

pub struct Diag {
    pub at: Option<u32>,
    pub end: u32,
}

pub fn render_ansi(flag: bool) -> &'static str {
    if flag { "\x1b[1;31m" } else { "\x1b[0m" }
}

pub fn base_budget(total: u32) -> u32 {
    total / 2
}

#[tauten::pure]
#[tauten::requires(total > 0)]
#[tauten::ensures(result.saturating_add(base_budget(total)) == total)]
pub fn remaining_budget(total: u32) -> u32 {
    total.saturating_sub(base_budget(total))
}
"#,
    )
    .unwrap();

    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");
    let out_dir = dir.join("lean-out");
    let pred_dir = dir.join("lean-pred-out");
    let target_dir = dir.join("target-v2");

    let out = Command::new(tauten_v2)
        .args(["emit-lean", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .arg("--out-dir")
        .arg(&out_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn emit-lean");
    assert!(
        out.status.success(),
        "emit-lean failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let lean = fs::read_to_string(out_dir.join("ContractDemo.lean")).expect("read lean");
    assert!(
        lean.contains("at_ : (Option Nat)"),
        "must escape Lean keyword `at` (#241):\n{lean}"
    );
    assert!(
        lean.contains("\\u001b[1;31m"),
        "must emit Lean \\uXXXX string escapes (#241):\n{lean}"
    );
    assert!(
        !lean.contains("\\u{"),
        "must not emit Rust \\u{{..}} escapes (#241):\n{lean}"
    );
    assert!(
        lean.contains("structure Pct where\n  f0 : Nat"),
        "the field of a refined type is `f0`, as in any tuple struct:\n{lean}"
    );
    assert!(
        lean.contains("({ f0 := "),
        "a struct literal names the field as the structure does:\n{lean}"
    );
    assert!(
        lean.contains("(value.length)") && lean.contains("(value.isEmpty)"),
        "the length in a predicate:\n{lean}"
    );
    assert!(
        !lean.contains("set_only_by_try_new"),
        "the name that #[refined] gives its field must not leak (#333):\n{lean}"
    );
    assert!(
        lean.contains("def remaining_budget"),
        "contracted pure fn must not be skipped (#245):\n{lean}"
    );
    assert!(
        lean.contains("def remaining_budget_requires"),
        "missing *_requires predicate (#245):\n{lean}"
    );
    assert!(
        lean.contains("def remaining_budget_ensures"),
        "missing *_ensures predicate (#245):\n{lean}"
    );
    assert!(
        lean.contains("(base_budget total)"),
        "relational contract must call local helper (#245):\n{lean}"
    );

    // Verify `--predicates-only` emits `*_check`, `*_requires`, `*_ensures` without structs.
    let pred_out = Command::new(tauten_v2)
        .args(["emit-lean", "--predicates-only", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(dir.join("target-v2-pred"))
        .arg("--out-dir")
        .arg(&pred_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn emit-lean --predicates-only");
    assert!(
        pred_out.status.success(),
        "emit-lean --predicates-only failed:\n{}",
        String::from_utf8_lossy(&pred_out.stderr)
    );
    let pred_lean = fs::read_to_string(pred_dir.join("ContractDemo.lean")).expect("read pred lean");
    assert!(
        !pred_lean.contains("structure Diag"),
        "--predicates-only should skip structs:\n{pred_lean}"
    );
    assert!(
        pred_lean.contains("Pct_check"),
        "--predicates-only must keep *_check:\n{pred_lean}"
    );
    assert!(
        pred_lean.contains("remaining_budget_requires"),
        "--predicates-only must keep *_requires:\n{pred_lean}"
    );

    let _ = fs::remove_dir_all(&dir);
}
