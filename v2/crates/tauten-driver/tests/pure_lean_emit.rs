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
