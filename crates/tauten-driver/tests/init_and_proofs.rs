//! End-to-end tests for `cargo tauten init` and `cargo tauten proofs` (`#222`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir(name: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("tauten-init-proofs-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).expect("mkdir");
    dir
}

#[test]
fn init_generates_passing_config_and_proofs_runs_gate_script() {
    let dir = scratch_dir("e2e");
    fs::write(
        dir.join("Cargo.toml"),
        r#"[package]
name = "init_demo"
version = "0.1.0"
edition = "2024"
"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/lib.rs"),
        r#"
pub fn pure_add(a: u32, b: u32) -> u32 {
    a.saturating_add(b)
}
"#,
    )
    .unwrap();

    let cargo_tauten = env!("CARGO_BIN_EXE_cargo-tauten");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");
    let target_dir = dir.join("target-v2");

    // 1. `cargo tauten init --write` generates tauten.v2.toml locking pure crate to effects = [].
    let init_out = Command::new(cargo_tauten)
        .args(["tauten", "init", "--write", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn cargo-tauten init");
    assert!(
        init_out.status.success(),
        "init failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&init_out.stdout),
        String::from_utf8_lossy(&init_out.stderr)
    );
    let cfg_text = fs::read_to_string(dir.join("tauten.v2.toml")).expect("read tauten.v2.toml");
    assert!(
        cfg_text.contains("[components.init_demo]") && cfg_text.contains("effects = []"),
        "expected pure init_demo budget:\n{cfg_text}"
    );

    // 2. `cargo tauten check --no-extract` passes cleanly against generated config.
    let check_out = Command::new(cargo_tauten)
        .args(["tauten", "check", "--no-extract", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn cargo-tauten check");
    assert!(
        check_out.status.success(),
        "check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check_out.stdout),
        String::from_utf8_lossy(&check_out.stderr)
    );

    // 3. `cargo tauten proofs` runs proofs/gate.sh and verifies CALIBRATE_SUMMARY failures=0.
    fs::create_dir_all(dir.join("proofs")).unwrap();
    fs::write(
        dir.join("proofs/gate.sh"),
        "#!/usr/bin/env bash\necho 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=0'\n",
    )
    .unwrap();
    let ok_proofs = Command::new(cargo_tauten)
        .args(["tauten", "proofs", "--json", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .output()
        .expect("spawn cargo-tauten proofs");
    assert!(
        ok_proofs.status.success(),
        "proofs should pass:\n{}",
        String::from_utf8_lossy(&ok_proofs.stdout)
    );

    // 4. Non-zero calibration failures in CALIBRATE_SUMMARY fail `cargo tauten proofs` even if script exits 0.
    fs::write(
        dir.join("proofs/gate.sh"),
        "#!/usr/bin/env bash\necho 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1'\n",
    )
    .unwrap();
    let bad_proofs = Command::new(cargo_tauten)
        .args(["tauten", "proofs", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .output()
        .expect("spawn cargo-tauten proofs (fail case)");
    assert!(
        !bad_proofs.status.success(),
        "proofs must fail when CALIBRATE_SUMMARY reports failures=1"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_supports_version_and_subcommand_help() {
    let cargo_tauten = env!("CARGO_BIN_EXE_cargo-tauten");

    for flag in ["--version", "-V"] {
        let out = Command::new(cargo_tauten)
            .arg(flag)
            .output()
            .expect("spawn cargo-tauten --version");
        assert!(out.status.success(), "{flag} failed");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.trim() == format!("cargo-tauten {}", env!("CARGO_PKG_VERSION")),
            "unexpected {flag} output: {stdout:?}"
        );
    }

    for sub in [
        "check",
        "init",
        "proofs",
        "emit-lean",
        "modules",
        "structure",
    ] {
        let out = Command::new(cargo_tauten)
            .args(["tauten", sub, "--help"])
            .output()
            .expect("spawn cargo-tauten <subcmd> --help");
        assert!(out.status.success(), "{sub} --help failed");
    }
}
