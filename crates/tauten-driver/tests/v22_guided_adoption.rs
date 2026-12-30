//! End-to-end integration tests for tauten 2.2 guided adoption features
//! (`#242`, `#243`, `#244`, `#246`):
//! - `cargo tauten init --agent-guide`
//! - per-component `strict_ambient` + `startup --write-ratchet` + `core::net::Ipv4Addr` pure fix
//! - `cargo tauten advise --markdown` & `--json` (always exit 0, high-precision co-signals)

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("tauten-v22-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).expect("mkdir");
    dir
}

#[test]
fn init_agent_guide_startup_ratchet_and_advise_end_to_end() {
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");

    // 1. `init --agent-guide` prints the 1-page trigger table without needing a workspace.
    let guide = Command::new(tauten_v2)
        .args(["init", "--agent-guide"])
        .output()
        .expect("spawn init --agent-guide");
    assert!(guide.status.success());
    let guide_txt = String::from_utf8_lossy(&guide.stdout);
    assert!(guide_txt.contains("Tauten 2.2 Agent Trigger Table"));
    assert!(guide_txt.contains("tauten::cap::"));
    assert!(guide_txt.contains("#[tauten::refined"));

    // 2. Build a small crate exercising pure `Ipv4Addr`, ambient `std::fs::read`,
    //    and a `Drop` + consuming `finish(self)` candidate.
    let dir = scratch_dir("guided");
    fs::write(
        dir.join("Cargo.toml"),
        r#"[package]
name = "guided_app"
version = "0.1.0"
edition = "2024"
"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/lib.rs"),
        r#"
pub mod pure_net {
    pub fn loopback() -> std::net::Ipv4Addr {
        std::net::Ipv4Addr::new(127, 0, 0, 1)
    }
}

pub mod io_mod {
    pub fn read_cfg() -> std::io::Result<String> {
        std::fs::read_to_string("config.toml")
    }
}

pub struct Tx {
    pub active: bool,
}

impl Tx {
    pub fn finish(mut self) {
        self.active = false;
        core::mem::forget(self);
    }
}

impl Drop for Tx {
    fn drop(&mut self) {}
}
"#,
    )
    .unwrap();

    fs::write(
        dir.join("tauten.v2.toml"),
        r#"
[components.pure_net]
match = ["guided_app::pure_net"]
effects = []
strict_ambient = true

[components.io_mod]
match = ["guided_app::io_mod"]
effects = ["fs.read"]
strict_ambient = true

[startup]
enabled = true
ratchet_file = "tauten-startup-ratchet.toml"
"#,
    )
    .unwrap();

    let target_dir = dir.join("target-v2");
    let facts_dir = target_dir.join("facts");

    // 3. Before ratcheting, `check` fails on `io_mod::read_cfg` (with help hint)
    //    and does NOT flag `pure_net::loopback`.
    let check1 = Command::new(tauten_v2)
        .args(["check", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn check");
    assert!(!check1.status.success(), "expected TAU-S050 before ratchet");
    let c1_out = String::from_utf8_lossy(&check1.stdout);
    assert!(c1_out.contains("TAU-S050"), "stdout:\n{c1_out}");
    assert!(c1_out.contains("help:"), "expected help hint:\n{c1_out}");
    assert!(
        !c1_out.contains("pure_net::loopback"),
        "Ipv4Addr::new must not trigger TAU-E001 or TAU-S050:\n{c1_out}"
    );

    // 4. Write startup ratchet -> subsequent `check --no-extract` passes!
    let write_r = Command::new(tauten_v2)
        .args(["startup", "--no-extract", "--write-ratchet", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--facts-dir")
        .arg(&facts_dir)
        .output()
        .expect("spawn startup --write-ratchet");
    assert!(
        write_r.status.success(),
        "startup --write-ratchet failed:\n{}",
        String::from_utf8_lossy(&write_r.stderr)
    );

    let check2 = Command::new(tauten_v2)
        .args(["check", "--no-extract", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--facts-dir")
        .arg(&facts_dir)
        .output()
        .expect("spawn check after ratchet");
    assert!(
        check2.status.success(),
        "expected check to pass with exact startup ratchet:\n{}",
        String::from_utf8_lossy(&check2.stdout)
    );

    // 5. `advise --markdown` always exits 0 and detects `ADV-MUST-FINISH` + `ADV-CAP` + `ADV-RATCHET`.
    let adv = Command::new(tauten_v2)
        .args(["advise", "--no-extract", "--markdown", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--facts-dir")
        .arg(&facts_dir)
        .output()
        .expect("spawn advise --markdown");
    assert!(adv.status.success(), "advise must always exit 0");
    let adv_md = String::from_utf8_lossy(&adv.stdout);
    assert!(adv_md.contains("ADV-MUST-FINISH"), "expected Tx co-signal:\n{adv_md}");
    assert!(adv_md.contains("ADV-CAP"), "expected ambient I/O cap advice:\n{adv_md}");
    assert!(adv_md.contains("ADV-RATCHET"), "expected startup ratchet debt:\n{adv_md}");

    let _ = fs::remove_dir_all(&dir);
}
