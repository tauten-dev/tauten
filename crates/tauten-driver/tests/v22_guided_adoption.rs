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
    assert!(guide_txt.contains("Tauten 2.4 Agent Trigger Table"));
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
        .args([
            "startup",
            "--no-extract",
            "--write-ratchet",
            "--manifest-path",
        ])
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
    assert!(
        adv_md.contains("ADV-MUST-FINISH"),
        "expected Tx co-signal:\n{adv_md}"
    );
    assert!(
        adv_md.contains("ADV-CAP"),
        "expected ambient I/O cap advice:\n{adv_md}"
    );
    assert!(
        adv_md.contains("ADV-RATCHET"),
        "expected startup ratchet debt:\n{adv_md}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn v23_path_io_open_handle_and_shrink_only_write_ratchet() {
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");

    let dir = scratch_dir("v23_hardening");
    fs::write(
        dir.join("Cargo.toml"),
        r#"[package]
name = "hardening_app"
version = "0.1.0"
edition = "2024"
"#,
    )
    .unwrap();
    fs::write(
        dir.join("tauten.v2.toml"),
        r#"
[components.io_mod]
match = ["hardening_app::io_mod"]
effects = ["fs.read", "fs.write"]
strict_ambient = true

[startup]
enabled = true
ratchet_file = "tauten-startup-ratchet.toml"
"#,
    )
    .unwrap();

    // Baseline: `check_exists` calls `Path::exists` (1 ambient site, #249),
    // `use_open_file` operates on an already-open `&File` + `Metadata` + `OpenOptions` builder (0 ambient sites, #251!),
    // `read_two` has 2 ambient `std::fs::read` calls.
    fs::write(
        dir.join("src/lib.rs"),
        r#"
pub mod io_mod {
    use std::fs::{File, OpenOptions};
    use std::path::Path;

    pub fn check_exists(p: &Path) -> bool {
        p.exists()
    }

    pub fn use_open_file(f: &File) -> std::io::Result<u64> {
        let mut opts = OpenOptions::new();
        opts.read(true);
        let meta = f.metadata()?;
        let _ = f.sync_all();
        Ok(meta.len())
    }

    pub fn read_two() -> std::io::Result<(Vec<u8>, Vec<u8>)> {
        Ok((std::fs::read("a")?, std::fs::read("b")?))
    }
}
"#,
    )
    .unwrap();

    let target_dir = dir.join("target-v2");
    let facts_dir = target_dir.join("facts");
    let ratchet_path = dir.join("tauten-startup-ratchet.toml");

    // 1. Extract and write initial baseline ratchet (file does not exist yet -> allowed).
    let init_r = Command::new(tauten_v2)
        .args(["startup", "--write-ratchet", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn initial startup --write-ratchet");
    assert!(
        init_r.status.success(),
        "initial baseline write failed:\n{}",
        String::from_utf8_lossy(&init_r.stderr)
    );
    let baseline_txt = fs::read_to_string(&ratchet_path).expect("read baseline");
    assert!(
        baseline_txt.contains("hardening_app::io_mod::check_exists"),
        "Path::exists must be recorded as ambient (#249):\n{baseline_txt}"
    );
    assert!(
        !baseline_txt.contains("use_open_file"),
        "open-handle &File/Metadata/OpenOptions builder must NOT be ambient (#251):\n{baseline_txt}"
    );

    // 2. Shrink `read_two` (2 -> 1) while worsening `check_exists` (1 -> 2).
    fs::write(
        dir.join("src/lib.rs"),
        r#"
pub mod io_mod {
    use std::fs::{File, OpenOptions};
    use std::path::Path;

    pub fn check_exists(p: &Path) -> bool {
        p.exists() && p.is_file()
    }

    pub fn use_open_file(f: &File) -> std::io::Result<u64> {
        let mut opts = OpenOptions::new();
        opts.read(true);
        let meta = f.metadata()?;
        let _ = f.sync_all();
        Ok(meta.len())
    }

    pub fn read_two() -> std::io::Result<Vec<u8>> {
        std::fs::read("a")
    }
}
"#,
    )
    .unwrap();

    // 3. Re-running `--write-ratchet` WITHOUT `--allow-increase` MUST fail and leave file untouched (#252).
    let refuse = Command::new(tauten_v2)
        .args(["startup", "--write-ratchet", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn refusing startup --write-ratchet");
    assert!(
        !refuse.status.success(),
        "expected --write-ratchet to refuse growth without --allow-increase"
    );
    let refuse_err = String::from_utf8_lossy(&refuse.stderr);
    assert!(
        refuse_err.contains("check_exists") && refuse_err.contains("1 to 2"),
        "stderr should name worsened entry:\n{refuse_err}"
    );
    let after_refuse = fs::read_to_string(&ratchet_path).expect("read unchanged baseline");
    assert_eq!(
        baseline_txt, after_refuse,
        "ratchet file must remain untouched on refusal"
    );

    // 4. Re-running WITH `--allow-increase` succeeds and updates the file (#252).
    let allow = Command::new(tauten_v2)
        .args([
            "startup",
            "--no-extract",
            "--write-ratchet",
            "--allow-increase",
            "--manifest-path",
        ])
        .arg(dir.join("Cargo.toml"))
        .arg("--facts-dir")
        .arg(&facts_dir)
        .output()
        .expect("spawn --write-ratchet --allow-increase");
    assert!(
        allow.status.success(),
        "--allow-increase failed:\n{}",
        String::from_utf8_lossy(&allow.stderr)
    );
    let updated_txt = fs::read_to_string(&ratchet_path).expect("read updated baseline");
    assert!(
        updated_txt.contains("\"hardening_app::io_mod::check_exists\" = 2"),
        "expected updated baseline:\n{updated_txt}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn v24_file_ext_and_io_write_caught_in_pure_while_metadata_ext_stays_pure() {
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");

    let dir = scratch_dir("v24_effects");
    fs::write(
        dir.join("Cargo.toml"),
        r#"[package]
name = "v24_effects_app"
version = "0.1.0"
edition = "2024"
"#,
    )
    .unwrap();
    fs::write(
        dir.join("tauten.v2.toml"),
        r#"
[components.pure_comp]
match = ["v24_effects_app::pure_comp"]
effects = []
strict_ambient = true

[components.io_comp]
match = ["v24_effects_app::io_comp"]
effects = ["fs.read", "fs.write"]
strict_ambient = true

[startup]
enabled = true
"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/lib.rs"),
        r#"
pub mod pure_comp {
    use std::fs::{File, Metadata};
    use std::io::Write;
    use std::os::unix::fs::{FileExt, MetadataExt};

    pub fn peek_at(f: &File, buf: &mut [u8]) -> std::io::Result<usize> {
        f.read_at(buf, 0)
    }

    pub fn write_via_trait(mut f: &File) -> std::io::Result<()> {
        f.write_all(b"hi")
    }

    pub fn inode_pure(m: &Metadata) -> u64 {
        m.ino()
    }
}

pub mod io_comp {
    use std::fs::File;
    use std::os::unix::fs::FileExt;

    // Open-handle FileExt::read_at inside an `fs.read` + `strict_ambient` component must pass!
    pub fn allowed_read_at(f: &File, buf: &mut [u8]) -> std::io::Result<usize> {
        f.read_at(buf, 0)
    }
}
"#,
    )
    .unwrap();

    let target_dir = dir.join("target-v2");
    let check = Command::new(tauten_v2)
        .args(["check", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn v24 check");
    assert!(!check.status.success(), "expected TAU-E001 on pure_comp");
    let out = String::from_utf8_lossy(&check.stdout);
    assert!(
        out.contains("TAU-E001") && out.contains("peek_at"),
        "FileExt::read_at must trigger TAU-E001 in pure_comp:\n{out}"
    );
    assert!(
        out.contains("TAU-E001") && out.contains("write_via_trait"),
        "<&File as io::Write>::write_all must trigger TAU-E001 in pure_comp:\n{out}"
    );
    assert!(
        !out.contains("inode_pure"),
        "MetadataExt::ino must remain pure:\n{out}"
    );
    assert!(
        !out.contains("allowed_read_at"),
        "FileExt::read_at on open &File must not trigger TAU-S050 in io_comp:\n{out}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn v25_cwd_const_borrowed_fd_caught_by_strict_ambient_while_held_fd_passes() {
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");

    let dir = scratch_dir("v25_cwd_const");
    fs::write(
        dir.join("Cargo.toml"),
        r#"[package]
name = "v25_cwd_app"
version = "0.1.0"
edition = "2024"
"#,
    )
    .unwrap();
    fs::write(
        dir.join("tauten.v2.toml"),
        r#"
[components.worker]
match = ["v25_cwd_app::worker"]
effects = ["fs.read", "env"]
strict_ambient = true

[startup]
enabled = true
"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/lib.rs"),
        r#"
pub mod fake_rustix {
    use std::os::fd::BorrowedFd;
    pub const FAKE_CWD: BorrowedFd<'static> = unsafe { BorrowedFd::borrow_raw(-100) };
}

pub mod worker {
    use std::os::fd::BorrowedFd;

    pub fn uses_cwd() -> BorrowedFd<'static> {
        crate::fake_rustix::FAKE_CWD
    }

    pub fn uses_held(fd: BorrowedFd<'_>) -> BorrowedFd<'_> {
        fd
    }

    pub fn reads_pid() -> u32 {
        std::process::id()
    }
}
"#,
    )
    .unwrap();

    let target_dir = dir.join("target-v2");
    let check = Command::new(tauten_v2)
        .args(["check", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn v25 check");
    assert!(!check.status.success(), "expected TAU-S050 on uses_cwd");
    let out = String::from_utf8_lossy(&check.stdout);
    assert!(
        out.contains("TAU-S050") && out.contains("rustix::fs::CWD") && out.contains("1 error(s)"),
        "AT_FDCWD (-100) BorrowedFd constant must trigger exactly 1 TAU-S050:\n{out}"
    );
    assert!(
        !out.contains("uses_held"),
        "held BorrowedFd parameter must not trigger TAU-S050:\n{out}"
    );
    assert!(
        !out.contains("TAU-E001"),
        "std::process::id() must fit inside `env` budget (no process effect required):\n{out}"
    );

    let _ = fs::remove_dir_all(&dir);
}
