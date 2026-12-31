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
    assert!(guide_txt.contains("Tauten 2.11 Agent Trigger Table"));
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

#[test]
fn v27_external_deps_and_deny_policy_end_to_end_via_cargo_metadata() {
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");

    let dir = scratch_dir("v27_ext_deps");
    // Place external crates outside `[workspace].members` so `cargo metadata` resolves
    // them as real third-party packages completely offline.
    for (name, extra_dep) in [
        ("ext-a", ""),
        ("ext-build", ""),
        ("ext-dev", ""),
        ("ext-renamed", ""),
        ("ext-banned", ""),
        ("ext-b", "ext-banned = { path = \"../ext-banned\" }\n"),
    ] {
        let p = dir.join("vendor").join(name);
        fs::create_dir_all(p.join("src")).unwrap();
        fs::write(
            p.join("Cargo.toml"),
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n{extra_dep}"
            ),
        )
        .unwrap();
        fs::write(p.join("src/lib.rs"), "pub fn ping() -> u32 { 1 }\n").unwrap();
    }

    let ws = dir.join("ws");
    fs::create_dir_all(ws.join("crates/kernel/src")).unwrap();
    fs::create_dir_all(ws.join("crates/app/src")).unwrap();
    fs::write(
        ws.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/kernel\", \"crates/app\"]\nresolver = \"2\"\n",
    )
    .unwrap();
    fs::write(
        ws.join("crates/kernel/Cargo.toml"),
        r#"[package]
name = "ws-kernel"
version = "0.1.0"
edition = "2024"

[dependencies]
ext-a = { path = "../../../vendor/ext-a" }

[build-dependencies]
ext-build = { path = "../../../vendor/ext-build" }

[dev-dependencies]
ext-dev = { path = "../../../vendor/ext-dev" }
"#,
    )
    .unwrap();
    fs::write(
        ws.join("crates/kernel/src/lib.rs"),
        "pub fn run() -> u32 { ext_a::ping() }\n",
    )
    .unwrap();
    fs::write(ws.join("crates/kernel/build.rs"), "fn main() {}\n").unwrap();

    fs::write(
        ws.join("crates/app/Cargo.toml"),
        r#"[package]
name = "ws-app"
version = "0.1.0"
edition = "2024"

[dependencies]
ws-kernel = { path = "../kernel" }
ext-b = { path = "../../../vendor/ext-b" }
my_alias = { package = "ext-renamed", path = "../../../vendor/ext-renamed" }
"#,
    )
    .unwrap();
    fs::write(
        ws.join("crates/app/src/lib.rs"),
        "pub fn main_fn() -> u32 { ws_kernel::run() + ext_b::ping() + my_alias::ping() }\n",
    )
    .unwrap();

    fs::write(
        ws.join("tauten.v2.toml"),
        r#"
[dependencies_policy]
deny = ["ext-banned"]

[components.kernel]
match = ["ws_kernel"]
effects = []
external_deps = []

[components.app]
match = ["ws_app"]
effects = []
external_deps = ["ext-b"]
"#,
    )
    .unwrap();

    let target_dir = dir.join("target-v2");
    let check = Command::new(tauten_v2)
        .args(["check", "--manifest-path"])
        .arg(ws.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn v27 ext_deps check");
    assert!(
        !check.status.success(),
        "expected TAU-M004/TAU-M005 failures"
    );
    let out = String::from_utf8_lossy(&check.stdout);
    let err = String::from_utf8_lossy(&check.stderr);
    assert!(
        out.contains("TAU-M004") && out.contains("`ext-a`"),
        "expected TAU-M004 for ext-a:\nstdout:\n{out}\nstderr:\n{err}"
    );
    assert!(
        out.contains("TAU-M004") && out.contains("`ext-build`"),
        "expected TAU-M004 for build-dep ext-build:\n{out}"
    );
    assert!(
        !out.contains("ext-dev"),
        "dev-dependency ext-dev must not be flagged:\n{out}"
    );
    assert!(
        out.contains("TAU-M004") && out.contains("`ext-renamed`") && out.contains("my_alias"),
        "renamed dependency must be caught under its real package name ext-renamed:\n{out}"
    );
    assert!(
        out.contains("TAU-M005")
            && out.contains("`ext-banned`")
            && out.contains("ws-app -> ext-b -> ext-banned"),
        "transitive denied package ext-banned must trigger TAU-M005 with chain:\n{out}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn v27_split_lean_cli_split_check_and_narrow_imports() {
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let dir = scratch_dir("v27_split_lean");
    let extracted = dir.join("Extracted");
    fs::create_dir_all(&extracted).unwrap();

    let single = "\
-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS
module
public import Aeneas
@[expose] public section
namespace demo_kernel

/-- [demo_kernel::alpha::Kind]
    Source: 'crates/demo-kernel/src/alpha.rs', lines 1:0-3:1
    Visibility: public -/
@[discriminant isize]
inductive alpha.Kind where
| One : alpha.Kind

/-- [demo_kernel::alpha::run]
    Source: 'crates/demo-kernel/src/alpha.rs', lines 5:0-7:1
    Visibility: public -/
def alpha.run (k : alpha.Kind) : Result Bool := ok true

/-- [demo_kernel::beta::call]
    Source: 'crates/demo-kernel/src/beta.rs', lines 1:0-3:1
    Visibility: public -/
def beta.call (k : alpha.Kind) : Result Bool := alpha.run k

end demo_kernel
";
    fs::write(extracted.join("DemoKernel.lean"), single).unwrap();

    // 1. `--check` on single file succeeds without modifying the directory.
    let dry = Command::new(tauten_v2)
        .args(["split-lean"])
        .arg(&extracted)
        .arg("--check")
        .output()
        .expect("split-lean --check");
    assert!(
        dry.status.success(),
        "split-lean --check failed: {}",
        String::from_utf8_lossy(&dry.stderr)
    );
    assert!(
        !extracted.join("DemoKernel").exists(),
        "--check must not write split files"
    );

    // 2. Real split replaces single file with umbrella + module files.
    let run = Command::new(tauten_v2)
        .args(["split-lean"])
        .arg(&extracted)
        .output()
        .expect("split-lean");
    assert!(
        run.status.success(),
        "split-lean failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(extracted.join("DemoKernel/Alpha/Types.lean").is_file());
    assert!(extracted.join("DemoKernel/Alpha.lean").is_file());
    assert!(extracted.join("DemoKernel/Beta.lean").is_file());
    let umbrella = fs::read_to_string(extracted.join("DemoKernel.lean")).unwrap();
    assert!(umbrella.contains("public import Extracted.DemoKernel.Alpha"));
    assert!(umbrella.contains("public import Extracted.DemoKernel.Beta"));

    // 3. `--narrow-imports` narrows umbrella import to only the referenced module.
    let thm = dir.join("Theorem.lean");
    fs::write(
        &thm,
        "import Extracted.DemoKernel\ntheorem ok_beta : demo_kernel.beta.call .One = ok true := by rfl\n",
    )
    .unwrap();
    let narrow = Command::new(tauten_v2)
        .args(["split-lean"])
        .arg(&extracted)
        .arg("--narrow-imports")
        .arg(&thm)
        .output()
        .expect("split-lean --narrow-imports");
    assert!(
        narrow.status.success(),
        "narrow-imports failed: {}",
        String::from_utf8_lossy(&narrow.stderr)
    );
    let updated = fs::read_to_string(&thm).unwrap();
    assert!(
        updated.contains("import Extracted.DemoKernel.Beta\n")
            && !updated.contains("import Extracted.DemoKernel\n"),
        "expected narrowed Beta import, got:\n{updated}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn v29_indirect_fn_pointer_ignored_by_external_deps_and_unused_workspace_dep_caught_by_allowed_deps()
 {
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");

    let dir = scratch_dir("v29_indirect_and_star");
    let ws = dir.join("ws");
    fs::create_dir_all(ws.join("crates/model/src")).unwrap();
    fs::create_dir_all(ws.join("crates/stage-a/src")).unwrap();
    fs::create_dir_all(ws.join("crates/stage-b/src")).unwrap();
    fs::write(
        ws.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/model\", \"crates/stage-a\", \"crates/stage-b\"]\nresolver = \"2\"\n",
    )
    .unwrap();

    fs::write(
        ws.join("crates/model/Cargo.toml"),
        "[package]\nname = \"star-model\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(
        ws.join("crates/model/src/lib.rs"),
        "pub fn unit() -> u32 { 1 }\n",
    )
    .unwrap();

    // `stage-a` is split into two intra-crate components so MIR external_deps runs,
    // calls through BOTH a function pointer AND a closure (`<indirect>` sentinel, #266),
    // and declares an UNUSED workspace dependency on sibling `star-stage-b` in Cargo.toml!
    fs::write(
        ws.join("crates/stage-a/Cargo.toml"),
        r#"[package]
name = "star-stage-a"
version = "0.1.0"
edition = "2024"

[dependencies]
star-model = { path = "../model" }
star-stage-b = { path = "../stage-b" }
"#,
    )
    .unwrap();
    fs::write(
        ws.join("crates/stage-a/src/lib.rs"),
        r#"
pub mod core_part {
    fn a(x: u32) -> u32 { x + 1 }
    fn b(x: u32) -> u32 { x + 2 }

    pub fn call_indirect(flag: bool, x: u32) -> u32 {
        let f: fn(u32) -> u32 = if flag { a } else { b };
        let g = |v: u32| v * 2;
        g(f(x)) + star_model::unit()
    }
}

pub mod extra_part {
    pub fn helper() -> u32 { 7 }
}
"#,
    )
    .unwrap();

    fs::write(
        ws.join("crates/stage-b/Cargo.toml"),
        "[package]\nname = \"star-stage-b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(
        ws.join("crates/stage-b/src/lib.rs"),
        "pub fn sibling() -> u32 { 99 }\n",
    )
    .unwrap();

    fs::write(
        ws.join("tauten.v2.toml"),
        r#"
[components.model]
match = ["star_model"]
effects = []
allowed_deps = []
external_deps = []

[components.stage_a_core]
match = ["star_stage_a::core_part"]
effects = []
allowed_deps = ["model"]
external_deps = []

[components.stage_a_extra]
match = ["star_stage_a::extra_part"]
effects = []
allowed_deps = ["model"]
external_deps = []

[components.stage_b]
match = ["star_stage_b"]
effects = []
allowed_deps = ["model"]
external_deps = []
"#,
    )
    .unwrap();

    let target_dir = dir.join("target-v2");
    let check = Command::new(tauten_v2)
        .args(["check", "--manifest-path"])
        .arg(ws.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn v29 check");
    assert!(
        !check.status.success(),
        "expected TAU-M002 for unused Cargo.toml workspace dep star-stage-b"
    );
    let out = String::from_utf8_lossy(&check.stdout);
    assert!(
        !out.contains("<indirect>"),
        "function-pointer/closure `<indirect>` sentinel must never trigger TAU-M004:\n{out}"
    );
    assert!(
        !out.contains("TAU-M004"),
        "clean external_deps = [] with indirect calls must not trigger TAU-M004:\n{out}"
    );
    assert!(
        out.contains("TAU-M002") && out.contains("star-stage-a") && out.contains("star-stage-b"),
        "unused disallowed workspace dep in Cargo.toml must trigger TAU-M002:\n{out}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn v210_external_deps_reexports_local_alias_bin_only_unmatched_and_stale() {
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");

    let dir = scratch_dir("v210_ext_deps_267");
    let inner = dir.join("vendor/ext-inner");
    fs::create_dir_all(inner.join("src")).unwrap();
    fs::write(
        inner.join("Cargo.toml"),
        "[package]\nname = \"ext-inner\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(
        inner.join("src/lib.rs"),
        "pub struct InnerVal(pub u32);\npub fn inner_fn() -> InnerVal { InnerVal(42) }\n",
    )
    .unwrap();

    let outer = dir.join("vendor/ext-outer");
    fs::create_dir_all(outer.join("src")).unwrap();
    fs::write(
        outer.join("Cargo.toml"),
        "[package]\nname = \"ext-outer\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\next-inner = { path = \"../ext-inner\" }\n",
    )
    .unwrap();
    fs::write(
        outer.join("src/lib.rs"),
        "pub use ext_inner::{InnerVal, inner_fn};\n",
    )
    .unwrap();

    let unlisted = dir.join("vendor/ext-unlisted");
    fs::create_dir_all(unlisted.join("src")).unwrap();
    fs::write(
        unlisted.join("Cargo.toml"),
        "[package]\nname = \"ext-unlisted\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(unlisted.join("src/lib.rs"), "pub fn sneak() -> u32 { 7 }\n").unwrap();

    let ws = dir.join("ws");
    fs::create_dir_all(ws.join("crates/engine/src")).unwrap();
    fs::create_dir_all(ws.join("crates/cli-pkg/src")).unwrap();
    fs::write(
        ws.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/engine\", \"crates/cli-pkg\"]\nresolver = \"2\"\n",
    )
    .unwrap();

    fs::write(
        ws.join("crates/engine/Cargo.toml"),
        r#"[package]
name = "demo-engine"
version = "0.1.0"
edition = "2024"

[dependencies]
ext-outer = { path = "../../../vendor/ext-outer" }
"#,
    )
    .unwrap();
    fs::write(
        ws.join("crates/engine/src/lib.rs"),
        r#"
pub mod update {
    const _: () = {
        #[allow(unused_extern_crates)]
        extern crate ext_outer as _outer;
        pub fn _touch() -> _outer::InnerVal { _outer::inner_fn() }
    };
    pub fn ping() -> u32 { 1 }
}

pub mod fetch {
    fn id(v: u32) -> u32 { v }
    pub fn run(flag: bool) -> ext_outer::InnerVal {
        let f: fn(u32) -> u32 = id;
        let _ = f(if flag { 1 } else { 2 });
        ext_outer::inner_fn()
    }
}
"#,
    )
    .unwrap();

    fs::write(
        ws.join("crates/cli-pkg/Cargo.toml"),
        r#"[package]
name = "cli-pkg"
version = "0.1.0"
edition = "2024"

[[bin]]
name = "mybin"
path = "src/main.rs"

[dependencies]
ext-unlisted = { path = "../../../vendor/ext-unlisted" }
"#,
    )
    .unwrap();
    fs::write(
        ws.join("crates/cli-pkg/src/main.rs"),
        "fn main() { let _ = ext_unlisted::sneak(); }\n",
    )
    .unwrap();

    fs::write(
        ws.join("tauten.v2.toml"),
        r#"
[components.engine_update]
match = ["demo_engine::update"]
effects = []
external_deps = ["ext-outer", "stale-pkg"]

[components.engine_fetch]
match = ["demo_engine::fetch"]
effects = []
external_deps = ["ext-outer"]

[components.mybin]
match = ["mybin"]
effects = []
external_deps = []

[components.ghost]
match = ["nonexistent_crate"]
effects = []
external_deps = []
"#,
    )
    .unwrap();

    let target_dir = dir.join("target-v2");
    let check = Command::new(tauten_v2)
        .args(["check", "--manifest-path"])
        .arg(ws.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn v210 check");
    assert!(
        !check.status.success(),
        "expected planted TAU-M004 failures"
    );
    let out = String::from_utf8_lossy(&check.stdout);

    assert!(
        !out.contains("<indirect>"),
        "indirect call must not trigger TAU-M004:\n{out}"
    );
    assert!(
        !out.contains("external package `update`"),
        "local module alias must not be reported as external package:\n{out}"
    );
    assert!(
        !out.contains("ext-inner") && !out.contains("ext_inner"),
        "re-exported subcrate ext-inner through listed ext-outer must not trigger TAU-M004:\n{out}"
    );
    assert!(
        out.contains("TAU-M004") && out.contains("cli-pkg") && out.contains("`ext-unlisted`"),
        "binary-only package matched by [[bin]] name must catch undeclared ext-unlisted:\n{out}"
    );
    assert!(
        out.contains("TAU-M004")
            && out.contains("`ghost`")
            && out.contains("matched no workspace package"),
        "unmatched closed component must fail closed:\n{out}"
    );
    assert!(
        out.contains("TAU-M004") && out.contains("stale") && out.contains("`stale-pkg`"),
        "stale external_deps entry must be reported:\n{out}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn v211_1_workspace_reexported_external_package_allowed_when_workspace_dep_permitted() {
    // #272: `ws-lsp` depends on `ext-async-lsp` -> `ext-lsp-types` and re-exports
    // `ext_lsp_types::CompletionItem`. Partitioned `ws-engine` depends on `ws-lsp`
    // (NOT directly on `ext-lsp-types`):
    // - `engine_editor` (allowed_deps = ["ws_lsp"], external_deps = []) uses
    //   `ws_lsp::CompletionItem` -> MUST PASS with zero TAU-M004 and zero stale errors!
    // - `engine_pure` (allowed_deps = [], external_deps = []) uses a type from
    //   `ws-other` (not in allowed_deps) -> MUST STILL BE REFUSED!
    let tauten_v2 = env!("CARGO_BIN_EXE_tauten-v2");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");

    let dir = scratch_dir("v211_1_ws_reexport_272");
    let lsp_types = dir.join("vendor/ext-lsp-types");
    fs::create_dir_all(lsp_types.join("src")).unwrap();
    fs::write(
        lsp_types.join("Cargo.toml"),
        "[package]\nname = \"ext-lsp-types\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(
        lsp_types.join("src/lib.rs"),
        "pub struct CompletionItem(pub u32);\npub fn make_item() -> CompletionItem { CompletionItem(1) }\n",
    )
    .unwrap();

    let async_lsp = dir.join("vendor/ext-async-lsp");
    fs::create_dir_all(async_lsp.join("src")).unwrap();
    fs::write(
        async_lsp.join("Cargo.toml"),
        "[package]\nname = \"ext-async-lsp\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\next-lsp-types = { path = \"../ext-lsp-types\" }\n",
    )
    .unwrap();
    fs::write(async_lsp.join("src/lib.rs"), "pub use ext_lsp_types;\n").unwrap();

    let ws = dir.join("ws");
    fs::create_dir_all(ws.join("crates/ws-lsp/src")).unwrap();
    fs::create_dir_all(ws.join("crates/ws-engine/src")).unwrap();
    fs::write(
        ws.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/ws-lsp\", \"crates/ws-engine\"]\nresolver = \"2\"\n",
    )
    .unwrap();

    fs::write(
        ws.join("crates/ws-lsp/Cargo.toml"),
        r#"[package]
name = "ws-lsp"
version = "0.1.0"
edition = "2024"

[dependencies]
ext-async-lsp = { path = "../../../vendor/ext-async-lsp" }
"#,
    )
    .unwrap();
    fs::write(
        ws.join("crates/ws-lsp/src/lib.rs"),
        "pub use ext_async_lsp::ext_lsp_types::{CompletionItem, make_item};\n",
    )
    .unwrap();

    fs::write(
        ws.join("crates/ws-engine/Cargo.toml"),
        r#"[package]
name = "ws-engine"
version = "0.1.0"
edition = "2024"

[dependencies]
ws-lsp = { path = "../ws-lsp" }
"#,
    )
    .unwrap();
    fs::write(
        ws.join("crates/ws-engine/src/lib.rs"),
        r#"
pub mod editor {
    pub fn complete() -> ws_lsp::CompletionItem {
        ws_lsp::make_item()
    }
}

pub mod pure_core {
    pub fn tick() -> u32 { 42 }
}
"#,
    )
    .unwrap();

    fs::write(
        ws.join("tauten.v2.toml"),
        r#"
[components.ws_lsp]
match = ["ws_lsp"]
effects = []
allowed_deps = []
external_deps = ["ext-async-lsp"]

[components.engine_editor]
match = ["ws_engine::editor"]
effects = []
allowed_deps = ["ws_lsp"]
external_deps = []

[components.engine_pure]
match = ["ws_engine::pure_core"]
effects = []
allowed_deps = []
external_deps = []
"#,
    )
    .unwrap();

    let target_dir = dir.join("target-v2");
    let check = Command::new(tauten_v2)
        .args(["check", "--manifest-path"])
        .arg(ws.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target_dir)
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn v211.1 check");
    let out = String::from_utf8_lossy(&check.stdout);
    let err = String::from_utf8_lossy(&check.stderr);
    assert!(
        check.status.success(),
        "workspace-reexported ext-lsp-types via allowed ws-lsp must pass cleanly (#272):\nstdout:\n{out}\nstderr:\n{err}"
    );

    let _ = fs::remove_dir_all(&dir);
}
