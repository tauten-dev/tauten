//! The `binary-size` command itself, not only the function behind it.

use std::process::Command;
use std::{env, fs};

#[test]
fn the_command_fails_when_nothing_is_built() {
    let target = env::temp_dir().join(format!("xtask-empty-target-{}", std::process::id()));
    fs::create_dir_all(target.join("release")).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .arg("binary-size")
        .env("CARGO_TARGET_DIR", &target)
        .output()
        .unwrap();
    fs::remove_dir_all(&target).unwrap();
    assert!(!run.status.success());
    assert!(String::from_utf8_lossy(&run.stderr).contains("no release build"));
}
