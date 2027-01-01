//! `TAU-S051` on the fakes of `tauten::durable`, end to end (#361).
//!
//! `FakeFs` and `SharedManualClock` are public in every build of the library, so the
//! compiler does not keep them out of production code. The rule has to.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// The library under test, without the feature `test-support`.
const MANIFEST: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                        [dependencies]\ntauten = { path = \"TAUTEN\", default-features = false }\n\n\
                        [workspace]\n";

const LIB: &str = r#"
use tauten::cap::WriteDir;
use tauten::durable::{FakeFs, PublishStorage, SharedManualClock, StorageError, publish_atomic};

pub fn publish_to_nothing() -> Result<(), StorageError> {
    publish_atomic(&FakeFs::new(), "state.tmp", "state", b"1")
}

pub fn publish_to_a_default() -> Result<(), StorageError> {
    let storage: FakeFs = Default::default();
    publish_atomic(&storage, "state.tmp", "state", b"1")
}

pub fn stopped_time() -> std::time::SystemTime {
    SharedManualClock::at_secs(0).now()
}

pub fn publish(dir: &WriteDir) -> Result<(), StorageError> {
    publish_atomic(dir, "state.tmp", "state", b"1")
}

pub fn read_both(clock: &SharedManualClock, storage: &FakeFs) -> bool {
    clock.now() > std::time::UNIX_EPOCH && storage.read("state").is_ok()
}

// Not reported: the rule looks at calls, and this one is in the standard library.
pub fn gap_passed_by_name(secs: Option<u64>) -> Option<SharedManualClock> {
    secs.map(SharedManualClock::at_secs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit() {
        SharedManualClock::at_secs(1);
        publish_atomic(&FakeFs::new(), "a.tmp", "a", b"1").unwrap();
    }
}
"#;

const INTEGRATION: &str = r#"
use tauten::durable::{FakeFs, SharedManualClock, publish_atomic};

fn helper() -> FakeFs {
    FakeFs::default()
}

#[test]
fn integration() {
    SharedManualClock::at_secs(1);
    publish_atomic(&helper(), "a.tmp", "a", b"1").unwrap();
    publish_atomic(&FakeFs::new(), "a.tmp", "a", b"1").unwrap();
}
"#;

#[test]
fn a_production_call_that_makes_a_fake_is_reported() {
    let dir = std::env::temp_dir().join(format!("tauten-fakes-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let fx = Fixture(dir);
    let tauten = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tauten");
    for (rel, text) in [
        (
            "Cargo.toml",
            MANIFEST.replace("TAUTEN", &tauten.display().to_string()),
        ),
        ("src/lib.rs", LIB.to_owned()),
        ("tests/integration.rs", INTEGRATION.to_owned()),
    ] {
        let path = fx.0.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, text).expect("write fixture file");
    }

    for targets in [&[][..], &["--all-targets"][..]] {
        let out = Command::new(env!("CARGO_BIN_EXE_tauten-v2"))
            .args(["check", "--no-config", "--json"])
            .args(targets)
            .current_dir(&fx.0)
            .env("TAUTEN_DRIVER_BIN", env!("CARGO_BIN_EXE_tauten-driver"))
            .output()
            .expect("spawn tauten-v2");
        let context = String::from_utf8_lossy(&out.stderr).into_owned();
        let report: Value = serde_json::from_slice(&out.stdout)
            .unwrap_or_else(|e| panic!("check --json: {e}\n{context}"));
        let text = |d: &Value, key: &str| d[key].as_str().unwrap_or_default().to_owned();
        let mut found: Vec<_> = report["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter()
            .map(|d| (text(d, "rule"), text(d, "item"), text(d, "severity")))
            .collect();
        found.sort();
        let expected = ["publish_to_a_default", "publish_to_nothing", "stopped_time"]
            .map(|item| ("TAU-S051".into(), format!("app::{item}"), "error".into()));
        assert_eq!(found, expected, "{targets:?}\n{report:#}\n{context}");
        assert_eq!(out.status.code(), Some(1), "{targets:?}\n{context}");
    }
}
