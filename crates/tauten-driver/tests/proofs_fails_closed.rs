//! `cargo tauten proofs` passes only if a calibration with claims ran (`#334`), end to end.
//! The judgement itself has its tests in `src/calibration.rs`, and what Lean refuses in
//! `proofs/AuditTest.lean`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

const GOOD: &str = "CALIBRATE_SUMMARY claims=2 perturbations=2 failures=0";

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn scratch(name: &str) -> Scratch {
    let dir = std::env::temp_dir().join(format!("tauten-proofs-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    Scratch(dir)
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// Run `cargo tauten proofs` on a project whose gate is `script`.
fn proofs(name: &str, script: &str, args: &[&str]) -> Output {
    let dir = scratch(name);
    for (file, content) in [
        (
            "Cargo.toml",
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        ),
        ("src/lib.rs", ""),
        ("proofs/gate.sh", script),
    ] {
        let path = dir.0.join(file);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, content).expect("write");
    }
    Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
        .args(["tauten", "proofs", "--manifest-path"])
        .arg(dir.0.join("Cargo.toml"))
        .args(args)
        .output()
        .expect("spawn cargo-tauten")
}

#[test]
fn a_gate_that_does_not_show_a_calibration_is_refused() {
    let good = format!("echo '{GOOD}'");
    for (name, script, reason) in [
        ("empty", "", "no calibration"),
        (
            "says-passed",
            "echo 'proofs/gate.sh: PASSED'",
            "no calibration",
        ),
        // The build failed, and the script went on.
        (
            "no-build",
            "lake-is-not-installed || true",
            "no calibration",
        ),
        (
            "zero",
            "echo 'info: Audit.lean:9:0: CALIBRATE_SUMMARY claims=0 perturbations=0 failures=0'",
            "zero claims",
        ),
        (
            "garbled",
            "echo 'CALIBRATE_SUMMARY claims=? failures=0'",
            "does not understand",
        ),
        (
            "failures",
            "echo 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1'",
            "1 calibration failure(s)",
        ),
        (
            "failure-then-good",
            &format!("echo 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1'; {good}"),
            "1 calibration failure(s)",
        ),
        (
            "failure-on-stderr",
            &format!("echo 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1' >&2; {good}"),
            "1 calibration failure(s)",
        ),
        (
            "failure-after-bad-utf8",
            &format!(
                "{good}; printf '\\377\\n'; echo 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1'"
            ),
            "1 calibration failure(s)",
        ),
        (
            "one-shard",
            &format!("echo 'CALIBRATE_SHARD 0/4 total=8 selected=2'; {good}"),
            "1 of 4 shards ran",
        ),
        ("script-fails", &format!("{good}; exit 3"), "exit status: 3"),
    ] {
        let out = proofs(name, script, &[]);
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        let context = format!("{name}\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert_eq!(out.status.code(), Some(1), "{context}");
        assert!(
            stderr.contains("error: the proof gate does not show"),
            "{context}"
        );
        assert!(stderr.contains(reason), "no `{reason}` in {context}");
        assert!(stdout.contains("tauten proofs: FAILED"), "{context}");
        assert!(!stdout.contains("tauten proofs: PASSED"), "{context}");
    }
}

#[test]
fn a_calibration_with_claims_passes() {
    let shards = "for k in 0 1; do echo \"CALIBRATE_SHARD $k/2 total=4 selected=2\"; \
                  echo 'CALIBRATE_SUMMARY claims=2 perturbations=3 failures=0'; done";
    for (name, script) in [
        ("good", format!("echo '{GOOD}'")),
        ("good-on-stderr", format!("echo '{GOOD}' >&2")),
        (
            "good-with-position",
            format!("echo 'info: Audit.lean:9:0: {GOOD}'"),
        ),
        ("good-twice", format!("echo '{GOOD}'; echo '{GOOD}'")),
        ("good-shards", shards.to_owned()),
        (
            "good-after-bad-utf8",
            format!("printf '\\377\\n'; echo '{GOOD}'"),
        ),
    ] {
        let out = proofs(name, &script, &[]);
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert_eq!(out.status.code(), Some(0), "{name}\n{stdout}\n{stderr}");
        assert!(stdout.contains("tauten proofs: PASSED"), "{name}\n{stdout}");
    }
}

#[test]
fn the_report_gives_the_reasons() {
    let report = |name: &str, script: &str| -> (Option<i32>, Value) {
        let out = proofs(name, script, &["--json"]);
        let json = serde_json::from_slice(&out.stdout).expect("JSON on stdout");
        (out.status.code(), json)
    };
    let (code, json) = report("json-none", "echo done");
    assert_eq!((code, &json["ok"]), (Some(1), &Value::Bool(false)));
    assert_eq!(json["calibrate_summary"], Value::Null);
    let problem = json["problems"][0].as_str().expect("a problem");
    assert!(problem.contains("no calibration"), "{problem}");

    let (code, json) = report("json-good", &format!("echo '{GOOD}'"));
    assert_eq!((code, &json["ok"]), (Some(0), &Value::Bool(true)));
    assert_eq!(json["calibrate_summary"], GOOD);
    assert_eq!(json["problems"], serde_json::json!([]));
}

/// tauten's own `proofs/gate.sh`, which CI runs without `cargo tauten proofs`, with stand-ins
/// for the proof tools: `lake` prints `lake_says` and succeeds.
fn own_gate(name: &str, lake_says: &str) -> Output {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let bin = scratch(name);
    let extracted = repo.join("proofs/Extracted");
    for (tool, script) in [
        ("charon", "exit 0".to_owned()),
        // aeneas … -dest DIR FILE.llbc: what is committed, so there is no drift.
        (
            "aeneas",
            format!("while [ \"$1\" != -dest ]; do shift; done; cp {extracted:?}/*.lean \"$2\""),
        ),
        ("lake", format!("cat <<'EOF'\n{lake_says}\nEOF")),
    ] {
        let path = bin.0.join(tool);
        fs::write(&path, format!("#!/bin/sh\n{script}\n")).expect("write");
        let chmod = Command::new("chmod").arg("+x").arg(&path).status();
        assert!(chmod.expect("chmod").success());
    }
    let path = format!(
        "{}:{}",
        bin.0.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    Command::new("bash")
        .arg(repo.join("proofs/gate.sh"))
        .env("PATH", path)
        .env_remove("TAUTEN_LAKE_CACHE")
        .output()
        .expect("spawn proofs/gate.sh")
}

#[test]
fn the_gate_of_tauten_itself_needs_a_calibration() {
    for (name, lake_says) in [
        ("own-silent", "Build completed successfully (0 jobs)."),
        (
            "own-zero",
            "CALIBRATE_SUMMARY claims=0 perturbations=0 failures=0",
        ),
        (
            "own-failed",
            "CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1",
        ),
        (
            "own-zero-claims-only",
            "CALIBRATE_SUMMARY claims=0 perturbations=1 failures=0",
        ),
        (
            "own-failed-and-good",
            &format!("CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1\n{GOOD}"),
        ),
        (
            "own-garbled",
            "CALIBRATE_SUMMARY claims=2 perturbations=2 failures=0x",
        ),
        (
            "own-shard",
            &format!("CALIBRATE_SHARD 0/4 total=8 selected=2\n{GOOD}"),
        ),
    ] {
        let out = own_gate(name, lake_says);
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert_eq!(out.status.code(), Some(1), "{name}\n{stdout}\n{stderr}");
        assert!(
            stderr.contains("did not calibrate every claim"),
            "{name}\n{stderr}"
        );
        assert!(!stdout.contains("PASSED"), "{name}\n{stdout}");
    }
    let out = own_gate("own-good", &format!("info: Audit.lean:9:0: {GOOD}"));
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert_eq!(out.status.code(), Some(0), "{stdout}\n{stderr}");
    assert!(stdout.contains("proofs/gate.sh: PASSED"), "{stdout}");
}

/// Charon extracts only the functions in `start_from` of a kernel's `Cargo.toml`. One that is
/// missing there has no proof, and nothing else in the gate notices.
#[test]
fn every_kernel_function_is_extracted() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let read = |file: &str| fs::read_to_string(repo.join(file)).expect(file);
    for (source, extracted) in [
        (
            "crates/tauten-analyzer-kernel/src/lib.rs",
            "proofs/Extracted/TautenAnalyzerKernel.lean",
        ),
        (
            "crates/tauten-pool-kernel/src/lib.rs",
            "proofs/Extracted/TautenPoolKernel.lean",
        ),
    ] {
        let (source, extracted) = (read(source), read(extracted));
        let defs: Vec<&str> = extracted
            .lines()
            .filter_map(|line| line.strip_prefix("def ")?.split_whitespace().next())
            .collect();
        // Functions at the top level start in the first column; the tests do not.
        let functions: Vec<&str> = source
            .lines()
            .filter(|line| !line.starts_with([' ', '/']))
            .filter_map(|line| line.split_once("fn ")?.1.split(['(', '<']).next())
            .collect();
        assert!(functions.len() > 5, "{functions:?}");
        for function in functions {
            assert!(defs.contains(&function), "{function} is not extracted");
        }
    }
}
