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
        (
            "dead-shard-and-another-audit",
            &format!(
                "echo 'CALIBRATE_SHARD 0/2 total=4 selected=2'; echo '{GOOD} shard=0/2'; \
                 echo 'CALIBRATE_SHARD 1/2 total=4 selected=2'; {good}"
            ),
            "shard 1/2 started, and no summary",
        ),
        (
            "traced",
            "set -x; grep CALIBRATE_SUMMARY proofs.log || true",
            "no calibration",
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
            "good-shards-with-names",
            shards.replace("failures=0'; done", "failures=0 shard='$k/2; done"),
        ),
        (
            "good-traced",
            format!("set -x; echo '{GOOD}' | grep CALIBRATE_SUMMARY"),
        ),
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
/// for the proof tools. `lake` is this shell script.
fn own_gate(name: &str, lake: &str) -> Output {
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
        ("lake", lake.to_owned()),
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
        .env("TAUTEN_CALIBRATE_SHARD", "0/4")
        .output()
        .expect("spawn proofs/gate.sh")
}

const INVENTORY: &str = "INVENTORY_OK theorems=2 claims=2 functions=3 unclaimed=1";

#[test]
fn the_gate_of_tauten_itself_needs_every_result() {
    let calibration = "did not calibrate every claim";
    let lists = "did not compare the lists";
    let with = |line: &str| format!("{line}\n{INVENTORY}\nAUDIT_TEST_OK");
    let bad = |claims, perturbations, failures: &str| {
        with(&format!(
            "CALIBRATE_SUMMARY claims={claims} perturbations={perturbations} failures={failures}"
        ))
    };
    for (name, lake_says, reason) in [
        ("own-silent", "Build completed.".to_owned(), calibration),
        ("own-zero", bad(0, 0, "0"), calibration),
        ("own-zero-claims", bad(0, 1, "0"), calibration),
        ("own-zero-perturbations", bad(1, 0, "0"), calibration),
        ("own-failed", bad(2, 2, "1"), calibration),
        (
            "own-failed-and-good",
            bad(2, 2, "1") + "\n" + GOOD,
            calibration,
        ),
        ("own-garbled", bad(2, 2, "0x"), calibration),
        (
            "own-shard",
            with(&format!("CALIBRATE_SHARD 0/4 total=8 selected=2\n{GOOD}")),
            calibration,
        ),
        ("own-quoted", with(&format!("+ echo {GOOD}")), calibration),
        ("own-no-lists", format!("{GOOD}\nAUDIT_TEST_OK"), lists),
        (
            "own-no-theorems",
            with(GOOD).replace("theorems=2", "theorems=0"),
            lists,
        ),
        (
            "own-no-functions",
            with(GOOD).replace("functions=3", "functions=0"),
            lists,
        ),
        (
            "own-no-audit-test",
            format!("{GOOD}\n{INVENTORY}"),
            "did not run proofs/AuditTest.lean",
        ),
    ] {
        let out = own_gate(name, &format!("cat <<'EOF'\n{lake_says}\nEOF"));
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert_eq!(out.status.code(), Some(1), "{name}\n{stdout}\n{stderr}");
        assert!(stderr.contains(reason), "{name}\n{stderr}");
        assert!(!stdout.contains("PASSED"), "{name}\n{stdout}");
    }

    let good = format!(
        "cat <<'EOF'\ninfo: Audit.lean:9:0: {INVENTORY}\n{GOOD}\n\
         info: AuditTest.lean:9:0: AUDIT_TEST_OK\nEOF\n"
    );
    let out = own_gate("own-good", &good);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert_eq!(out.status.code(), Some(0), "{stdout}\n{stderr}");
    assert!(stdout.contains("proofs/gate.sh: PASSED"), "{stdout}");

    // A build that fails at the end.
    let out = own_gate("own-build-fails", &format!("{good}exit 3"));
    assert_eq!(out.status.code(), Some(3), "{}", text(&out.stdout));
    // `own_gate` sets a shard, and the build must not see it.
    let out = own_gate(
        "own-shard-in-environment",
        &format!("{good}[ -z \"$TAUTEN_CALIBRATE_SHARD\" ] || exit 4"),
    );
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stdout));
}

/// The names of the functions and methods in Rust source, before its `#[cfg(test)]`.
fn functions_in(source: &str) -> Vec<&str> {
    let code = source.split("#[cfg(test)]").next().unwrap_or(source);
    code.lines()
        .filter(|line| !line.trim_start().starts_with("//"))
        .filter_map(|line| {
            let (before, after) = line.split_once("fn ")?;
            let is_word = before.is_empty() || before.ends_with([' ', '(']);
            is_word.then(|| after.split(['(', '<']).next()).flatten()
        })
        .collect()
}

/// Every Rust file below `dir`.
fn sources(dir: &Path) -> String {
    let mut all = String::new();
    for entry in fs::read_dir(dir).expect("source directory") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            all += &sources(&path);
        } else {
            let code = fs::read_to_string(&path).expect("source");
            all += code.split("#[cfg(test)]").next().unwrap_or_default();
        }
    }
    all
}

/// Charon extracts only the functions in `start_from` of a kernel's `Cargo.toml`, if it has
/// that list. One that is missing there has no proof, and nothing else in the gate notices.
/// Aeneas names the Rust item at the start of each definition: `[krate::module::f]:`, or
/// `[krate::{krate::Type}::f]:` for a method.
#[test]
fn every_kernel_function_is_extracted() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (kernel, extracted) in [
        ("tauten-analyzer-kernel", "TautenAnalyzerKernel"),
        ("tauten-pool-kernel", "TautenPoolKernel"),
    ] {
        let source = sources(&repo.join("crates").join(kernel).join("src"));
        let extracted = repo.join(format!("proofs/Extracted/{extracted}.lean"));
        let extracted = fs::read_to_string(extracted).expect("extraction");
        let functions = functions_in(&source);
        assert!(functions.len() > 5, "{functions:?}");
        for name in &functions {
            // Two functions can have one name, such as a method and a function.
            let in_rust = functions.iter().filter(|f| f == &name).count();
            let in_lean = extracted.matches(&format!("::{name}]:\n")).count();
            assert!(in_lean >= in_rust, "{name} of {kernel} is not extracted");
        }
    }
}

#[test]
fn methods_and_functions_of_modules_are_found_in_the_source() {
    let source = "//! fn no()\npub fn a(x: u8) {}\nconst fn b<T>() {}\nimpl T {\n    /// fn no()\n    \
                  pub const fn c(self) {}\n}\nmod m {\n    pub(crate) fn d() {}\n}\n\
                  #[cfg(test)]\nmod tests {\n    fn no() {}\n}\n";
    assert_eq!(functions_in(source), ["a", "b", "c", "d"]);
}
