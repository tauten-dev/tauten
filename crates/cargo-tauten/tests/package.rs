//! `--package`: the findings for the named crates equal the findings for the
//! same crates in a whole-workspace run; what could not run is reported as
//! not run; the baseline is read and written for the named crates only.

#[cfg(test)]
mod package {
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    fn tauten(manifest: &Path, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
            .arg("tauten")
            .args(args)
            .arg("--manifest-path")
            .arg(manifest)
            .output()
            .expect("run cargo-tauten")
    }

    fn fixtures() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/cases/Cargo.toml")
    }

    fn stdout(out: &Output) -> String {
        String::from_utf8_lossy(&out.stdout).into_owned()
    }

    /// The JSON lines of a run: findings, then (under `--package`) the
    /// not-run line.
    fn lines(out: &Output) -> Vec<serde_json::Value> {
        stdout(out)
            .lines()
            .map(|l| serde_json::from_str(l).expect("a JSON line"))
            .collect()
    }

    fn findings_of(lines: &[serde_json::Value], krates: &[&str]) -> Vec<serde_json::Value> {
        lines
            .iter()
            .filter(|l| l.get("id").is_some())
            .filter(|l| krates.iter().any(|k| l["crate"] == *k))
            .cloned()
            .collect()
    }

    #[test]
    fn one_crate_gives_its_whole_workspace_findings() {
        let manifest = fixtures();
        let whole = lines(&tauten(
            &manifest,
            &["check", "--format", "json", "--no-baseline"],
        ));
        for krate in ["rej-unwrap", "rej-crate-wide"] {
            let selected = tauten(
                &manifest,
                &[
                    "check",
                    "--format",
                    "json",
                    "--no-baseline",
                    "--package",
                    krate,
                ],
            );
            assert_eq!(selected.status.code(), Some(1), "{krate}");
            let selected = lines(&selected);
            let expected = findings_of(&whole, &[krate]);
            assert!(!expected.is_empty(), "{krate} has findings");
            assert_eq!(findings_of(&selected, &[krate]), expected, "{krate}");
            // Nothing else was reported: only the named crate and the
            // closing not-run line.
            assert_eq!(selected.len(), expected.len() + 1, "{krate}: {selected:#?}");
        }
        // Two crates, repeated flag.
        let both = lines(&tauten(
            &manifest,
            &[
                "check",
                "--format",
                "json",
                "--no-baseline",
                "--package",
                "rej-unwrap",
                "--package",
                "rej-crate-wide",
            ],
        ));
        assert_eq!(
            findings_of(&both, &["rej-unwrap", "rej-crate-wide"]),
            findings_of(&whole, &["rej-unwrap", "rej-crate-wide"])
        );
    }

    #[test]
    fn what_did_not_run_is_reported_not_run() {
        let manifest = fixtures();
        let human = tauten(
            &manifest,
            &[
                "check",
                "--structure-only",
                "--no-baseline",
                "--package",
                "rej-crate-wide",
            ],
        );
        let text = stdout(&human);
        let last = text.lines().last().expect("a last line");
        assert!(
            last.starts_with(
                "not run (package selection): TAU-H001, TAU-R005, TAU-T001, TAU-T002; "
            ) && last.ends_with(" other crate(s)"),
            "{text}"
        );

        let json = lines(&tauten(
            &manifest,
            &[
                "check",
                "--structure-only",
                "--no-baseline",
                "--format",
                "json",
                "--package",
                "rej-crate-wide",
            ],
        ));
        let last = json.last().expect("a last line");
        assert_eq!(
            last["not_run"],
            serde_json::json!(["TAU-H001", "TAU-R005", "TAU-T001", "TAU-T002"])
        );
        assert_eq!(last["reason"], "package selection");
        assert!(last["crates_not_run"].as_u64().expect("count") > 0);

        // A whole-workspace run has no such line.
        let whole = stdout(&tauten(
            &manifest,
            &["check", "--structure-only", "--no-baseline"],
        ));
        assert!(!whole.contains("not run ("), "{whole}");
    }

    #[test]
    fn a_workspace_rule_does_not_run_for_a_selected_crate() {
        let manifest = fixtures();
        // `rej-no-tier` declares no tier: the whole run reports TAU-T001.
        let whole = stdout(&tauten(
            &manifest,
            &["check", "--structure-only", "--no-baseline"],
        ));
        assert!(whole.contains("error[TAU-T001]"), "{whole}");
        // Selected with an assumed tier, TAU-T001 is not run, not clean.
        let selected = stdout(&tauten(
            &manifest,
            &[
                "check",
                "--structure-only",
                "--no-baseline",
                "--package",
                "rej-no-tier",
                "--assume-tier",
                "rej-no-tier=core",
            ],
        ));
        assert!(!selected.contains("TAU-T001]"), "{selected}");
        assert!(
            selected.contains("not run (package selection): "),
            "{selected}"
        );
    }

    #[test]
    fn a_selection_needs_a_member_with_a_tier() {
        let manifest = fixtures();
        let unknown = tauten(&manifest, &["check", "--package", "no-such-crate"]);
        assert_eq!(unknown.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&unknown.stderr).contains("not a workspace member"));
        let untiered = tauten(&manifest, &["check", "--package", "rej-no-tier"]);
        assert_eq!(untiered.status.code(), Some(2));
        let stderr = String::from_utf8_lossy(&untiered.stderr);
        assert!(stderr.contains("declares no tier"), "{stderr}");
    }

    #[test]
    fn the_baseline_is_read_and_written_for_the_named_crates_only() {
        let manifest = fixtures();
        let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("package-baseline.json");
        let file = file.to_str().expect("utf-8 path");
        let _ = std::fs::remove_file(file);
        let recorded = tauten(&manifest, &["baseline", "--output", file]);
        assert!(recorded.status.success());
        let read = || -> serde_json::Value {
            serde_json::from_str(&std::fs::read_to_string(file).expect("read")).expect("json")
        };
        let whole = read();

        // Matched only for the named crates: the baseline of the whole
        // workspace makes the selection pass, and other crates' entries are
        // not reported stale even though those crates were not scanned.
        let checked = tauten(
            &manifest,
            &["check", "--baseline", file, "--package", "rej-unwrap"],
        );
        assert_eq!(checked.status.code(), Some(0), "{}", stdout(&checked));
        assert!(
            !stdout(&checked).contains("TAU-R001"),
            "{}",
            stdout(&checked)
        );

        // A stale entry of the named crate is reported; one of another crate
        // is not.
        let mut doc = whole.clone();
        for entry in doc["entries"].as_array_mut().expect("entries") {
            if entry["crate"] == "rej-unwrap" || entry["crate"] == "rej-crate-wide" {
                entry["count"] = serde_json::json!(entry["count"].as_u64().expect("count") + 1);
            }
        }
        std::fs::write(file, doc.to_string()).expect("write");
        let stale = tauten(
            &manifest,
            &["check", "--baseline", file, "--package", "rej-unwrap"],
        );
        let text = stdout(&stale);
        assert_eq!(stale.status.code(), Some(1), "{text}");
        assert!(text.contains("crate `rej-unwrap`"), "{text}");
        assert!(!text.contains("rej-crate-wide"), "{text}");

        // `baseline --package` rewrites the named crate's entries and keeps
        // every other entry as it was (here, one more than exists).
        let rewritten = tauten(
            &manifest,
            &["baseline", "--output", file, "--package", "rej-unwrap"],
        );
        assert!(rewritten.status.success());
        let after = read();
        let of = |doc: &serde_json::Value, krate: &str| -> Vec<serde_json::Value> {
            doc["entries"]
                .as_array()
                .expect("entries")
                .iter()
                .filter(|e| e["crate"] == krate)
                .cloned()
                .collect()
        };
        assert_eq!(of(&after, "rej-unwrap"), of(&whole, "rej-unwrap"));
        assert_eq!(of(&after, "rej-crate-wide"), of(&doc, "rej-crate-wide"));
        assert_eq!(
            after["entries"].as_array().expect("entries").len(),
            whole["entries"].as_array().expect("entries").len()
        );

        // A baseline for one crate of a workspace with none writes just that
        // crate's entries.
        let fresh = Path::new(env!("CARGO_TARGET_TMPDIR")).join("package-baseline-fresh.json");
        let fresh = fresh.to_str().expect("utf-8 path");
        let _ = std::fs::remove_file(fresh);
        let one = tauten(
            &manifest,
            &["baseline", "--output", fresh, "--package", "rej-unwrap"],
        );
        assert!(one.status.success());
        let only: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(fresh).expect("read")).expect("json");
        let entries = only["entries"].as_array().expect("entries");
        assert!(!entries.is_empty());
        assert!(entries.iter().all(|e| e["crate"] == "rej-unwrap"));
        assert_eq!(entries.len(), of(&whole, "rej-unwrap").len());
    }

    #[test]
    fn obligations_take_a_selection_too() {
        let manifest = fixtures();
        let out = tauten(&manifest, &["obligations", "--package", "acc-kernel"]);
        assert_eq!(out.status.code(), Some(0));
        assert!(
            stdout(&out).contains("obligation(s) in kernel crates"),
            "{}",
            stdout(&out)
        );
        let unknown = tauten(&manifest, &["obligations", "--package", "no-such-crate"]);
        assert_eq!(unknown.status.code(), Some(2));
    }
}
