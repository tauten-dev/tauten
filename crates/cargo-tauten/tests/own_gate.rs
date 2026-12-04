//! A project's own proof gate (#118), end to end on copies of
//! `fixtures/own-gate`: a hand-written `proofs/gate.sh`, not the template's
//! `gate.py`, whose result lines alone make a claim proved, its record
//! pass `--check-record`, and its function's arithmetic and indexing
//! findings subsumed until the source moves.

#[cfg(test)]
mod own_gate {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    fn fixtures() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures")
    }

    fn copy(from: &Path, to: &Path) {
        fs::create_dir_all(to).expect("mkdir");
        for entry in fs::read_dir(from).expect("read dir") {
            let entry = entry.expect("entry");
            let name = entry.file_name();
            if name == "target" {
                continue;
            }
            if entry.file_type().expect("type").is_dir() {
                copy(&entry.path(), &to.join(&name));
            } else {
                fs::copy(entry.path(), to.join(&name)).expect("copy");
            }
        }
    }

    /// A copy of the fixture outside any Git checkout (so the gate runs on
    /// the live tree), beside the repository's toolchain file.
    fn scratch(name: &str) -> PathBuf {
        let base = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("own-gate-{name}"));
        let _ = fs::remove_dir_all(&base);
        copy(&fixtures().join("own-gate"), &base.join("own-gate"));
        fs::copy(
            fixtures().join("../rust-toolchain.toml"),
            base.join("rust-toolchain.toml"),
        )
        .expect("toolchain");
        base.join("own-gate")
    }

    fn tauten(root: &Path, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
            .arg("tauten")
            .args(args)
            .arg("--manifest-path")
            .arg(root.join("Cargo.toml"))
            .output()
            .expect("run cargo-tauten")
    }

    fn json_lines(output: &Output) -> Vec<serde_json::Value> {
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
            .collect()
    }

    /// The N001/P003 findings of the check, as (line, severity,
    /// subsumed_by, owed_to).
    fn sites(root: &Path) -> Vec<(u64, String, String, String)> {
        let output = tauten(root, &["check", "--no-baseline", "--format", "json"]);
        json_lines(&output)
            .into_iter()
            .filter(|d| d["id"] == "TAU-N001" || d["id"] == "TAU-P003")
            .map(|d| {
                let text = |key: &str| d[key].as_str().unwrap_or("").to_owned();
                (
                    d["line"].as_u64().unwrap_or(0),
                    text("severity"),
                    text("subsumed_by"),
                    text("owed_to"),
                )
            })
            .collect()
    }

    fn record(root: &Path) -> Output {
        let output = tauten(root, &["proofs"]);
        assert_eq!(
            output.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        output
    }

    /// `half_pair` spans lines 8 to 15 of the fixture's lib.rs.
    fn in_half_pair(line: u64) -> bool {
        (8..=15).contains(&line)
    }

    #[test]
    fn an_own_gate_proves_and_its_record_subsumes_one_function() {
        let root = scratch("proved");
        let output = record(&root);
        let claims = json_lines(&output);
        assert_eq!(claims.len(), 1, "{claims:?}");
        assert_eq!(claims[0]["outcome"], "proved");
        // The extraction is committed, so the claim is bound to it.
        assert!(
            claims[0]["inputs"]["lean:half_pair"].is_string(),
            "{claims:?}"
        );

        let checked = tauten(
            &root,
            &["proofs", "--check-record", "--require-level", "full"],
        );
        assert_eq!(
            checked.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&checked.stdout)
        );

        let found = sites(&root);
        let (inside, outside): (Vec<_>, Vec<_>) =
            found.iter().partition(|(line, ..)| in_half_pair(*line));
        // Several sites in one function, every one credited to one theorem.
        assert!(inside.len() >= 3, "{found:?}");
        for (_, severity, by, _) in &inside {
            assert_eq!(severity, "warning", "{found:?}");
            assert_eq!(by, "Own.Kernel.half_pair_total", "{found:?}");
        }
        // The unclaimed function's finding stays an error.
        assert_eq!(outside.len(), 1, "{found:?}");
        assert_eq!(outside[0].1, "error", "{found:?}");
        assert_eq!(outside[0].2, "", "{found:?}");
    }

    #[test]
    fn an_edited_source_owes_the_sites_to_a_fresh_record() {
        let root = scratch("moved");
        record(&root);
        let lib = root.join("own-kernel/src/lib.rs");
        let text = fs::read_to_string(&lib).expect("read");
        fs::write(
            &lib,
            text.replace("/// Not claimed", "/// Edited.\n/// Not claimed"),
        )
        .expect("write");
        let found = sites(&root);
        let inside: Vec<_> = found
            .iter()
            .filter(|(line, ..)| in_half_pair(*line))
            .collect();
        assert!(inside.len() >= 3, "{found:?}");
        for (_, severity, by, owed) in &inside {
            assert_eq!(severity, "error", "{found:?}");
            assert_eq!(by, "", "{found:?}");
            assert_eq!(owed, "TAU-R003", "{found:?}");
        }
        let checked = tauten(&root, &["proofs", "--check-record"]);
        assert_eq!(checked.status.code(), Some(1));
    }

    /// Each line a gate must print, removed in turn: the claim is not
    /// proved, and nothing is subsumed.
    #[test]
    fn a_missing_result_line_is_never_a_pass() {
        for (drop, outcome) in [
            ("\"stage\":\"extract\"", "build-failed"),
            ("\"stage\":\"drift\"", "drift"),
            ("\"stage\":\"audit\"", "audit-failed"),
            ("\"total\":", "audit-failed"),
            ("\"theorem\":\"Own.Kernel.half_pair_le\"", "audit-failed"),
            ("\"mutant\":\"first-twice\"", "mutant-survived"),
        ] {
            let root = scratch("missing");
            let gate = root.join("proofs/gate.sh");
            let text = fs::read_to_string(&gate).expect("read");
            let kept: Vec<&str> = text.lines().filter(|l| !l.contains(drop)).collect();
            assert_eq!(kept.len() + 1, text.lines().count(), "{drop}");
            fs::write(&gate, kept.join("\n")).expect("write");
            let output = tauten(&root, &["proofs"]);
            assert_eq!(output.status.code(), Some(1), "{drop}");
            let claims = json_lines(&output);
            assert_eq!(claims[0]["outcome"], outcome, "{drop}: {claims:?}");
            let found = sites(&root);
            assert!(
                found
                    .iter()
                    .all(|(_, severity, by, _)| severity == "error" && by.is_empty()),
                "{drop}: {found:?}"
            );
        }
    }

    /// Without `[gate] try` a ship-level run cannot rerun single mutants;
    /// it says so and runs the full gate instead.
    #[test]
    fn without_a_try_command_ship_runs_the_full_gate() {
        let root = scratch("ship");
        record(&root);
        let output = tauten(&root, &["proofs", "--level", "ship"]);
        assert_eq!(output.status.code(), Some(0));
        let err = String::from_utf8_lossy(&output.stderr);
        assert!(err.contains("needs `[gate] try`"), "{err}");
    }
}
