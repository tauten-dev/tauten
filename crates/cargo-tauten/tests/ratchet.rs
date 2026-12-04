//! The ratchet end to end: a baseline recorded on the fixture workspace makes
//! the check pass; the same check without it fails.

#[cfg(test)]
mod ratchet {
    use std::path::Path;
    use std::process::Command;

    fn tauten(args: &[&str], manifest: &Path) -> std::process::Output {
        Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
            .arg("tauten")
            .args(args)
            .arg("--manifest-path")
            .arg(manifest)
            .output()
            .expect("run cargo-tauten")
    }

    #[test]
    fn baseline_accepts_exactly_the_recorded_findings() {
        let manifest =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/cases/Cargo.toml");
        let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fixtures-baseline.json");
        let file = file.to_str().expect("utf-8 path");
        let _ = std::fs::remove_file(file);

        let recorded = tauten(&["baseline", "--output", file], &manifest);
        assert!(
            recorded.status.success(),
            "{}",
            String::from_utf8_lossy(&recorded.stderr)
        );

        let with = tauten(&["check", "--baseline", file], &manifest);
        assert_eq!(
            with.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&with.stdout)
        );
        assert!(String::from_utf8_lossy(&with.stdout).contains("accepted by the baseline"));

        let without = tauten(&["check", "--no-baseline"], &manifest);
        assert_eq!(without.status.code(), Some(1));

        // Re-recording with nothing changed is allowed and idempotent.
        let again = tauten(&["baseline", "--output", file], &manifest);
        assert!(again.status.success());

        // Headroom in an entry is stale: TAU-R001, labelled with the crate's
        // real tier (it used to say "untiered").
        let mut doc: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(file).expect("read")).expect("json");
        let entry = doc["entries"]
            .as_array_mut()
            .expect("entries")
            .iter_mut()
            .find(|e| e["crate"] == "rej-unwrap")
            .expect("rej-unwrap entry");
        entry["count"] = serde_json::json!(entry["count"].as_u64().expect("count") + 1);
        std::fs::write(file, doc.to_string()).expect("write");
        let stale = tauten(&["check", "--baseline", file], &manifest);
        assert_eq!(stale.status.code(), Some(1));
        let text = String::from_utf8_lossy(&stale.stdout);
        assert!(text.contains("error[TAU-R001]"), "{text}");
        assert!(text.contains("core crate `rej-unwrap`"), "{text}");
        assert!(!text.contains("untiered"), "{text}");
    }

    /// A baseline from a newer tauten is refused by the kernel's
    /// `version::admit` (A10, #14), never read as the current format.
    #[test]
    fn a_newer_baseline_is_refused() {
        let manifest =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/cases/Cargo.toml");
        let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fixtures-baseline-newer.json");
        let file = file.to_str().expect("utf-8 path");
        let _ = std::fs::remove_file(file);
        let recorded = tauten(&["baseline", "--output", file], &manifest);
        assert!(
            recorded.status.success(),
            "{}",
            String::from_utf8_lossy(&recorded.stderr)
        );
        let mut doc: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(file).expect("read")).expect("json");
        doc["version"] = serde_json::json!(99);
        std::fs::write(file, doc.to_string()).expect("write");
        let out = tauten(&["check", "--baseline", file], &manifest);
        assert_eq!(
            out.status.code(),
            Some(2),
            "{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("format version 99, newer than this tauten reads"),
            "{err}"
        );
    }

    /// A structural run (`--structure-only`) judges only the entries of the
    /// rules it ran, so it shares one baseline with full runs (#120): it
    /// neither reports Clippy entries stale nor drops them when it records.
    #[test]
    fn a_structural_run_judges_only_structural_entries() {
        let manifest =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/cases/Cargo.toml");
        let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fixtures-baseline-structural.json");
        let file = file.to_str().expect("utf-8 path");
        let _ = std::fs::remove_file(file);
        let recorded = tauten(&["baseline", "--output", file], &manifest);
        assert!(
            recorded.status.success(),
            "{}",
            String::from_utf8_lossy(&recorded.stderr)
        );
        let full = std::fs::read_to_string(file).expect("read");
        let doc: serde_json::Value = serde_json::from_str(&full).expect("json");
        let has = |doc: &serde_json::Value, krate: &str, id: &str| {
            doc["entries"]
                .as_array()
                .expect("entries")
                .iter()
                .any(|e| e["crate"] == krate && e["id"] == id)
        };
        // The full baseline holds a Clippy entry and a structural one.
        assert!(has(&doc, "rej-unwrap", "TAU-P001"), "{full}");
        assert!(has(&doc, "rej-kernel-dep", "TAU-T003"), "{full}");

        let structural = tauten(
            &["check", "--structure-only", "--baseline", file],
            &manifest,
        );
        let text = String::from_utf8_lossy(&structural.stdout);
        assert_eq!(structural.status.code(), Some(0), "{text}");
        assert!(!text.contains("TAU-R001"), "{text}");

        // Recording from a structural run rewrites only structural entries.
        let again = tauten(
            &["baseline", "--structure-only", "--output", file],
            &manifest,
        );
        assert!(
            again.status.success(),
            "{}",
            String::from_utf8_lossy(&again.stderr)
        );
        assert_eq!(std::fs::read_to_string(file).expect("read"), full);

        // Headroom in a structural entry is still stale under a structural
        // run; the Clippy entries are still not.
        let mut doc = doc;
        let entry = doc["entries"]
            .as_array_mut()
            .expect("entries")
            .iter_mut()
            .find(|e| e["crate"] == "rej-kernel-dep" && e["id"] == "TAU-T003")
            .expect("rej-kernel-dep entry");
        entry["count"] = serde_json::json!(entry["count"].as_u64().expect("count") + 1);
        std::fs::write(file, doc.to_string()).expect("write");
        let stale = tauten(
            &["check", "--structure-only", "--baseline", file],
            &manifest,
        );
        assert_eq!(stale.status.code(), Some(1));
        let text = String::from_utf8_lossy(&stale.stdout);
        assert_eq!(text.matches("error[TAU-R001]").count(), 1, "{text}");
        assert!(text.contains("TAU-T003"), "{text}");
    }
}
