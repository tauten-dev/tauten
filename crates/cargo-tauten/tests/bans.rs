//! Bans a workspace declares (#114, TAU-A000) end to end, on copies of
//! `fixtures/bans` and the stub crate it depends on.

#[cfg(test)]
mod bans {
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

    /// A copy of `fixtures/bans` beside a copy of its stub, so the relative
    /// path dependency still resolves; the root manifest edited by `edit`.
    fn scratch(name: &str, edit: impl Fn(String) -> String) -> PathBuf {
        let base = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("bans-{name}"));
        let _ = fs::remove_dir_all(&base);
        copy(&fixtures().join("bans"), &base.join("bans"));
        copy(
            &fixtures().join("stubs/archive"),
            &base.join("stubs/archive"),
        );
        fs::copy(
            fixtures().join("../rust-toolchain.toml"),
            base.join("rust-toolchain.toml"),
        )
        .expect("toolchain");
        let root = base.join("bans");
        let manifest = root.join("Cargo.toml");
        let text = fs::read_to_string(&manifest).expect("read");
        fs::write(&manifest, edit(text)).expect("write");
        root
    }

    fn check(root: &Path, structure_only: bool) -> Output {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_cargo-tauten"));
        cmd.args(["tauten", "check", "--no-baseline", "--format", "json"]);
        if structure_only {
            cmd.arg("--structure-only");
        }
        cmd.arg("--manifest-path")
            .arg(root.join("Cargo.toml"))
            .output()
            .expect("run cargo-tauten")
    }

    fn findings(output: &Output) -> Vec<serde_json::Value> {
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
            .filter(|d| d["id"] == "TAU-A000")
            .collect()
    }

    #[test]
    fn declared_bans_report_the_workspace_reason_in_core_only() {
        let root = scratch("reported", |text| text);
        let output = check(&root, false);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let found = findings(&output);
        let sites: Vec<(&str, &str)> = found
            .iter()
            .map(|d| {
                (
                    d["crate"].as_str().unwrap_or(""),
                    d["message"].as_str().unwrap_or(""),
                )
            })
            .collect();
        assert_eq!(sites.len(), 2, "{sites:?}");
        assert!(
            sites.iter().all(|(krate, _)| *krate == "engine"),
            "{sites:?}"
        );
        for d in &found {
            assert_eq!(d["ban"], "project");
            assert_eq!(d["severity"], "error");
            assert!(
                d["why"]
                    .as_str()
                    .is_some_and(|w| w.ends_with("(banned by this workspace)")),
                "{d}"
            );
        }
        assert!(found.iter().any(|d| {
            d["why"]
                .as_str()
                .unwrap_or("")
                .starts_with("writes to an ambient path")
        }));
    }

    #[test]
    fn a_declared_path_that_does_not_resolve_is_a_finding() {
        let root = scratch("unresolved", |text| {
            text.replace("\"archive::extract\"", "\"archive::extrakt\"")
        });
        let output = check(&root, false);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let unresolved: Vec<serde_json::Value> = findings(&output)
            .into_iter()
            .filter(|d| d["file"] == "Cargo.toml")
            .collect();
        assert_eq!(unresolved.len(), 1, "{unresolved:?}");
        assert_eq!(unresolved[0]["ban"], "project");
        assert!(
            unresolved[0]["message"]
                .as_str()
                .unwrap_or("")
                .contains("archive::extrakt")
        );
    }

    #[test]
    fn a_declaration_tauten_cannot_use_stops_the_run() {
        let entry = |body: &str| format!("\n[[workspace.metadata.tauten.ban]]\n{body}\n");
        let cases = [
            (
                "edge",
                entry(
                    "path = \"archive::Archive\"\nkind = \"type\"\ntiers = [\"edge\"]\nreason = \"r\"",
                ),
                "tier `edge`",
            ),
            (
                "unknown-tier",
                entry(
                    "path = \"archive::Archive\"\nkind = \"type\"\ntiers = [\"kernal\"]\nreason = \"r\"",
                ),
                "not a tier",
            ),
            (
                "unknown-key",
                entry(
                    "path = \"archive::Archive\"\nkind = \"type\"\ntiers = [\"core\"]\nreason = \"r\"\nlevel = \"warn\"",
                ),
                "unknown field",
            ),
            (
                "unknown-kind",
                entry(
                    "path = \"archive::Archive\"\nkind = \"struct\"\ntiers = [\"core\"]\nreason = \"r\"",
                ),
                "unknown variant",
            ),
            (
                "empty-reason",
                entry(
                    "path = \"archive::Archive\"\nkind = \"type\"\ntiers = [\"core\"]\nreason = \" \"",
                ),
                "empty `reason`",
            ),
            (
                "twice",
                entry("path = \"archive::extract\"\ntiers = [\"kernel\"]\nreason = \"r\""),
                "declared twice",
            ),
            (
                "built-in",
                entry("path = \"std::process::exit\"\ntiers = [\"core\"]\nreason = \"r\""),
                "already banned in core by TAU-P005",
            ),
        ];
        for (name, extra, why) in cases {
            let root = scratch(name, |text| format!("{text}{extra}"));
            let output = check(&root, true);
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(2), "{name}: {stderr}");
            assert!(stderr.contains(why), "{name}: {stderr}");
        }
    }
}
