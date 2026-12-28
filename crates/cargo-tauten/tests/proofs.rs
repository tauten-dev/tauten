//! The proof tier end to end (proof plan P5), on `fixtures/proofs-subsume`:
//! a kernel crate whose `proofs/claims.json` was recorded by a real gate
//! run. Fresh proofs subsume the arithmetic/indexing findings of their
//! functions; a stale record, a non-total theorem or an unclaimed function
//! subsumes nothing; `cargo tauten proofs` without the toolchain reports
//! `tool-missing` and never `proved`; `init --proofs` writes the template.

#[cfg(test)]
mod proofs {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    fn fixture() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/proofs-subsume")
    }

    fn tauten(args: &[&str], root: &Path) -> Output {
        Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
            .arg("tauten")
            .args(args)
            .arg("--manifest-path")
            .arg(root.join("Cargo.toml"))
            .output()
            .expect("run cargo-tauten")
    }

    fn copy(from: &Path, to: &Path) {
        fs::create_dir_all(to).expect("mkdir");
        for entry in fs::read_dir(from).expect("read dir") {
            let entry = entry.expect("entry");
            let name = entry.file_name();
            if name == "target" || name == ".lake" {
                continue;
            }
            if entry.file_type().expect("type").is_dir() {
                copy(&entry.path(), &to.join(&name));
            } else {
                fs::copy(entry.path(), to.join(&name)).expect("copy");
            }
        }
    }

    /// A fresh copy of the fixture in the test's scratch directory.
    fn scratch(name: &str) -> PathBuf {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("proofs-{name}"));
        let _ = fs::remove_dir_all(&dir);
        copy(&fixture(), &dir);
        dir
    }

    /// (line, rule, severity, subsumed_by) of every TAU finding.
    fn findings(output: &Output) -> Vec<(u64, String, String, Option<String>)> {
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(|line| serde_json::from_str::<serde_json::Value>(line).expect("json"))
            .filter(|d| d["id"].as_str().is_some_and(|id| id.starts_with("TAU-")))
            .filter(|d| d["id"] != "TAU-D001")
            .map(|d| {
                (
                    d["line"].as_u64().unwrap_or(0),
                    d["id"].as_str().unwrap_or("").to_owned(),
                    d["severity"].as_str().unwrap_or("").to_owned(),
                    d["subsumed_by"].as_str().map(str::to_owned),
                )
            })
            .collect()
    }

    fn row(
        line: u64,
        id: &str,
        severity: &str,
        by: Option<&str>,
    ) -> (u64, String, String, Option<String>) {
        (
            line,
            id.to_owned(),
            severity.to_owned(),
            by.map(str::to_owned),
        )
    }

    const ADD: &str = "Proofs.SubKernel.add_capped_spec";
    const FIRST: &str = "Proofs.SubKernel.first_or_zero_spec";
    const COPY: &str = "Proofs.SubKernel.copy_all_total";

    #[test]
    fn fresh_proofs_subsume_the_findings_of_their_functions_only() {
        let output = tauten(&["check", "--format", "json"], &fixture());
        assert_eq!(
            output.status.code(),
            Some(1),
            "double and triple still fail"
        );
        assert_eq!(
            findings(&output),
            [
                row(8, "TAU-N001", "warning", Some(ADD)),
                row(8, "TAU-N001", "warning", Some(ADD)),
                row(14, "TAU-P003", "warning", Some(FIRST)),
                // `double`: its theorem has a hypothesis (audit-failed)
                row(21, "TAU-N001", "error", None),
                // `triple`: no claim
                row(27, "TAU-N001", "error", None),
                // `copy_all`: total under the allocation bound
                row(50, "TAU-P003", "warning", Some(COPY)),
                row(51, "TAU-N001", "warning", Some(COPY)),
                // `bump_all`: an extra hypothesis (audit-failed)
                row(61, "TAU-N001", "error", None),
            ]
        );
        let human = tauten(&["check", "--warnings"], &fixture());
        let text = String::from_utf8_lossy(&human.stdout);
        assert!(
            text.contains(&format!("= subsumed by proof {ADD}")),
            "{text}"
        );
        assert!(text.contains("3 subsumed by proofs"), "{text}");
        assert!(
            text.contains("2 subsumed under named assumptions"),
            "{text}"
        );
        assert!(
            text.contains(&format!(
                "= subsumed by proof {COPY} under ALLOC.object-size"
            )),
            "{text}"
        );
    }

    /// Subsumed under the allocation bound: the JSON names the assumption,
    /// the unconditional sites carry no `subsumed_under`, and `obligations`
    /// counts the two apart.
    #[test]
    fn subsumption_under_the_allocation_bound_is_counted_apart() {
        let output = tauten(&["check", "--format", "json"], &fixture());
        let lines: Vec<serde_json::Value> = String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(|line| serde_json::from_str(line).expect("json"))
            .filter(|d: &serde_json::Value| {
                d["id"]
                    .as_str()
                    .is_some_and(|i| i.starts_with("TAU-N") || i == "TAU-P003")
            })
            .collect();
        for d in &lines {
            let under = d["line"] == 50 || d["line"] == 51;
            assert_eq!(d.get("subsumed_under").is_some(), under, "{d}");
            if under {
                assert_eq!(
                    d["subsumed_under"],
                    serde_json::json!(["ALLOC.object-size"])
                );
                assert_eq!(d["severity"], "warning");
            }
        }
        let obligations = tauten(&["obligations"], &fixture());
        let text = String::from_utf8_lossy(&obligations.stdout);
        assert!(
            text.contains("8 obligation(s): 3 proved, 2 proved under named assumptions, 0 open and baselined, 3 open"),
            "{text}"
        );
    }

    /// An edited vendored module, or another assumption declared beside the
    /// admitted one, withdraws the credit; the rest of the record is intact.
    #[test]
    fn an_edited_allocation_module_withdraws_the_credit() {
        let edited = scratch("alloc-edited");
        let module = edited.join("proofs/Proofs/TautenAlloc.lean");
        let text = fs::read_to_string(&module).expect("read");
        fs::write(&module, text.replace("0 < elemBytes ∧ ", "")).expect("write");
        let output = tauten(&["check", "--format", "json"], &edited);
        let sites = findings(&output);
        for line in [50, 51] {
            let site = sites.iter().find(|s| s.0 == line).expect("site");
            assert_eq!(site.2, "error", "{sites:?}");
            assert!(site.3.is_none(), "{sites:?}");
        }
    }

    fn assert_nothing_subsumed(root: &Path) {
        let output = tauten(&["check", "--format", "json"], root);
        let all = findings(&output);
        // A stale record also says so, once (TAU-R003); with no record there
        // is nothing to say.
        let (stale, rest): (Vec<_>, Vec<_>) =
            all.iter().partition(|(_, id, _, _)| id == "TAU-R003");
        assert!(stale.len() <= 1, "{all:?}");
        assert_eq!(rest.len(), 8, "{all:?}");
        assert!(
            rest.iter()
                .all(|(_, _, severity, by)| severity == "error" && by.is_none()),
            "{all:?}"
        );
    }

    /// A finding's `(line, id, owed_to)`.
    type Site = (u64, String, Option<String>);

    /// The JSON lines of a check: `(line, id, owed_to)` for every finding
    /// of a TAU rule, and the `TAU-R003` finding itself.
    fn owed(output: &Output) -> (Vec<Site>, Vec<serde_json::Value>) {
        let lines: Vec<serde_json::Value> = String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(|line| serde_json::from_str(line).expect("json"))
            .filter(|d: &serde_json::Value| {
                d["id"].as_str().is_some_and(|id| id.starts_with("TAU-")) && d["id"] != "TAU-D001"
            })
            .collect();
        let stale = lines
            .iter()
            .filter(|d| d["id"] == "TAU-R003")
            .cloned()
            .collect();
        let sites = lines
            .iter()
            .filter(|d| d["id"] != "TAU-R003")
            .map(|d| {
                (
                    d["line"].as_u64().unwrap_or(0),
                    d["id"].as_str().unwrap_or("").to_owned(),
                    d["owed_to"].as_str().map(str::to_owned),
                )
            })
            .collect();
        (sites, stale)
    }

    /// TAU-R003: a record for an earlier source is reported once, the sites
    /// it would have subsumed are errors owed to it, the others are not.
    #[test]
    fn a_stale_record_is_one_finding_and_owes_its_sites() {
        let root = fixture().join("../rej-stale-record");
        let output = tauten(&["check", "--format", "json"], &root);
        assert_eq!(output.status.code(), Some(1));
        let (sites, stale) = owed(&output);
        assert_eq!(stale.len(), 1, "{stale:?}");
        let r003 = &stale[0];
        assert_eq!(r003["severity"], "error");
        assert_eq!(r003["file"], "proofs/claims.json");
        assert_eq!(r003["claims"], 4);
        assert_eq!(r003["stale_claims"], 4);
        assert_eq!(r003["moved"][0]["input"], "fingerprint");
        let owed_to = |by: &str| Some(by.to_owned());
        assert_eq!(
            sites,
            [
                (8, "TAU-N001".to_owned(), owed_to("TAU-R003")),
                (8, "TAU-N001".to_owned(), owed_to("TAU-R003")),
                (14, "TAU-P003".to_owned(), owed_to("TAU-R003")),
                // `double`: not proved; `triple`: no claim
                (21, "TAU-N001".to_owned(), None),
                (27, "TAU-N001".to_owned(), None),
            ]
        );
        let human = tauten(&["check"], &root);
        let text = String::from_utf8_lossy(&human.stdout);
        assert!(
            text.contains("error[TAU-R003]: proofs/claims.json is stale for 4 of 4 claims"),
            "{text}"
        );
        assert!(
            text.contains("error[TAU-N001] (owed to TAU-R003)"),
            "{text}"
        );
        assert!(text.contains("(3 owed to a stale proof record)"), "{text}");
        // The accept fixture: the same crate with its record fresh.
        let output = tauten(&["check", "--format", "json"], &fixture());
        let (sites, stale) = owed(&output);
        assert!(stale.is_empty(), "{stale:?}");
        assert!(sites.iter().all(|(_, _, by)| by.is_none()), "{sites:?}");
    }

    /// `baseline` refuses owed sites; a fresh record's sites are recorded.
    #[test]
    fn the_baseline_refuses_owed_sites() {
        let stale = scratch("baseline-stale");
        copy(&fixture().join("../rej-stale-record"), &stale);
        let path = stale.join("tauten-baseline.json");
        let output = tauten(&["baseline"], &stale);
        assert!(!output.status.success(), "refused");
        let err = String::from_utf8_lossy(&output.stderr);
        assert!(
            err.contains("TAU-R003") && err.contains("3 finding(s)"),
            "{err}"
        );
        assert!(!path.exists(), "nothing was recorded");
        let fresh = scratch("baseline-fresh");
        let output = tauten(&["baseline"], &fresh);
        assert_eq!(
            output.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(fresh.join("tauten-baseline.json").exists());
    }

    #[test]
    fn a_stale_proof_never_silences_a_lint() {
        // The Rust source changed after the gate ran.
        let edited = scratch("stale-source");
        let lib = edited.join("sub-kernel/src/lib.rs");
        let text = fs::read_to_string(&lib).expect("read");
        fs::write(&lib, text.replace("u32::MAX } else", "u32::MAX - 0 } else")).expect("write");
        assert_nothing_subsumed(&edited);

        // A theorem changed after the gate ran.
        let edited = scratch("stale-proof");
        let theorems = edited.join("proofs/Proofs/SubKernel.lean");
        let text = fs::read_to_string(&theorems).expect("read");
        fs::write(&theorems, format!("{text}\n-- edited\n")).expect("write");
        assert_nothing_subsumed(&edited);

        // The workspace manifest, which extraction reads, changed.
        let edited = scratch("stale-manifest");
        let manifest = edited.join("Cargo.toml");
        let text = fs::read_to_string(&manifest).expect("read");
        fs::write(&manifest, format!("{text}\n# edited\n")).expect("write");
        assert_nothing_subsumed(&edited);
    }

    #[test]
    fn a_version_bump_keeps_proofs_fresh() {
        let bumped = scratch("version-bump");
        let manifest = bumped.join("Cargo.toml");
        let text = fs::read_to_string(&manifest).expect("read");
        fs::write(
            &manifest,
            text.replace("version = \"0.0.0\"", "version = \"0.0.1\""),
        )
        .expect("write");
        let output = tauten(&["check"], &bumped);
        let text = String::from_utf8_lossy(&output.stdout);
        assert!(text.contains("3 subsumed by proofs"), "{text}");
    }

    fn outcomes(output: &Output) -> Vec<String> {
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(|line| serde_json::from_str::<serde_json::Value>(line).expect("json"))
            .map(|r| r["outcome"].as_str().unwrap_or("").to_owned())
            .collect()
    }

    #[test]
    fn without_the_toolchain_every_claim_is_tool_missing() {
        for (name, command) in [
            ("absent", r#"["tauten-no-such-gate-command"]"#),
            ("silent", r#"["sh", "-c", "exit 0"]"#),
            (
                "missing",
                r#"["sh", "-c", "echo 'TAUTEN-PROOFS {\"stage\":\"tools\",\"status\":\"missing\",\"detail\":\"no image\"}'; exit 3"]"#,
            ),
        ] {
            let root = scratch(&format!("tools-{name}"));
            let claims = root.join("proofs/claims.toml");
            let text = fs::read_to_string(&claims).expect("read");
            let text = text.replace(
                r#"command = ["sh", "proofs/run.sh"]"#,
                &format!("command = {command}"),
            );
            fs::write(&claims, text).expect("write");
            let record = root.join("proofs/claims.json");
            let before = fs::read_to_string(&record).expect("recorded");
            let output = tauten(&["proofs", "--live"], &root);
            assert_eq!(output.status.code(), Some(1), "{name}");
            assert_eq!(outcomes(&output), ["tool-missing"; 7], "{name}");
            // #52: an attempt is not a result; the record is untouched.
            assert_eq!(fs::read_to_string(&record).expect("kept"), before, "{name}");
            assert!(String::from_utf8_lossy(&output.stderr).contains("not recording"));
            // With no previous record, none is created.
            fs::remove_file(&record).expect("remove");
            let output = tauten(&["proofs", "--live"], &root);
            assert_eq!(output.status.code(), Some(1), "{name}");
            assert_eq!(outcomes(&output), ["tool-missing"; 7], "{name}");
            assert!(!record.exists(), "{name}: an attempt wrote a record");
            // and with no record the check subsumes nothing
            assert_nothing_subsumed(&root);
        }
    }

    /// #52: in a clean clone, an attempt with the toolchain unavailable
    /// leaves the checkout clean, so the same command can simply be retried
    /// (never refused for uncommitted changes it wrote itself).
    #[test]
    fn a_missing_tool_leaves_a_clean_checkout_to_retry() {
        let root = scratch("retry");
        let claims = root.join("proofs/claims.toml");
        let text = fs::read_to_string(&claims).expect("read").replace(
            r#"command = ["sh", "proofs/run.sh"]"#,
            r#"command = ["sh", "-c", "echo 'TAUTEN-PROOFS {\"stage\":\"tools\",\"status\":\"missing\",\"detail\":\"daemon unavailable\"}'; exit 3"]"#,
        );
        fs::write(&claims, text).expect("write");
        let git = |args: &[&str]| {
            Command::new("git")
                .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
                .args(args)
                .current_dir(&root)
                .output()
                .expect("git")
        };
        assert!(git(&["init", "-q"]).status.success());
        assert!(git(&["add", "-A"]).status.success());
        assert!(git(&["commit", "-q", "-m", "fixture"]).status.success());
        for attempt in ["first", "retry"] {
            let out = tauten(&["proofs"], &root);
            let err = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(1), "{attempt}: {err}");
            assert!(!err.contains("uncommitted changes"), "{attempt}: {err}");
            assert_eq!(outcomes(&out), ["tool-missing"; 7], "{attempt}");
            let status = git(&["status", "--porcelain"]);
            assert!(
                status.stdout.is_empty(),
                "{attempt}: {}",
                String::from_utf8_lossy(&status.stdout)
            );
        }
    }

    #[test]
    fn init_writes_the_template_once() {
        let root = scratch("init");
        fs::remove_dir_all(root.join("proofs")).expect("remove proofs");
        let plan = tauten(&["init", "--proofs", "sub-kernel"], &root);
        assert!(plan.status.success());
        assert!(!root.join("proofs").exists(), "a plan writes nothing");
        let written = tauten(&["init", "--proofs", "sub-kernel", "--write"], &root);
        assert!(
            written.status.success(),
            "{}",
            String::from_utf8_lossy(&written.stderr)
        );
        for file in [
            "claims.toml",
            "gate.py",
            "run.sh",
            "Audit.lean",
            "Proofs/SubKernel.lean",
            "Proofs/TautenTotal.lean",
            "TRUST.md",
        ] {
            let text = fs::read_to_string(root.join("proofs").join(file)).expect(file);
            assert!(!text.contains("{{"), "{file} has an unfilled placeholder");
        }
        let claims = fs::read_to_string(root.join("proofs/claims.toml")).expect("claims");
        assert!(claims.contains(r#"crates = ["sub-kernel"]"#), "{claims}");
        let again = tauten(&["init", "--proofs", "sub-kernel", "--write"], &root);
        assert!(!again.status.success(), "never over an existing proofs/");
        let unknown = tauten(&["init", "--proofs", "no-such-crate"], &root);
        assert!(!unknown.status.success());
    }
    #[test]
    fn deleting_a_mutant_fails_check_unless_amended() {
        let edited = scratch("mutant-deleted");
        let claims = edited.join("proofs/claims.toml");
        let text = fs::read_to_string(&claims).expect("read");
        let swapped = text.replacen(
            r#"mutants = ["guard-dropped"]"#,
            r#"mutants = ["guard-weakened"]"#,
            1,
        );
        assert_ne!(swapped, text);
        fs::write(&claims, &swapped).expect("write");
        let out = tauten(&["check", "--format", "json"], &edited);
        let r002: Vec<_> = findings(&out)
            .into_iter()
            .filter(|f| f.1 == "TAU-R002")
            .collect();
        assert_eq!(r002.len(), 1, "{}", String::from_utf8_lossy(&out.stdout));
        assert_eq!(r002[0].2, "error");
        assert!(!out.status.success());

        let amend = "\n[[amend]]\nfile = \"sub-kernel/src/lib.rs\"\nfunction = \"add_capped\"\nkind = \"mutant\"\nname = \"guard-dropped\"\nreason = \"replaced by guard-weakened\"\n";
        fs::write(&claims, format!("{swapped}{amend}")).expect("write");
        let out = tauten(&["check", "--format", "json"], &edited);
        assert!(findings(&out).iter().all(|f| f.1 != "TAU-R002"));
    }
    #[test]
    fn init_turns_on_release_overflow_checks() {
        let root = scratch("init-hardening");
        let manifest = root.join("Cargo.toml");
        let text = fs::read_to_string(&manifest).expect("read");
        let start = text.find("\n# TAU-H001").expect("the fixture sets it");
        fs::write(&manifest, &text[..start]).expect("write");
        let before = tauten(&["check", "--format", "json"], &root);
        assert!(findings(&before).iter().any(|f| f.1 == "TAU-H001"));
        let plan = tauten(&["init"], &root);
        assert!(String::from_utf8_lossy(&plan.stdout).contains("overflow-checks = true"));
        assert!(
            !fs::read_to_string(&manifest)
                .expect("read")
                .contains("overflow-checks")
        );
        tauten(&["init", "--write"], &root);
        assert!(
            fs::read_to_string(&manifest)
                .expect("read")
                .contains("overflow-checks = true")
        );
        let after = tauten(&["check", "--format", "json"], &root);
        assert!(findings(&after).iter().all(|f| f.1 != "TAU-H001"));
    }
    #[test]
    fn check_extract_is_never_clean_without_the_toolchain() {
        let root = scratch("extract-missing");
        let out = tauten(&["check", "--extract", "--format", "json"], &root);
        assert!(
            findings(&out).iter().any(|f| f.1 == "TAU-K004"),
            "no [gate] extract"
        );
        let claims = root.join("proofs/claims.toml");
        let text = fs::read_to_string(&claims).expect("read");
        let text = text.replacen(
            "[gate]\n",
            "[gate]\nextract = [\"sh\", \"-c\", \"echo 'TAUTEN-PROOFS {\\\"stage\\\":\\\"tools\\\",\\\"status\\\":\\\"missing\\\",\\\"detail\\\":\\\"no image\\\"}'; exit 3\"]\n",
            1,
        );
        fs::write(&claims, text).expect("write");
        let out = tauten(&["check", "--extract", "--format", "json"], &root);
        let k004: Vec<_> = findings(&out)
            .into_iter()
            .filter(|f| f.1 == "TAU-K004")
            .collect();
        assert_eq!(k004.len(), 1, "{}", String::from_utf8_lossy(&out.stdout));
        assert_eq!(k004[0].2, "error");
        assert!(String::from_utf8_lossy(&out.stdout).contains("tool-missing: no image"));
        assert_eq!(out.status.code(), Some(1));
        let plain = tauten(&["proofs", "extract"], &root);
        assert_eq!(plain.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&plain.stdout).contains("tool-missing"));
    }
    /// The machine and calibrate libraries ship identically in the template,
    /// in tauten's own proofs, and in the standalone TautenMachine Lake package.
    #[test]
    fn the_machine_library_is_one_file() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let own = fs::read_to_string(root.join("proofs/Tauten/Machine.lean")).expect("own");
        let shipped = fs::read_to_string(
            root.join("crates/cargo-tauten/templates/proofs/Proofs/TautenMachine.lean"),
        )
        .expect("template");
        let pkg = fs::read_to_string(root.join("lean/tauten-machine/TautenMachine/Machine.lean"))
            .expect("package");
        assert_eq!(own, shipped);
        assert_eq!(own, pkg);

        let cal_own =
            fs::read_to_string(root.join("proofs/Tauten/TautenCalibrate.lean")).expect("cal own");
        let cal_tpl = fs::read_to_string(
            root.join("crates/cargo-tauten/templates/proofs/Proofs/TautenCalibrate.lean"),
        )
        .expect("cal template");
        let cal_pkg =
            fs::read_to_string(root.join("lean/tauten-machine/TautenMachine/Calibrate.lean"))
                .expect("cal package");
        assert_eq!(cal_own, cal_tpl);
        assert_eq!(cal_own, cal_pkg);
    }
    /// #41: in a Git checkout the gate runs on a snapshot of HEAD, so an
    /// edit to the live tree during the run changes nothing; with --live
    /// the same edit is drift; uncommitted changes are refused.
    #[test]
    fn the_gate_checks_a_snapshot_of_the_commit() {
        let root = scratch("snapshot");
        let git = |args: &[&str]| {
            let out = Command::new("git")
                .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid"])
                .args(args)
                .current_dir(&root)
                .output()
                .expect("git");
            assert!(
                out.status.success(),
                "git {args:?}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
        };
        let lib = root.join("sub-kernel/src/lib.rs");
        // A stand-in gate that reports every claim proved, then edits the
        // live tree (as a developer would during a long run).
        let fake = format!(
            r#"import json, tomllib
c = tomllib.load(open("proofs/claims.toml", "rb"))
def e(**f): print("TAUTEN-PROOFS " + json.dumps(f))
for s in ("tools", "extract", "drift", "build"): e(stage=s, status="ok")
seen = set()
for k in c["claim"]:
    for t in k["theorems"] + ([k["witness"]] if "witness" in k else []):
        if t in seen: continue
        seen.add(t)
        e(theorem=t, status="ok")
        e(theorem=t, premises=k.get("assumes", []))
    if "witness" in k: e(theorem=k["witness"], establishes=k["assumes"])
    if "total" in k: e(total=k["total"], function=k["lean"])
e(stage="audit", status="ok")
for k in c["claim"]:
    for m in k["mutants"]: e(mutant=m, status="killed", broken=[k["theorems"][0]])
e(stage="mutants", status="ok")
open({lib:?}, "a").write("// edited during the run\n")
"#,
            lib = lib.display().to_string()
        );
        fs::write(root.join("fake_gate.py"), fake).expect("write");
        let gate = "python3 fake_gate.py".to_owned();
        let claims = root.join("proofs/claims.toml");
        let text = fs::read_to_string(&claims).expect("read").replace(
            r#"command = ["sh", "proofs/run.sh"]"#,
            &format!("command = [\"sh\", \"-c\", {gate:?}]"),
        );
        fs::write(&claims, text).expect("write");
        // A Cargo project ignores `target/`, where the gate keeps progress.
        fs::write(root.join(".gitignore"), "target/\n").expect("write");
        git(&["init", "-q"]);
        git(&["add", "-A"]);
        git(&["commit", "-q", "-m", "fixture"]);

        let snap = tauten(&["proofs", "--no-write"], &root);
        assert!(String::from_utf8_lossy(&snap.stderr).contains("gating a snapshot of commit"));
        let outcomes = outcomes(&snap);
        assert!(outcomes.iter().all(|o| o == "proved"), "{outcomes:?}");
        // The gate edited the live file, so the tree is now dirty: refused.
        let dirty = tauten(&["proofs", "--no-write"], &root);
        assert_eq!(dirty.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&dirty.stderr).contains("uncommitted changes"));
        // On the live tree, the same edit during the run is drift.
        git(&["checkout", "--", "."]);
        let live = tauten(&["proofs", "--no-write", "--live"], &root);
        assert!(
            outcomes_all(&live, "drift"),
            "{:?}",
            super::proofs::outcomes_of(&live)
        );
        git(&["checkout", "--", "."]);
        // The record names the commit it was about.
        tauten(&["proofs"], &root);
        let record = fs::read_to_string(root.join("proofs/claims.json")).expect("record");
        assert!(record.contains("\"commit\""), "{record}");
    }

    fn outcomes_all(output: &Output, want: &str) -> bool {
        let o = outcomes(output);
        !o.is_empty() && o.iter().all(|x| x == want)
    }

    pub(super) fn outcomes_of(output: &Output) -> Vec<String> {
        outcomes(output)
    }
    /// #44: `proofs try` reports a partial result and never records it.
    #[test]
    fn try_is_partial_and_never_recorded() {
        let root = scratch("try");
        let claims = root.join("proofs/claims.toml");
        let before_record = fs::read_to_string(root.join("proofs/claims.json")).expect("record");
        let none = tauten(&["proofs", "try", "--mutants", "guard-dropped"], &root);
        assert_eq!(none.status.code(), Some(2), "no [gate] try configured");
        let text = fs::read_to_string(&claims).expect("read").replacen(
            "[gate]\n",
            "[gate]\ntry = [\"sh\", \"-c\", \"for s in tools extract drift build audit; do echo \\\"TAUTEN-PROOFS {\\\\\\\"stage\\\\\\\":\\\\\\\"$s\\\\\\\",\\\\\\\"status\\\\\\\":\\\\\\\"ok\\\\\\\"}\\\"; done\", \"x\"]\n",
            1,
        );
        fs::write(&claims, text).expect("write");
        let out = tauten(&["proofs", "try", "--mutants", "guard-dropped"], &root);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.starts_with("PARTIAL add_capped:"), "{stdout}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("not recorded"));
        assert_eq!(
            out.status.code(),
            Some(1),
            "theorems unreported here: not proved"
        );
        assert_eq!(
            fs::read_to_string(root.join("proofs/claims.json")).expect("record"),
            before_record
        );
    }

    /// Writfold #401: `--mutants a,b` is two names; a name nothing declares
    /// is refused before the gate runs.
    #[test]
    fn try_reads_comma_lists_and_refuses_unknown_names() {
        let root = scratch("try-names");
        let claims = root.join("proofs/claims.toml");
        let text = fs::read_to_string(&claims).expect("read").replacen(
            "[gate]\n",
            "[gate]\ntry = [\"sh\", \"-c\", \"echo ran >> ran.txt\", \"x\"]\n",
            1,
        );
        fs::write(&claims, text).expect("write");
        let out = tauten(
            &["proofs", "try", "--mutants", "guard-dropped,nonesuch"],
            &root,
        );
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{err}");
        assert!(err.contains("mutant `nonesuch`"), "{err}");
        assert!(!err.contains("`guard-dropped`"), "{err}");
        assert!(!root.join("ran.txt").exists(), "the gate ran");
        let out = tauten(&["proofs", "try", "--theorems", "No.such_theorem"], &root);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{err}");
        assert!(err.contains("theorem `No.such_theorem`"), "{err}");
        // Two declared names, comma-joined: both are run.
        let out = tauten(
            &["proofs", "try", "--mutants", "guard-dropped,stored-wins"],
            &root,
        );
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains("PARTIAL run of 2 mutant(s)"), "{err}");
    }

    /// D3: the obligations reproduce `check`'s counts: proved = subsumed,
    /// open and baselined = accepted by the ratchet, open = failing.
    #[test]
    fn obligations_reproduce_the_check_counts() {
        let root = scratch("obligations");
        let out = tauten(&["obligations"], &root);
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(!out.status.success());
        assert!(
            text.contains("sub-kernel: 8 obligation(s): 3 proved, 2 proved under named assumptions, 0 open and baselined, 3 open"),
            "{text}"
        );
        let base = tauten(&["baseline"], &root);
        assert!(
            base.status.success(),
            "{}",
            String::from_utf8_lossy(&base.stderr)
        );
        let out = tauten(&["obligations"], &root);
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{text}");
        assert!(
            text.contains("sub-kernel: 8 obligation(s): 3 proved, 2 proved under named assumptions, 3 open and baselined, 0 open"),
            "{text}"
        );
    }

    /// A7b: a claim inherited from tauten's shipped record is proved under
    /// the same assumptions; a version other than the locked one is not.
    /// #51: a configured but empty inventory proves nothing. It fails at
    /// every level and in `verify`, writes no record, and leaves a previous
    /// record to TAU-R002.
    #[test]
    fn an_empty_inventory_never_passes() {
        let root = scratch("empty");
        let claims = root.join("proofs/claims.toml");
        let text = fs::read_to_string(&claims).expect("read");
        let gate_only = text.split("[[claim]]").next().expect("header").to_owned();
        fs::write(&claims, gate_only).expect("write");
        let record = root.join("proofs/claims.json");
        let before = fs::read_to_string(&record).expect("recorded");

        // With a record on file, dropping every claim is a weakening.
        let weakened = tauten(&["proofs", "--live"], &root);
        assert_eq!(weakened.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&weakened.stderr).contains("TAU-R002"));
        assert_eq!(fs::read_to_string(&record).expect("kept"), before);

        // Without one, nothing is checked: refused, and nothing recorded.
        fs::remove_file(&record).expect("remove record");
        for args in [
            &["proofs", "--live"][..],
            &["proofs", "--live", "--level", "ship"],
            &["verify", "--level", "ship", "--live"],
        ] {
            let out = tauten(args, &root);
            let err = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(1), "{args:?}: {err}");
            assert!(err.contains("no theorem was checked"), "{args:?}: {err}");
            assert!(!err.contains("0 of 0"), "{args:?}: {err}");
            assert!(!record.exists(), "{args:?} wrote a record");
        }
    }

    #[test]
    fn an_inherited_claim_carries_the_dependency_badge() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/inherit");
        let run = |args: &[&str]| tauten(args, &root);
        let out = run(&["proofs", "--live", "--no-write"]);
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success(),
            "{text}{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let record: serde_json::Value =
            serde_json::from_str(text.lines().next().expect("a record")).expect("json");
        assert_eq!(record["badge"], "proved-under");
        assert_eq!(
            record["assumes"],
            serde_json::json!(["FS.rename-atomic", "FS.sync-file"])
        );
        let shipped = fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../crates/tauten/claims.json"),
        )
        .expect("tauten ships its claims");
        assert!(shipped.contains("\"function\": \"step\""));
        // A shared kernel helper (A10, #14): proved without assumptions.
        let helper: serde_json::Value =
            serde_json::from_str(text.lines().nth(1).expect("a second record")).expect("json");
        assert_eq!(helper["function"], "charge");
        assert_eq!(helper["badge"], "proved", "{helper}");
    }
}
