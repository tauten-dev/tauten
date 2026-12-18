//! Ship-level reuse against full runs (0.2.1, #83): a stand-in gate driven
//! by a table records which mutants it was asked to run, and a ship run
//! must agree with a full run on the same tree, per claim and mutant, about
//! status and the claim's theorems each mutant broke.

#[cfg(test)]
mod ship {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    fn fixture() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/proofs-subsume")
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

    /// The stand-in gate. It reports every stage and every claim's theorems
    /// as passing, then one result per selected mutant: all of them for the
    /// full command, the comma list in its last argument for `try`. Each
    /// mutant's result comes from `kills.json` (mutant -> {status,
    /// broken, direct, changed, rebuilt}); absent, it is killed breaking the
    /// first theorem of the claim listing it. `uses.json` (theorem -> the
    /// extracted constants its proof uses) is reported with the audit. Every run appends its selection to `ran.log`.
    const GATE: &str = r#"import json, sys, tomllib, os, time
c = tomllib.load(open("proofs/claims.toml", "rb"))
table = json.load(open("kills.json")) if os.path.exists("kills.json") else {}
uses = json.load(open("uses.json")) if os.path.exists("uses.json") else {}
def e(**f): print("TAUTEN-PROOFS " + json.dumps(f), flush=True)
if not os.path.exists("no_tools"):
    e(tool="gate-image", identity=open("tool_id").read().strip() if os.path.exists("tool_id") else "sha256:aaa")
for s in ("tools", "extract", "drift", "build"): e(stage=s, status="ok")
seen = set()
for k in c["claim"]:
    for t in k["theorems"] + ([k["witness"]] if "witness" in k else []):
        if t in seen: continue
        seen.add(t)
        e(theorem=t, status="ok")
        e(theorem=t, premises=k.get("assumes", []))
        if t in uses: e(theorem=t, uses=uses[t])
    if "witness" in k: e(theorem=k["witness"], establishes=k["assumes"])
    if "total" in k: e(total=k["total"], function=k["lean"])
e(stage="audit", status="ok")
owner = {m: k for k in c["claim"] for m in k["mutants"]}
if len(sys.argv) > 1 and sys.argv[1] == "only":
    chosen = [m for m in sys.argv[2].split(",") if m]
else:
    chosen = list(owner)
with open(LOG, "a") as log:
    log.write(",".join(sorted(chosen)) + "\n")
die = int(open("die_after").read()) if os.path.exists("die_after") else None
for i, m in enumerate(chosen):
    if die is not None and i >= die:
        time.sleep(1)  # let the host record what it was told
        os.kill(os.getppid(), 9)
        os._exit(1)
    r = table.get(m, {"status": "killed", "broken": [owner[m]["theorems"][0]]})
    extra = {k: r[k] for k in ("changed", "rebuilt") if k in r}
    e(mutant=m, status=r["status"], broken=r.get("broken", []), direct=r.get("direct", []), **extra)
e(stage="mutants", status="ok")
"#;

    /// A project: the proofs fixture with the stand-in gate as both the full
    /// and the `try` command.
    pub struct Project {
        pub root: PathBuf,
    }

    impl Project {
        pub fn new(name: &str) -> Self {
            let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("ship-{name}"));
            let _ = fs::remove_dir_all(&root);
            copy(&fixture(), &root);
            let log = root.join("ran.log");
            fs::write(
                root.join("fake_gate.py"),
                GATE.replace("LOG", &format!("{:?}", log.display().to_string())),
            )
            .expect("write gate");
            let claims = root.join("proofs/claims.toml");
            let text = fs::read_to_string(&claims).expect("read").replace(
                r#"command = ["sh", "proofs/run.sh"]"#,
                "command = [\"python3\", \"fake_gate.py\"]\ntry = [\"python3\", \"fake_gate.py\", \"only\"]",
            );
            fs::write(&claims, text).expect("write");
            let _ = fs::remove_file(root.join("proofs/claims.json"));
            Self { root }
        }

        pub fn path(&self, rel: &str) -> PathBuf {
            self.root.join(rel)
        }

        pub fn read(&self, rel: &str) -> String {
            fs::read_to_string(self.path(rel)).expect("read")
        }

        pub fn write(&self, rel: &str, text: &str) {
            let p = self.path(rel);
            if let Some(dir) = p.parent() {
                fs::create_dir_all(dir).expect("mkdir");
            }
            fs::write(p, text).expect("write");
        }

        pub fn edit(&self, rel: &str, from: &str, to: &str) {
            let text = self.read(rel);
            assert!(text.contains(from), "{rel} lacks {from:?}");
            self.write(rel, &text.replacen(from, to, 1));
        }

        pub fn tauten(&self, args: &[&str]) -> Output {
            Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
                .arg("tauten")
                .args(args)
                // `try` never records, so it has no --live.
                .args(if args.get(1) == Some(&"try") {
                    &[][..]
                } else {
                    &["--live"][..]
                })
                .arg("--manifest-path")
                .arg(self.root.join("Cargo.toml"))
                .output()
                .expect("run cargo-tauten")
        }

        /// The mutant selections of every gate run so far, then clears them.
        pub fn ran(&self) -> Vec<BTreeSet<String>> {
            let log = self.path("ran.log");
            let text = fs::read_to_string(&log).unwrap_or_default();
            let _ = fs::remove_file(&log);
            text.lines()
                .map(|l| {
                    l.split(',')
                        .filter(|m| !m.is_empty())
                        .map(str::to_owned)
                        .collect()
                })
                .collect()
        }

        pub fn record(&self) -> String {
            self.read("proofs/claims.json")
        }

        pub fn restore_record(&self, text: &str) {
            self.write("proofs/claims.json", text);
        }
    }

    /// Per claim: outcome and badge; per (claim, mutant): status and the
    /// claim's theorems it broke (#83). Raw `broken`/`direct` lists of a
    /// carried result are historical and not compared.
    pub type Projection =
        BTreeMap<String, (String, String, BTreeMap<String, (String, Vec<String>)>)>;

    pub fn project(record: &str) -> Projection {
        let v: serde_json::Value = serde_json::from_str(record).expect("record json");
        let mut out = BTreeMap::new();
        for c in v["claims"].as_array().expect("claims") {
            let theorems: BTreeSet<&str> = c["theorems"]
                .as_array()
                .map(|a| a.iter().filter_map(|t| t.as_str()).collect())
                .unwrap_or_default();
            let mut mutants = BTreeMap::new();
            for m in c["mutant_results"].as_array().into_iter().flatten() {
                let broken: Vec<String> = m["broken"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|t| t.as_str())
                    .filter(|t| theorems.contains(t))
                    .map(str::to_owned)
                    .collect();
                mutants.insert(
                    m["mutant"].as_str().unwrap_or("").to_owned(),
                    (m["status"].as_str().unwrap_or("").to_owned(), broken),
                );
            }
            out.insert(
                c["function"].as_str().unwrap_or("").to_owned(),
                (
                    c["outcome"].as_str().unwrap_or("").to_owned(),
                    c["badge"].as_str().unwrap_or("").to_owned(),
                    mutants,
                ),
            );
        }
        out
    }

    /// Run ship, then full on the same tree from the same starting record;
    /// assert they agree and return the mutants ship ran. Leaves the full
    /// run's record in place.
    pub fn ship_agrees_with_full(p: &Project) -> BTreeSet<String> {
        let start = p.record();
        p.ran();
        // #93: `--plan` first. It starts no gate and writes nothing, and the
        // mutants it lists to run are exactly the ones the real run runs.
        let planned = plan_run(p);
        if std::env::var_os("SHIP_DEBUG").is_some() {
            let out = p.tauten(&["proofs", "--level", "ship", "--plan"]);
            eprintln!("{}", String::from_utf8_lossy(&out.stdout));
        }
        assert!(p.ran().is_empty(), "--plan started the gate");
        assert_eq!(p.record(), start, "--plan wrote the record");
        let ship = p.tauten(&["proofs", "--level", "ship"]);
        let ship_err = String::from_utf8_lossy(&ship.stderr).into_owned();
        assert!(
            ship_err.contains("ship level:"),
            "ship did not plan: {ship_err}"
        );
        let ran = p.ran();
        assert_eq!(ran.len(), 1, "one gate run: {ran:?}");
        assert_eq!(
            planned,
            ran.first().cloned().unwrap_or_default(),
            "--plan and the real ship run disagree\n{ship_err}"
        );
        let shipped = project(&p.record());
        p.restore_record(&start);
        p.tauten(&["proofs"]);
        p.ran();
        let full = project(&p.record());
        assert_eq!(shipped, full, "ship and full disagree\n{ship_err}");
        ran.into_iter().next().unwrap_or_default()
    }

    /// The mutants `proofs --level ship --plan` lists to run (its `  run`
    /// lines); the plan must have succeeded.
    fn plan_run(p: &Project) -> BTreeSet<String> {
        let out = p.tauten(&["proofs", "--level", "ship", "--plan"]);
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(out.status.code(), Some(0), "{text}{:?}", out.stderr);
        plan_lines(&text, "run")
    }

    fn plan_lines(text: &str, verb: &str) -> BTreeSet<String> {
        let prefix = format!("  {verb} ");
        text.lines()
            .filter_map(|l| l.strip_prefix(prefix.as_str()))
            .filter_map(|l| l.split_whitespace().next())
            .map(str::to_owned)
            .collect()
    }

    fn set(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|s| (*s).to_owned()).collect()
    }

    const ALL: [&str; 7] = [
        "drops-value",
        "guard-dropped",
        "pushes-twice",
        "quadruple",
        "second-value",
        "skip-two",
        "stored-wins",
    ];

    /// Kill the host (cargo-tauten itself) after the gate's first `k` mutant
    /// events (`die_after`).
    fn interrupt(p: &Project, k: usize) {
        p.write("die_after", &k.to_string());
        let out = p.tauten(&["proofs"]);
        assert!(out.status.code().is_none(), "was not killed: {out:?}");
        let _ = fs::remove_file(p.path("die_after"));
    }

    /// #98: a run killed after k mutant events loses no finished
    /// calibration; the next run at the same inputs runs the rest, and its
    /// record equals an uninterrupted run's.
    #[test]
    fn an_interrupted_run_is_resumed_at_the_same_bindings() {
        let whole = Project::new("resume-whole");
        whole.tauten(&["proofs"]);
        whole.ran();

        let p = Project::new("resume");
        interrupt(&p, 2);
        assert_eq!(p.ran(), vec![set(&ALL)]);
        assert!(
            !p.path("proofs/claims.json").exists(),
            "a partial run was recorded"
        );
        let out = p.tauten(&["proofs"]);
        assert!(out.status.success(), "{out:?}");
        let ran = p.ran();
        assert_eq!(ran.len(), 1, "{ran:?}");
        assert_eq!(ran[0].len(), 5, "only the unfinished mutants: {ran:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("resuming an interrupted run"),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(project(&p.record()), project(&whole.record()));
        assert!(
            !p.path("target/tauten-proofs-partial.json").exists(),
            "the side file outlives the completed run"
        );
        // Nothing left to resume: the next run is a full one.
        p.tauten(&["proofs"]);
        assert_eq!(p.ran(), vec![set(&ALL)]);
    }

    /// #98: with a bound input changed between the runs, nothing it binds
    /// is reused: a toolchain change (bound by every claim) redoes all, a
    /// function change redoes at least that claim's mutant.
    #[test]
    fn an_interrupted_run_is_not_resumed_when_an_input_changed() {
        let p = Project::new("resume-toolchain");
        interrupt(&p, 2);
        p.ran();
        let text = p.read("proofs/lean-toolchain");
        p.write("proofs/lean-toolchain", &format!("{text}\n# bumped\n"));
        let out = p.tauten(&["proofs"]);
        assert!(out.status.code().is_some(), "{out:?}");
        assert_eq!(p.ran(), vec![set(&ALL)]);

        let p = Project::new("resume-function");
        interrupt(&p, 3);
        p.ran();
        p.edit(
            "proofs/Extracted/SubKernel.lean",
            "then ok 0#u32",
            "then ok 1#u32",
        );
        let out = p.tauten(&["proofs"]);
        assert!(out.status.code().is_some(), "{out:?}");
        let ran = p.ran();
        assert!(
            ran.iter().all(|r| r.contains("second-value")),
            "the changed claim's mutant was reused: {ran:?}"
        );
    }

    #[test]
    fn harness_records_full_then_reuses_everything_unchanged() {
        let p = Project::new("unchanged");
        let first = p.tauten(&["proofs"]);
        assert!(first.status.code().is_some(), "{first:?}");
        assert_eq!(p.ran(), vec![set(&ALL)]);
        assert_eq!(ship_agrees_with_full(&p), set(&[]));
    }

    /// One proof file per claim, so each claim's proof files mention only
    /// its own function (the fixture keeps every theorem in one file, which
    /// mentions them all).
    fn split_proofs(p: &Project) {
        fs::remove_file(p.path("proofs/Proofs/SubKernel.lean")).expect("rm");
        for (file, theorem, function) in [
            ("Add", "add_capped_spec", "add_capped"),
            ("First", "first_or_zero_spec", "first_or_zero"),
            ("Double", "double_spec", "double"),
            ("Latest", "latest_is_later_reading", "latest"),
        ] {
            p.write(
                &format!("proofs/Proofs/{file}.lean"),
                &format!(
                    "import Extracted.SubKernel\nimport Proofs.TautenAssumption\nopen sub_kernel\nnamespace Proofs.SubKernel\ntheorem {theorem} : {function} = {function} := by\n  unfold {function}\n  rfl\nend Proofs.SubKernel\n"
                ),
            );
        }
        p.write(
            "proofs/Proofs/Witness.lean",
            "namespace Proofs.SubKernel\ntheorem constant_counter_is_monotone : True := trivial\nend Proofs.SubKernel\n",
        );
    }

    /// Record a full run, with the proofs split per claim.
    fn recorded(name: &str) -> Project {
        let p = Project::new(name);
        split_proofs(&p);
        p.tauten(&["proofs"]);
        p.ran();
        p
    }

    #[test]
    fn harness_reruns_only_the_claim_whose_extracted_function_changed() {
        let p = recorded("one-changed");
        p.edit(
            "proofs/Extracted/SubKernel.lean",
            "then ok 0#u32",
            "then ok 1#u32",
        );
        assert_eq!(ship_agrees_with_full(&p), set(&["second-value"]));
    }

    /// The translation split in two files: `add_capped` in one calls a
    /// helper declared in the other.
    fn split_translation(p: &Project) {
        let text = p.read("proofs/Extracted/SubKernel.lean");
        let (head, _) = text.split_once("namespace sub_kernel").expect("namespace");
        p.write(
            "proofs/Extracted/SubKernel.lean",
            &text.replace(
                "  if a > i\n",
                "  let c ← sub_kernel.helpers.cap i\n  if a > c\n",
            ),
        );
        p.write(
            "proofs/Extracted/SubKernel/Helpers.lean",
            &format!(
                "{head}namespace sub_kernel\n\ndef helpers.cap (x : Std.U32) : Result Std.U32 := do\n  ok x\n\nend sub_kernel\n"
            ),
        );
    }

    /// #79: a claim's inputs follow its function into every extracted file.
    #[test]
    fn a_callee_in_another_extracted_file_is_an_input() {
        let p = Project::new("cross-file");
        split_proofs(&p);
        split_translation(&p);
        p.tauten(&["proofs"]);
        p.ran();
        p.edit(
            "proofs/Extracted/SubKernel/Helpers.lean",
            "  ok x\n",
            "  ok (x - 1#u32)\n",
        );
        assert_eq!(ship_agrees_with_full(&p), set(&["guard-dropped"]));
    }

    fn inputs_of(p: &Project) -> serde_json::Value {
        let v: serde_json::Value = serde_json::from_str(&p.record()).expect("json");
        v["claims"]
            .as_array()
            .expect("claims")
            .iter()
            .map(|c| {
                (
                    c["function"].as_str().unwrap_or("").to_owned(),
                    c["inputs"].clone(),
                )
            })
            .collect::<serde_json::Map<_, _>>()
            .into()
    }

    /// #79: the same declaration kept in two files (a retained single-file
    /// translation next to a split one) is one input, fingerprinted as in
    /// one file; a differing copy is bound too.
    #[test]
    fn a_duplicated_declaration_is_one_input() {
        let p = recorded("duplicate");
        let single = inputs_of(&p);
        let text = p.read("proofs/Extracted/SubKernel.lean");
        p.write("proofs/Extracted/Aeneas/SubKernel.lean", &text);
        p.tauten(&["proofs"]);
        assert_eq!(inputs_of(&p), single, "identical copies change nothing");
        p.ran();
        p.write(
            "proofs/Extracted/Aeneas/SubKernel.lean",
            &text.replace("a * 2#u32", "a * 2#u32 + 0#u32"),
        );
        assert_eq!(ship_agrees_with_full(&p), set(&["quadruple"]));
    }

    fn drop_mutant_entry(p: &Project, name: &str) {
        let text = p.read("proofs/claims.toml");
        let at = text
            .find(&format!("[[mutant]]\nname = \"{name}\""))
            .expect("entry");
        let end = text[at + 1..]
            .find("[[mutant]]")
            .map_or(text.len(), |n| at + 1 + n);
        p.write(
            "proofs/claims.toml",
            &format!("{}{}", &text[..at], &text[end..]),
        );
    }

    /// #80: a mutant whose definition is in neither `[[mutant]]` nor
    /// `proofs/mutants.py` is run on every ship-level run.
    #[test]
    fn a_mutant_with_no_known_definition_is_never_reused() {
        let p = Project::new("unknown-mutant");
        split_proofs(&p);
        drop_mutant_entry(&p, "stored-wins");
        p.tauten(&["proofs"]);
        p.ran();
        assert!(
            !p.record().contains("unbound:"),
            "unbound inputs are never recorded"
        );
        let ship = p.tauten(&["proofs", "--level", "ship"]);
        let err = String::from_utf8_lossy(&ship.stderr);
        assert!(err.contains("unbound:mutant:stored-wins"), "{err}");
        assert_eq!(p.ran(), vec![set(&["stored-wins"])]);
        assert_eq!(ship_agrees_with_full(&p), set(&["stored-wins"]));
    }

    const MUTANTS_PY: &str = r#"from dataclasses import dataclass

@dataclass(frozen=True)
class Mutant:
    name: str
    fails: tuple

T = "Proofs.SubKernel."
LATEST = (T + "latest_is_later_reading",)

MUTANTS = (
    # latest: the stored value always wins
    Mutant("stored-wins", "sub-kernel/src/lib.rs",
           "if seen >= stored { seen } else { stored }", "stored",
           LATEST),
    Mutant("other", "sub-kernel/src/lib.rs", "a * 3", "a * 9", ()),
)

def main():
    print("Mutant(\"fake\", in a string)")
"#;

    /// #80: a `proofs/mutants.py` entry is bound with everything outside
    /// the entries (constants it uses, the runner); another entry, a
    /// comment or a new entry is not part of it.
    #[test]
    fn a_python_mutant_is_bound_with_the_constants_it_uses() {
        let p = Project::new("python-mutant");
        split_proofs(&p);
        drop_mutant_entry(&p, "stored-wins");
        p.write("proofs/mutants.py", MUTANTS_PY);
        p.tauten(&["proofs"]);
        p.ran();
        p.edit("proofs/mutants.py", "\"a * 9\"", "\"a * 8\"");
        p.edit(
            "proofs/mutants.py",
            "    # latest:",
            "    # new comment\n    # latest:",
        );
        p.edit(
            "proofs/mutants.py",
            "\n)\n\ndef",
            "\n    Mutant(\"added\", \"x.rs\", \"a\", \"b\", ()),\n)\n\ndef",
        );
        assert_eq!(ship_agrees_with_full(&p), set(&[]));
        p.edit("proofs/mutants.py", "LATEST = (T", "LATEST = (T + \"x\", T");
        assert_eq!(ship_agrees_with_full(&p), set(&["stored-wins"]));
    }

    fn set_direct(p: &Project, name: &str, direct: &str) {
        p.edit(
            "proofs/claims.toml",
            &format!("[[mutant]]\nname = \"{name}\"\n"),
            &format!("[[mutant]]\nname = \"{name}\"\ndirect = [{direct}]\n"),
        );
    }

    fn kills(p: &Project, json: &str) {
        p.write("kills.json", json);
    }

    /// Gap A: a mutant with an exact `direct` set is killed only if no other
    /// declaration fails directly, so an edit to any Lean file of the
    /// project, even one no claim of it mentions, re-runs it; a mutant
    /// without `direct` is not affected.
    #[test]
    fn an_exact_mutant_is_bound_to_every_lean_file() {
        let p = Project::new("exact");
        split_proofs(&p);
        set_direct(&p, "guard-dropped", "\"Proofs.SubKernel.add_capped_spec\"");
        kills(
            &p,
            r#"{"guard-dropped": {"status": "killed", "broken": ["Proofs.SubKernel.add_capped_spec"], "direct": ["Proofs.SubKernel.add_capped_spec"]}}"#,
        );
        p.tauten(&["proofs"]);
        p.ran();
        // A new theorem elsewhere also fails directly under the mutant.
        p.write(
            "proofs/Proofs/Elsewhere.lean",
            "namespace Proofs.Elsewhere\ntheorem other : True := trivial\nend Proofs.Elsewhere\n",
        );
        kills(
            &p,
            r#"{"guard-dropped": {"status": "killed", "broken": ["Proofs.SubKernel.add_capped_spec", "Proofs.Elsewhere.other"], "direct": ["Proofs.SubKernel.add_capped_spec", "Proofs.Elsewhere.other"]}}"#,
        );
        assert_eq!(ship_agrees_with_full(&p), set(&["guard-dropped"]));
    }

    /// Gap B: a theorem may unfold any extracted declaration its file
    /// mentions, not only those its function reaches.
    #[test]
    fn a_declaration_a_proof_file_mentions_is_an_input() {
        let p = Project::new("mentioned");
        split_proofs(&p);
        p.edit("proofs/Proofs/Latest.lean", "  rfl\n", "  simp [triple]\n");
        p.tauten(&["proofs"]);
        p.ran();
        p.edit(
            "proofs/Extracted/SubKernel.lean",
            "a * 3#u32",
            "a * 3#u32 + 0#u32",
        );
        assert_eq!(ship_agrees_with_full(&p), set(&["stored-wins"]));
    }

    /// #79: a claim whose function names no extracted declaration, or a
    /// translation with nested namespaces, is never reused.
    #[test]
    fn incomplete_binding_is_never_reused() {
        let p = recorded("unresolved");
        p.edit(
            "proofs/claims.toml",
            "lean = \"sub_kernel.double\"",
            "lean = \"sub_kernel.doubled\"",
        );
        p.tauten(&["proofs"]);
        p.ran();
        assert_eq!(ship_agrees_with_full(&p), set(&["quadruple"]));

        let p = recorded("nested");
        p.edit(
            "proofs/Extracted/SubKernel.lean",
            "def triple",
            "namespace inner\ndef t := 0\nend inner\ndef triple",
        );
        p.tauten(&["proofs"]);
        p.ran();
        assert_eq!(ship_agrees_with_full(&p), set(&ALL));
    }

    /// #79: Lean module-system imports are followed.
    #[test]
    fn module_system_imports_are_followed() {
        let p = Project::new("public-import");
        split_proofs(&p);
        p.write(
            "proofs/Proofs/Lemma.lean",
            "theorem helper_lemma : True := trivial\n",
        );
        p.edit(
            "proofs/Proofs/First.lean",
            "import Proofs.TautenAssumption\n",
            "import Proofs.TautenAssumption\npublic import Proofs.Lemma\n",
        );
        p.tauten(&["proofs"]);
        p.ran();
        p.edit("proofs/Proofs/Lemma.lean", "trivial", "by trivial");
        assert_eq!(ship_agrees_with_full(&p), set(&["second-value"]));
    }

    // ---- #94 and #92 (0.6.0): the narrowed mention rule and the import cone ----

    /// A bare name binds a longer declaration only when its namespace is in
    /// scope; a name after a `.` is field notation and binds `N.f` when `N`
    /// is a declaration (a type), not when it is only a namespace (#124).
    #[test]
    fn a_bare_name_binds_only_in_a_namespace_in_scope() {
        let edit = |p: &Project| {
            p.edit(
                "proofs/Extracted/SubKernel/Helpers.lean",
                "  ok x\n",
                "  ok (x - 1#u32)\n",
            );
        };
        let record_as = |name: &str, mention: &str, open: &str, typed: bool| {
            let p = Project::new(name);
            split_proofs(&p);
            split_translation(&p);
            if typed {
                // `helpers` is a type, so `(e).cap` can resolve to `helpers.cap`.
                p.edit(
                    "proofs/Extracted/SubKernel/Helpers.lean",
                    "def helpers.cap",
                    "structure helpers where\n  n : Std.U32\n\ndef helpers.cap",
                );
            }
            p.edit(
                "proofs/Proofs/Latest.lean",
                "open sub_kernel\n",
                &format!("open sub_kernel\n{open}"),
            );
            p.edit(
                "proofs/Proofs/Latest.lean",
                "  rfl\n",
                &format!("  {mention}\n"),
            );
            p.tauten(&["proofs"]);
            p.ran();
            edit(&p);
            p
        };
        let record = |name: &str, mention: &str, open: &str| record_as(name, mention, open, false);
        // `cap` is `sub_kernel.helpers.cap`, but `helpers` is not open: no input.
        let p = record("scope-none", "simp [cap]", "");
        // `add_capped` calls `helpers.cap`, so its claim is stale regardless.
        assert_eq!(ship_agrees_with_full(&p), set(&["guard-dropped"]));
        // Open: `latest`'s proofs bind it.
        let p = record("scope-open", "simp [cap]", "open sub_kernel.helpers\n");
        assert_eq!(
            ship_agrees_with_full(&p),
            set(&["guard-dropped", "stored-wins"])
        );
        // Field notation through a type binds it.
        let p = record_as("scope-field", "simp [(e).cap]", "", true);
        assert_eq!(
            ship_agrees_with_full(&p),
            set(&["guard-dropped", "stored-wins"])
        );
        // Through a namespace that is no type it cannot resolve: no input.
        let p = record("scope-field-namespace", "simp [(e).cap]", "");
        assert_eq!(ship_agrees_with_full(&p), set(&["guard-dropped"]));
        // A comment and a string bind nothing, even with the namespace open.
        let p = record(
            "scope-comment",
            "simp -- cap\n  /- cap -/",
            "open sub_kernel.helpers\n",
        );
        assert_eq!(ship_agrees_with_full(&p), set(&["guard-dropped"]));
    }

    /// #94: what the audit says a proof uses is checked against what the
    /// scanner bound; a miss is reported, recorded, and the claim is never
    /// reused afterwards.
    #[test]
    fn a_declaration_a_proof_uses_that_was_not_bound_is_never_reused() {
        let p = Project::new("uses-missed");
        split_proofs(&p);
        // `triple` is not reachable from `double`, nor mentioned by its proof.
        p.write(
            "uses.json",
            r#"{"Proofs.SubKernel.double_spec": ["sub_kernel.double", "sub_kernel.triple"],
                "Proofs.SubKernel.add_capped_spec": ["sub_kernel.add_capped"]}"#,
        );
        let out = p.tauten(&["proofs"]);
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(
            err.contains("its proof uses `triple`") && err.contains("`double`"),
            "{err}"
        );
        assert!(
            !err.contains("its proof uses `add_capped`"),
            "a bound declaration is no miss\n{err}"
        );
        assert!(
            p.record().contains("unbound:uses:triple"),
            "the miss is recorded"
        );
        p.ran();
        let ship = p.tauten(&["proofs", "--level", "ship"]);
        let err = String::from_utf8_lossy(&ship.stderr).into_owned();
        assert!(
            err.contains("1 of") || err.contains("re-calibrated"),
            "{err}"
        );
        assert_eq!(p.ran(), vec![set(&["quadruple"])]);
        let plan = p.tauten(&["proofs", "--level", "ship", "--plan"]);
        let text = String::from_utf8_lossy(&plan.stdout).into_owned();
        assert!(text.contains("unbound:uses:triple"), "{text}");
        // Fixing the binding (the proof now mentions it) makes the claim reusable.
        p.edit("proofs/Proofs/Double.lean", "  rfl\n", "  simp [triple]\n");
        p.tauten(&["proofs"]);
        p.ran();
        assert!(!p.record().contains("unbound:uses"), "{}", p.record());
        assert_eq!(ship_agrees_with_full(&p), set(&[]));
    }

    /// #94: the `USES` report of the stock audit, printed by the real Lean
    /// toolchain (Lean 4.35.0, Aeneas c5eb4a2, in the proofs image) for this
    /// fixture's theorems, is fully bound by the scanner. It includes
    /// auxiliary constants (`_proof_1`, `match_1`) and one theorem that uses
    /// another function's auxiliary proof.
    #[test]
    fn the_real_audit_report_of_the_fixture_is_fully_bound() {
        let p = Project::new("real-uses");
        p.write(
            "uses.json",
            r#"{
 "Proofs.SubKernel.add_capped_spec": [
  "sub_kernel.add_capped"
 ],
 "Proofs.SubKernel.append_deref_spec": [
  "sub_kernel.append_deref"
 ],
 "Proofs.SubKernel.bump_all_spec": [
  "sub_kernel.bump_all",
  "sub_kernel.bump_all._proof_1"
 ],
 "Proofs.SubKernel.constant_counter_is_monotone": [],
 "Proofs.SubKernel.copy_all_loop_total": [
  "sub_kernel.copy_all_loop",
  "sub_kernel.copy_all_loop.body",
  "sub_kernel.copy_all_loop.body._proof_1",
  "sub_kernel.copy_all_loop.match_1"
 ],
 "Proofs.SubKernel.copy_all_total": [
  "sub_kernel.copy_all",
  "sub_kernel.copy_all_loop",
  "sub_kernel.copy_all_loop.body",
  "sub_kernel.copy_all_loop.body._proof_1",
  "sub_kernel.copy_all_loop.match_1",
  "sub_kernel.first_or_zero._proof_1"
 ],
 "Proofs.SubKernel.double_spec": [
  "sub_kernel.double",
  "sub_kernel.double._proof_1"
 ],
 "Proofs.SubKernel.first_or_zero_spec": [
  "sub_kernel.first_or_zero",
  "sub_kernel.first_or_zero._proof_1",
  "sub_kernel.first_or_zero._proof_2"
 ],
 "Proofs.SubKernel.latest_is_later_reading": [
  "sub_kernel.latest"
 ]
}"#,
        );
        let out = p.tauten(&["proofs"]);
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(!err.contains("its proof uses"), "{err}");
        assert!(!p.record().contains("unbound:uses"), "{}", p.record());
        // The same report, with a declaration of another function added,
        // is a miss.
        p.write(
            "uses.json",
            r#"{"Proofs.SubKernel.latest_is_later_reading": ["sub_kernel.latest", "sub_kernel.triple"]}"#,
        );
        // No proof of the fixture mentions `triple`, and no claim reaches it.
        let out = p.tauten(&["proofs"]);
        assert!(String::from_utf8_lossy(&out.stderr).contains("its proof uses `triple`"));
    }

    /// An exact-mutant project: the proofs split per claim, the translation
    /// as one file, `guard-dropped` exact, and a gate that reports the file
    /// it changed (`Extracted/SubKernel.lean`), which `Add`, `First`,
    /// `Double` and `Latest` import; `Witness` imports nothing.
    fn cone_project(name: &str, roots: bool) -> Project {
        let p = Project::new(name);
        split_proofs(&p);
        p.write(
            "proofs/Proofs.lean",
            "import Proofs.TautenAlloc\nimport Proofs.TautenAssumption\nimport Proofs.TautenTotal\nimport Proofs.Add\nimport Proofs.First\nimport Proofs.Double\nimport Proofs.Latest\nimport Proofs.Witness\n",
        );
        if roots {
            p.edit(
                "proofs/claims.toml",
                "crates = [\"sub-kernel\"]\n",
                "crates = [\"sub-kernel\"]\nmutant_roots = [\"Proofs.lean\"]\n",
            );
        }
        set_direct(&p, "guard-dropped", "\"Proofs.SubKernel.add_capped_spec\"");
        kills(
            &p,
            r#"{"guard-dropped": {"status": "killed", "broken": ["Proofs.SubKernel.add_capped_spec"], "direct": ["Proofs.SubKernel.add_capped_spec"], "changed": ["Extracted/SubKernel.lean"]}}"#,
        );
        p.tauten(&["proofs"]);
        p.ran();
        p
    }

    /// #92: a proof file that does not import what the mutant changed is
    /// outside its cone; one that does is inside it.
    #[test]
    fn an_exact_mutant_is_bound_to_its_import_cone() {
        let p = cone_project("cone", true);
        let v: serde_json::Value = serde_json::from_str(&p.record()).expect("json");
        let changed = &v["claims"][0]["mutant_results"][0]["changed"];
        assert_eq!(changed, &serde_json::json!(["Extracted/SubKernel.lean"]));
        // `Witness` imports nothing: only its own claim re-runs.
        p.edit("proofs/Proofs/Witness.lean", "trivial", "by trivial");
        assert_eq!(ship_agrees_with_full(&p), set(&["stored-wins"]));
        // `Double` imports the changed file: the exact mutant re-runs too.
        p.edit("proofs/Proofs/Double.lean", "  rfl\n", "  simp\n");
        assert_eq!(
            ship_agrees_with_full(&p),
            set(&["guard-dropped", "quadruple"])
        );
    }

    /// #92: a new proof file is outside the cone until it imports a changed
    /// file.
    #[test]
    fn a_proof_file_that_newly_imports_a_changed_file_enters_the_cone() {
        let p = cone_project("cone-new", true);
        p.write(
            "proofs/Proofs/Elsewhere.lean",
            "namespace Proofs.Elsewhere\ntheorem other : True := trivial\nend Proofs.Elsewhere\n",
        );
        p.edit(
            "proofs/Proofs.lean",
            "import Proofs.Witness\n",
            "import Proofs.Witness\nimport Proofs.Elsewhere\n",
        );
        assert_eq!(ship_agrees_with_full(&p), set(&[]));
        p.write(
            "proofs/Proofs/Elsewhere.lean",
            "import Extracted.SubKernel\nnamespace Proofs.Elsewhere\ntheorem other : True := trivial\nend Proofs.Elsewhere\n",
        );
        kills(
            &p,
            r#"{"guard-dropped": {"status": "killed", "broken": ["Proofs.SubKernel.add_capped_spec"], "direct": ["Proofs.SubKernel.add_capped_spec", "Proofs.Elsewhere.other"], "changed": ["Extracted/SubKernel.lean"]}}"#,
        );
        assert_eq!(ship_agrees_with_full(&p), set(&["guard-dropped"]));
    }

    /// #92: the audit file imports every proof module; with `mutant_roots`
    /// it is not built by the mutant stage, without it it joins every cone.
    #[test]
    fn mutant_roots_keep_the_audit_file_out_of_the_cone() {
        let with = cone_project("cone-roots", true);
        with.edit(
            "proofs/Audit.lean",
            "import Lean\n",
            "import Lean\n-- edited\n",
        );
        assert_eq!(ship_agrees_with_full(&with), set(&[]));
        let without = cone_project("cone-no-roots", false);
        without.edit(
            "proofs/Audit.lean",
            "import Lean\n",
            "import Lean\n-- edited\n",
        );
        assert_eq!(ship_agrees_with_full(&without), set(&["guard-dropped"]));
    }

    /// #92: an import that resolves to neither a project file nor a package,
    /// and a changed file that is gone, keep the every-file binding.
    #[test]
    fn a_cone_that_cannot_be_shown_falls_back_to_every_file() {
        let p = cone_project("cone-unresolved", true);
        p.edit(
            "proofs/Proofs/Witness.lean",
            "namespace Proofs.SubKernel\n",
            "import Nowhere.Else\nnamespace Proofs.SubKernel\n",
        );
        p.tauten(&["proofs"]);
        p.ran();
        p.edit("proofs/Proofs/Witness.lean", "trivial", "by trivial");
        assert_eq!(
            ship_agrees_with_full(&p),
            set(&["guard-dropped", "stored-wins"])
        );
        let p = cone_project("cone-gone", true);
        kills(
            &p,
            r#"{"guard-dropped": {"status": "killed", "broken": ["Proofs.SubKernel.add_capped_spec"], "direct": ["Proofs.SubKernel.add_capped_spec"], "changed": ["Extracted/Gone.lean"]}}"#,
        );
        p.tauten(&["proofs"]);
        p.ran();
        p.edit("proofs/Proofs/Witness.lean", "trivial", "by trivial");
        assert_eq!(
            ship_agrees_with_full(&p),
            set(&["guard-dropped", "stored-wins"])
        );
    }

    /// #92: the gate's report of what it rebuilt is a control: a file
    /// outside the cone (holding more than imports) is a warning, and the
    /// mutant is never reused.
    #[test]
    fn a_rebuilt_file_outside_the_cone_makes_the_mutant_unreusable() {
        let p = cone_project("cone-rebuilt", true);
        // Inside the cone, and an aggregator that only imports: fine.
        kills(
            &p,
            r#"{"guard-dropped": {"status": "killed", "broken": ["Proofs.SubKernel.add_capped_spec"], "direct": ["Proofs.SubKernel.add_capped_spec"], "changed": ["Extracted/SubKernel.lean"], "rebuilt": ["Extracted/SubKernel.lean", "Proofs/Add.lean", "Proofs.lean"]}}"#,
        );
        let out = p.tauten(&["proofs"]);
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(!err.contains("outside its import cone"), "{err}");
        p.ran();
        kills(
            &p,
            r#"{"guard-dropped": {"status": "killed", "broken": ["Proofs.SubKernel.add_capped_spec"], "direct": ["Proofs.SubKernel.add_capped_spec"], "changed": ["Extracted/SubKernel.lean"], "rebuilt": ["Extracted/SubKernel.lean", "Proofs/Witness.lean"]}}"#,
        );
        let out = p.tauten(&["proofs"]);
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(
            err.contains("mutant `guard-dropped` rebuilt 1 file(s) outside its import cone")
                && err.contains("Proofs/Witness.lean"),
            "{err}"
        );
        p.ran();
        // Never reused: it runs again on an unchanged tree.
        p.tauten(&["proofs", "--level", "ship"]);
        assert_eq!(p.ran(), vec![set(&["guard-dropped"])]);
        assert_eq!(ship_agrees_with_full(&p), set(&["guard-dropped"]));
    }

    /// #92: a mutant that neither `claims.toml` nor `mutants.py` defines is
    /// bound to the files under `[gate] mutants`, when the key is set.
    #[test]
    fn a_custom_mutant_is_bound_to_the_files_under_the_mutants_key() {
        let p = Project::new("custom-mutants");
        split_proofs(&p);
        drop_mutant_entry(&p, "stored-wins");
        p.edit(
            "proofs/claims.toml",
            "crates = [\"sub-kernel\"]\n",
            "crates = [\"sub-kernel\"]\nmutants = [\"custom\"]\n",
        );
        p.write("custom/stored_wins.txt", "stored wins: a\n");
        p.tauten(&["proofs"]);
        p.ran();
        assert_eq!(ship_agrees_with_full(&p), set(&[]));
        p.write("custom/stored_wins.txt", "stored wins: b\n");
        assert_eq!(ship_agrees_with_full(&p), set(&["stored-wins"]));
        // A file that is not there binds nothing: unbound again.
        let q = Project::new("custom-mutants-missing");
        split_proofs(&q);
        drop_mutant_entry(&q, "stored-wins");
        q.edit(
            "proofs/claims.toml",
            "crates = [\"sub-kernel\"]\n",
            "crates = [\"sub-kernel\"]\nmutants = [\"custom\"]\n",
        );
        q.tauten(&["proofs"]);
        q.ran();
        let ship = q.tauten(&["proofs", "--level", "ship"]);
        let err = String::from_utf8_lossy(&ship.stderr);
        assert!(err.contains("unbound:mutant:stored-wins"), "{err}");
    }

    /// #77: a result that could not be recorded is refused before the gate
    /// starts, with the record untouched; a run that records nothing warns.
    #[test]
    fn a_known_weakening_is_refused_before_the_gate_runs() {
        let p = recorded("weakened");
        let before = p.record();
        p.edit(
            "proofs/claims.toml",
            r#"mutants = ["guard-dropped"]"#,
            r#"mutants = ["guard-weakened"]"#,
        );
        for level in ["full", "ship"] {
            let out = p.tauten(&["proofs", "--level", level]);
            let err = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(1), "{level}: {err}");
            assert!(
                err.contains("TAU-R002") && err.contains("not running the gate"),
                "{err}"
            );
            assert!(p.ran().is_empty(), "{level}: the gate ran");
            assert_eq!(p.record(), before);
        }
        let dry = p.tauten(&["proofs", "--no-write"]);
        assert!(String::from_utf8_lossy(&dry.stderr).contains("could not be recorded"));
        assert_eq!(p.ran().len(), 1, "--no-write still runs the gate");
        assert_eq!(p.record(), before);
        // Amended, it runs and records.
        let text = p.read("proofs/claims.toml");
        p.write(
            "proofs/claims.toml",
            &format!("{text}\n[[amend]]\nfile = \"sub-kernel/src/lib.rs\"\nfunction = \"add_capped\"\nkind = \"mutant\"\nname = \"guard-dropped\"\nreason = \"replaced\"\n"),
        );
        p.tauten(&["proofs"]);
        assert_eq!(p.ran().len(), 1);
        assert_ne!(p.record(), before);
    }

    /// #93: the plan names the stale claim and the first input that moved,
    /// lists reused and run mutants, and starts and writes nothing.
    #[test]
    fn plan_reports_the_stale_claim_and_what_moved() {
        let p = recorded("plan-report");
        p.edit(
            "proofs/Extracted/SubKernel.lean",
            "then ok 0#u32",
            "then ok 1#u32",
        );
        let before = p.record();
        let out = p.tauten(&["proofs", "--level", "ship", "--plan"]);
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(out.status.code(), Some(0), "{text}");
        assert!(text.contains("1 stale, 6 fresh"), "{text}");
        assert!(
            text.contains("  stale  ") && text.contains("input `"),
            "{text}"
        );
        assert_eq!(plan_lines(&text, "run"), set(&["second-value"]), "{text}");
        assert_eq!(
            plan_lines(&text, "reuse"),
            set(&[
                "drops-value",
                "guard-dropped",
                "pushes-twice",
                "quadruple",
                "skip-two",
                "stored-wins"
            ]),
            "{text}"
        );
        assert!(text.contains("refusals: none"), "{text}");
        assert!(p.ran().is_empty(), "the gate ran");
        assert_eq!(p.record(), before);
    }

    /// #93: a run that would be refused before the gate is a plan with exit
    /// 1; a missing record is a plan of the full gate; a bad flag mix is 2.
    #[test]
    fn plan_reports_refusals_and_the_full_gate_fallback() {
        let p = recorded("plan-refused");
        let before = p.record();
        p.edit(
            "proofs/claims.toml",
            r#"mutants = ["guard-dropped"]"#,
            r#"mutants = ["guard-weakened"]"#,
        );
        let out = p.tauten(&["proofs", "--level", "ship", "--plan"]);
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(out.status.code(), Some(1), "{text}");
        assert!(text.contains("a real run would be refused"), "{text}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("TAU-R002"));
        assert!(p.ran().is_empty());
        assert_eq!(p.record(), before);

        let bare = Project::new("plan-norecord");
        let out = bare.tauten(&["proofs", "--level", "ship", "--plan"]);
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(out.status.code(), Some(0), "{text}");
        assert!(text.contains("would run the full gate"), "{text}");
        assert_eq!(plan_lines(&text, "run"), set(&ALL), "{text}");
        assert!(bare.ran().is_empty());

        let wrong = bare.tauten(&["proofs", "--plan"]);
        assert_eq!(wrong.status.code(), Some(2));
    }

    /// #77: a pending merge record is replaced only by a gate on a snapshot
    /// of the merge commit: on the live tree that is known before the run.
    #[test]
    fn a_pending_record_is_not_replaced_from_the_live_tree() {
        let p = recorded("pending");
        let pending =
            r#"{"version": 2, "state": "pending-merge", "parents": ["a", "b"], "registry": []}"#;
        p.restore_record(pending);
        let out = p.tauten(&["proofs"]);
        assert_eq!(out.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&out.stderr).contains("snapshot of the merge commit"));
        assert!(p.ran().is_empty(), "the gate ran");
        assert_eq!(p.record(), pending);
    }

    /// #81: every `[[mutant]]` site is checked before the gate starts, at
    /// every level, also for a mutant whose kill ship would reuse.
    #[test]
    fn a_vanished_mutant_site_is_refused_before_the_gate_runs() {
        let p = recorded("site");
        let before = p.record();
        // A comment-only edit: the claim's inputs are unchanged, so ship
        // would reuse `guard-dropped`'s kill, but its site is gone.
        p.edit(
            "sub-kernel/src/lib.rs",
            "if a > u32::MAX - b { u32::MAX } else { a + b }",
            "if a > u32::MAX - b { u32::MAX } else { b + a }",
        );
        for args in [
            &["proofs"][..],
            &["proofs", "--level", "ship"],
            &["proofs", "try", "--mutants", "quadruple"],
        ] {
            let out = p.tauten(args);
            let err = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(1), "{args:?}: {err}");
            assert!(
                err.contains("mutant `guard-dropped`: its `before` text occurs 0 times"),
                "{err}"
            );
            assert!(p.ran().is_empty(), "{args:?}: the gate ran");
            assert_eq!(p.record(), before);
        }
    }

    /// #81: a gate may refuse before any proof stage with a `preflight`
    /// stage (custom gates defining their own mutants); the record is kept.
    #[test]
    fn a_gate_preflight_refusal_keeps_the_record() {
        let p = recorded("gate-preflight");
        let before = p.record();
        p.edit(
            "fake_gate.py",
            "def e(**f): print(\"TAUTEN-PROOFS \" + json.dumps(f), flush=True)\n",
            "def e(**f): print(\"TAUTEN-PROOFS \" + json.dumps(f), flush=True)\ne(stage=\"preflight\", status=\"fail\", detail=\"site of m gone\"); sys.exit(2)\n",
        );
        let out = p.tauten(&["proofs"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{err}");
        assert!(
            err.contains("refused before any proof stage: site of m gone"),
            "{err}"
        );
        assert_eq!(p.record(), before);
    }

    /// #81: the template gate's own preflight, without any tool.
    #[test]
    fn the_template_gate_preflights_without_tools() {
        let p = Project::new("template-preflight");
        let gate = Path::new(env!("CARGO_MANIFEST_DIR")).join("templates/proofs/gate.py");
        fs::copy(&gate, p.path("proofs/gate.py")).expect("copy");
        let run = || {
            Command::new("python3")
                .args(["proofs/gate.py", "--preflight"])
                .current_dir(&p.root)
                .output()
                .expect("python3")
        };
        let ok = run();
        assert_eq!(
            ok.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&ok.stderr)
        );
        p.edit("sub-kernel/src/lib.rs", "values[0]", "values[0 + 0]");
        let bad = run();
        assert_eq!(bad.status.code(), Some(2));
        let out = String::from_utf8_lossy(&bad.stdout);
        assert!(
            out.contains("\"stage\": \"preflight\"") && out.contains("second-value"),
            "{out}"
        );
    }

    fn subsumed(p: &Project) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
            .args(["tauten", "check", "--manifest-path"])
            .arg(p.root.join("Cargo.toml"))
            .output()
            .expect("check");
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        text.lines()
            .find(|l| l.contains("subsumed by proofs"))
            .unwrap_or("none subsumed")
            .trim()
            .to_owned()
    }

    /// #75: an inert `[workspace.package].version` bump (the kernel crate
    /// inherits it) keeps check's subsumptions and ship's kills; a changed
    /// tool pin is material and re-runs what full would.
    #[test]
    fn an_inert_version_bump_keeps_every_kill() {
        let p = recorded("version");
        let credit = subsumed(&p);
        assert!(credit.contains("subsumed by proofs"), "{credit}");
        p.edit("Cargo.toml", "version = \"0.0.0\"", "version = \"0.0.1\"");
        assert_eq!(subsumed(&p), credit, "check keeps the same subsumptions");
        assert_eq!(ship_agrees_with_full(&p), set(&[]), "ship re-runs nothing");

        let pin = p.read("proofs/lean-toolchain");
        p.write(
            "proofs/lean-toolchain",
            &format!("{}-changed\n", pin.trim()),
        );
        assert_eq!(
            ship_agrees_with_full(&p),
            set(&ALL),
            "a tool pin is material"
        );
    }

    /// Every claim's recorded inputs on the unchanged fixture, pinned: a
    /// change here recalibrates every adopter once, so it must be deliberate
    /// (`TAUTEN_BLESS=1` rewrites the golden file).
    #[test]
    fn inputs_are_pinned() {
        let p = Project::new("golden");
        p.tauten(&["proofs"]);
        let v: serde_json::Value = serde_json::from_str(&p.record()).expect("json");
        let mut got = BTreeMap::new();
        for c in v["claims"].as_array().expect("claims") {
            got.insert(
                c["function"].as_str().unwrap_or("").to_owned(),
                c["inputs"].clone(),
            );
        }
        let got = serde_json::to_string_pretty(&got).expect("json") + "\n";
        let golden = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/golden/ship-inputs.json");
        if std::env::var_os("TAUTEN_BLESS").is_some() {
            fs::write(&golden, &got).expect("bless");
        }
        assert_eq!(got, fs::read_to_string(&golden).unwrap_or_default());
    }

    /// `proofs --check-record` (no `--live`: it never gates).
    fn check_record(p: &Project, extra: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
            .args(["tauten", "proofs", "--check-record"])
            .args(extra)
            .arg("--manifest-path")
            .arg(p.root.join("Cargo.toml"))
            .output()
            .expect("run cargo-tauten")
    }

    fn results(record: &str) -> Vec<serde_json::Value> {
        let v: serde_json::Value = serde_json::from_str(record).expect("json");
        v["claims"]
            .as_array()
            .expect("claims")
            .iter()
            .flat_map(|c| c["mutant_results"].as_array().cloned().unwrap_or_default())
            .collect()
    }

    /// #85: a full run records version 3 with the tool, its level and
    /// every result observed; a ship run on top carries what it reuses.
    #[test]
    fn a_record_says_how_it_was_made() {
        let p = recorded("provenance");
        let v: serde_json::Value = serde_json::from_str(&p.record()).expect("json");
        assert_eq!(v["version"], 3);
        assert_eq!(v["level"], "full");
        assert_eq!(v["tool"]["name"], "cargo-tauten");
        assert!(v["tool"]["version"].as_str().is_some_and(|s| !s.is_empty()));
        let all = results(&p.record());
        assert_eq!(all.len(), ALL.len());
        assert!(all.iter().all(|r| r["source"] == "observed"), "{all:?}");

        let full = check_record(&p, &["--require-level", "full"]);
        assert_eq!(full.status.code(), Some(0), "{full:?}");

        // Nothing changed: ship reuses everything, and says so.
        let shipped = p.tauten(&["proofs", "--level", "ship"]);
        assert!(shipped.status.success(), "{shipped:?}");
        let v: serde_json::Value = serde_json::from_str(&p.record()).expect("json");
        assert_eq!(v["level"], "ship");
        let all = results(&p.record());
        assert!(all.iter().all(|r| r["source"] == "carried"), "{all:?}");
        let out = check_record(&p, &["--require-level", "full"]);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(
            text.contains("level: NOT MET") && text.contains("carried"),
            "{text}"
        );
        assert!(
            check_record(&p, &["--require-level", "ship"])
                .status
                .success()
        );
        assert!(check_record(&p, &[]).status.success());
    }

    /// A ship run that re-calibrates one claim observes its mutant and
    /// carries the rest; a full run afterwards observes everything again.
    #[test]
    fn a_ship_run_mixes_observed_and_carried_results() {
        let p = recorded("provenance-mixed");
        p.edit(
            "proofs/Extracted/SubKernel.lean",
            "then ok 0#u32",
            "then ok 1#u32",
        );
        let shipped = p.tauten(&["proofs", "--level", "ship"]);
        assert!(shipped.status.success(), "{shipped:?}");
        let all = results(&p.record());
        let observed: BTreeSet<&str> = all
            .iter()
            .filter(|r| r["source"] == "observed")
            .filter_map(|r| r["mutant"].as_str())
            .collect();
        assert_eq!(observed, BTreeSet::from(["second-value"]));
        assert_eq!(
            all.iter().filter(|r| r["source"] == "carried").count(),
            ALL.len() - 1
        );
        p.tauten(&["proofs"]);
        assert!(
            results(&p.record())
                .iter()
                .all(|r| r["source"] == "observed")
        );
    }

    /// `--check-record` is read-only: it starts no gate and leaves the
    /// record byte-identical, also when the check fails.
    #[test]
    fn check_record_starts_nothing_and_writes_nothing() {
        let p = recorded("provenance-readonly");
        p.write(
            "tripwire.py",
            "import sys\nopen('tripped', 'w').write('x')\nsys.exit(1)\n",
        );
        p.edit(
            "proofs/claims.toml",
            "command = [\"python3\", \"fake_gate.py\"]",
            "command = [\"python3\", \"tripwire.py\"]",
        );
        p.edit(
            "proofs/claims.toml",
            "try = [\"python3\", \"fake_gate.py\", \"only\"]",
            "try = [\"python3\", \"tripwire.py\"]",
        );
        let before = p.record();
        let ok = check_record(&p, &[]);
        let level = check_record(&p, &["--require-level", "full"]);
        assert!(!p.path("tripped").exists(), "the gate command was started");
        assert_eq!(p.record(), before, "the record was touched");
        // The gate section moved, so the record is stale: also not a pass.
        assert_eq!(ok.status.code(), Some(1), "{ok:?}");
        assert_eq!(level.status.code(), Some(1), "{level:?}");
    }

    /// A record that is not there, and one from before version 3.
    #[test]
    fn an_old_or_missing_record_fails_the_level_not_the_read() {
        let p = Project::new("provenance-old");
        let none = check_record(&p, &[]);
        assert_eq!(none.status.code(), Some(1), "{none:?}");
        assert!(String::from_utf8_lossy(&none.stdout).contains("does not exist"));

        p.tauten(&["proofs"]);
        // Rewrite it as version 2 would have: no provenance anywhere.
        let mut v: serde_json::Value = serde_json::from_str(&p.record()).expect("json");
        v["version"] = 2.into();
        v.as_object_mut().expect("object").remove("tool");
        v.as_object_mut().expect("object").remove("level");
        for c in v["claims"].as_array_mut().expect("claims") {
            for m in c["mutant_results"].as_array_mut().into_iter().flatten() {
                let m = m.as_object_mut().expect("result");
                m.remove("source");
                m.remove("observed_at");
            }
        }
        p.restore_record(&(serde_json::to_string_pretty(&v).expect("json") + "\n"));
        assert!(check_record(&p, &[]).status.success());
        for level in ["full", "ship"] {
            let out = check_record(&p, &["--require-level", level]);
            assert_eq!(out.status.code(), Some(1), "{level}: {out:?}");
            assert!(
                String::from_utf8_lossy(&out.stdout).contains("format version 3"),
                "{out:?}"
            );
        }
        // A version 2 record is still read by a ship run; what it carries
        // has no known origin, and it is written as version 3.
        let shipped = p.tauten(&["proofs", "--level", "ship"]);
        assert!(shipped.status.success(), "{shipped:?}");
        let v: serde_json::Value = serde_json::from_str(&p.record()).expect("json");
        assert_eq!(v["version"], 3);
    }

    /// A record of a newer format is refused by name, not misread.
    #[test]
    fn a_newer_record_is_refused() {
        let p = recorded("provenance-newer");
        let text = p.record().replacen("\"version\": 3", "\"version\": 4", 1);
        p.restore_record(&text);
        let out = check_record(&p, &[]);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("newer"));
    }

    /// #91: the gate's own files are inputs of every claim. A script edit
    /// re-runs what a full run would, an unrelated file under `proofs/`
    /// that is Lean or Markdown does not.
    #[test]
    fn an_edited_gate_script_is_material() {
        let p = recorded("gate-script");
        let script = p.read("proofs/run.sh");
        p.write("proofs/run.sh", &format!("{script}\n# a new image pin\n"));
        assert_eq!(ship_agrees_with_full(&p), set(&ALL));
        assert_eq!(ship_agrees_with_full(&p), set(&[]), "recorded again");
        p.write("proofs/NOTES.md", "prose\n");
        assert_eq!(
            ship_agrees_with_full(&p),
            set(&[]),
            "Markdown is not gate code"
        );
        // The mutant definitions are bound per mutant, not as gate code.
        if p.path("proofs/mutants.py").exists() {
            p.write("proofs/mutants.py", "# unrelated\n");
            assert_eq!(ship_agrees_with_full(&p), set(&[]));
        }
    }

    /// #91: a `[gate] code` entry outside `proofs/` is bound the same way,
    /// a file or a directory; one that names nothing is never reused.
    #[test]
    fn gate_code_outside_proofs_is_bound() {
        let p = recorded("gate-code");
        p.write("compose.extra.yaml", "image: one\n");
        p.write("scripts/a.sh", "echo a\n");
        p.edit(
            "proofs/claims.toml",
            "[gate]\n",
            "[gate]\ncode = [\"compose.extra.yaml\", \"scripts\"]\n",
        );
        // The entry itself changes the gate section: one recalibration.
        assert_eq!(ship_agrees_with_full(&p), set(&ALL));
        assert_eq!(ship_agrees_with_full(&p), set(&[]));
        p.write("compose.extra.yaml", "image: two\n");
        assert_eq!(ship_agrees_with_full(&p), set(&ALL));
        p.write("scripts/a.sh", "echo b\n");
        assert_eq!(ship_agrees_with_full(&p), set(&ALL));
        p.write("scripts/new.sh", "echo c\n");
        assert_eq!(
            ship_agrees_with_full(&p),
            set(&ALL),
            "a new file is new input"
        );
        fs::remove_file(p.path("compose.extra.yaml")).expect("rm");
        let plan = p.tauten(&["proofs", "--level", "ship", "--plan"]);
        let text = String::from_utf8_lossy(&plan.stdout).into_owned();
        assert!(
            text.contains("unbound:gate:compose.extra.yaml"),
            "an entry that names nothing is unbound\n{text}"
        );
    }

    /// #91: a gate that reports tools is reused across only while they are
    /// the recorded ones. When they moved, the gate is stopped and the
    /// record is untouched; a full run records the new ones.
    #[test]
    fn moved_tools_stop_the_gate_and_keep_the_record() {
        let p = recorded("tools-moved");
        let before = p.record();
        assert!(
            before.contains("\"tool:gate-image\": \"sha256:aaa\""),
            "{before}"
        );
        p.write("tool_id", "sha256:bbb");
        let out = p.tauten(&["proofs", "--level", "ship"]);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(
            err.contains("tools moved")
                && err.contains("gate-image: sha256:aaa \u{2192} sha256:bbb"),
            "{err}"
        );
        assert!(err.contains("run `cargo tauten proofs` (full)"), "{err}");
        assert_eq!(p.record(), before, "the record changed");
        // The full run is the way forward.
        let full = p.tauten(&["proofs"]);
        assert!(full.status.success(), "{full:?}");
        assert!(p.record().contains("sha256:bbb"));
        let ship = p.tauten(&["proofs", "--level", "ship"]);
        assert!(ship.status.success(), "{ship:?}");
        assert!(
            String::from_utf8_lossy(&ship.stderr)
                .contains("tools: gate-image sha256:bbb (as recorded)"),
            "{}",
            String::from_utf8_lossy(&ship.stderr)
        );
    }

    /// Moved tools stop nothing when nothing would be reused: every claim
    /// is stale anyway, so the run proceeds and records the new tools.
    #[test]
    fn moved_tools_do_not_stop_a_run_that_reuses_nothing() {
        let p = recorded("tools-moved-stale");
        p.write("tool_id", "sha256:bbb");
        let pin = p.read("proofs/lean-toolchain");
        p.write(
            "proofs/lean-toolchain",
            &format!("{}-changed\n", pin.trim()),
        );
        let out = p.tauten(&["proofs", "--level", "ship"]);
        assert!(out.status.success(), "{out:?}");
        assert!(p.record().contains("sha256:bbb"));
    }

    #[test]
    fn the_old_image_name_is_not_an_alias_for_the_proof_base() {
        let p = recorded("proof-base");
        let old = p.record().replace("tool:gate-image", "tool:proofs-image");
        p.restore_record(&old);
        p.edit("fake_gate.py", "gate-image", "proofs-toolchain");
        let ship = p.tauten(&["proofs", "--level", "ship"]);
        assert!(!ship.status.success());
        let message = String::from_utf8_lossy(&ship.stderr);
        assert!(message.contains("a full run is due once"), "{message}");
        assert_eq!(p.record(), old);
        assert!(p.tauten(&["proofs"]).status.success());
        assert!(p.record().contains("tool:proofs-toolchain"));
    }

    /// #91: a gate that reports no tool identity is not reused across at
    /// ship level, and says which line to print; one that stops reporting
    /// is a moved tool.
    #[test]
    fn a_gate_with_no_tool_identity_is_never_reused() {
        let p = Project::new("tools-none");
        split_proofs(&p);
        p.write("no_tools", "");
        p.tauten(&["proofs"]);
        p.ran();
        let plan = p.tauten(&["proofs", "--level", "ship", "--plan"]);
        let text = String::from_utf8_lossy(&plan.stdout).into_owned();
        assert!(
            text.contains("unbound input `unbound:tools`") && text.contains("\"tool\""),
            "{text}"
        );
        assert_eq!(ship_agrees_with_full(&p), set(&ALL));
        assert_eq!(ship_agrees_with_full(&p), set(&ALL), "still never reused");

        // Reporting tools from now on: recorded by a full run, then reused.
        fs::remove_file(p.path("no_tools")).expect("rm");
        p.tauten(&["proofs"]);
        p.ran();
        assert_eq!(ship_agrees_with_full(&p), set(&[]));
        // And a gate that stops reporting them has moved.
        p.write("no_tools", "");
        let before = p.record();
        let out = p.tauten(&["proofs", "--level", "ship"]);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("not reported"),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(p.record(), before);
    }

    /// #98 with #91: what an interrupted run finished is reused only under
    /// the tools it was made with; otherwise it is discarded, and the next
    /// run starts clean.
    #[test]
    fn an_interrupted_run_is_not_resumed_under_other_tools() {
        let p = Project::new("resume-tools");
        interrupt(&p, 2);
        p.ran();
        p.write("tool_id", "sha256:bbb");
        let out = p.tauten(&["proofs"]);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("tools moved"),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(!p.path("proofs/claims.json").exists());
        assert!(!p.path("target/tauten-proofs-partial.json").exists());
        p.ran();
        let out = p.tauten(&["proofs"]);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(p.ran(), vec![set(&ALL)]);
    }
}
