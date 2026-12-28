//! `cargo tauten proofs`: run the project's proof gate and record one
//! outcome per claim of `proofs/claims.toml` in `proofs/claims.json`; and,
//! for `cargo tauten check`, read that record back to mark the findings a
//! fresh proof subsumes (`tauten_check::proofs`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use anyhow::{Context, Result};
use tauten_check::Diagnostic;
use tauten_check::proofs::MARKER;
use tauten_check::proofs::provenance;
use tauten_check::proofs::{
    self, AssumptionsFile, Badge, ClaimRecord, ClaimsFile, Event, FunctionSpan, Outcome, Record,
    RecordFile, Recorded, Report,
};

use crate::workspace::Loaded;

/// The claims a project declares.
pub const CLAIMS_TOML: &str = "proofs/claims.toml";
/// Named assumptions claims may rest on.
pub const ASSUMPTIONS_TOML: &str = "proofs/assumptions.toml";
/// The outcomes `cargo tauten proofs` recorded (and the badge data).
pub const CLAIMS_JSON: &str = "proofs/claims.json";

/// The translation directory `reconcile` regenerates by default.
const EXTRACTED: &str = "proofs/Extracted";

/// Run the gate and record the outcomes. Exit 0 iff every claim is proved.
///
/// In a Git checkout the gate runs on a snapshot of the committed `HEAD`
/// (`git archive` into a private directory), so the live tree may change
/// while it runs and the record is about exactly the snapshot's bytes; a
/// tree with uncommitted changes is refused. `live` runs it on the working
/// tree instead (and outside Git there is no choice), where any edit during
/// the run is reported as drift.
pub fn run(ws: &Loaded, write: bool, live: bool, level: Level) -> Result<ExitCode> {
    let live_root = ws.root().to_path_buf();
    let snapshot = if live {
        None
    } else {
        Snapshot::take(&live_root)?
    };
    let snapshot_ws;
    let ws = match &snapshot {
        Some(snap) => {
            eprintln!("tauten: gating a snapshot of commit {}", snap.commit);
            snapshot_ws = crate::workspace::load(Some(&snap.workspace.join("Cargo.toml")), &[])?;
            &snapshot_ws
        }
        None => {
            if !live {
                eprintln!("tauten: not a Git checkout; gating the live tree");
            }
            ws
        }
    };
    let outcome = run_in(
        ws,
        &live_root,
        write,
        snapshot.as_ref().map(|s| s.commit.clone()),
        level,
    );
    drop(snapshot);
    outcome
}

/// How much of the proof gate to run (D2, #36).
#[derive(Debug, Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum Level {
    /// Every stage and every mutant.
    Full,
    /// Every stage, but only the mutants of claims whose recorded inputs
    /// changed (or that were not proved); the others' kills are reused.
    /// Needs `[gate] try` and a previous record with inputs.
    Ship,
}

/// The texts a claim's inputs are computed from ([`proofs::inputs`]).
struct Sources {
    extracted: BTreeMap<String, String>,
    lean: BTreeMap<String, String>,
    mutants: BTreeMap<String, String>,
    monotone: BTreeSet<String>,
    toolchain: String,
    /// The gate's own files, as inputs ([`gate_inputs`]).
    gate: BTreeMap<String, String>,
    /// The translation files each exact mutant changed (#92).
    changed: BTreeMap<String, Vec<String>>,
    /// `[gate] mutant_roots`.
    mutant_roots: Vec<String>,
    /// Packages the project's Lean files may import from outside it.
    packages: BTreeSet<String>,
    /// The bytes of the files under `[gate] mutants`.
    custom_mutants: Option<String>,
}

impl Sources {
    fn borrow(&self) -> proofs::inputs::Sources<'_> {
        proofs::inputs::Sources {
            extracted: &self.extracted,
            lean: &self.lean,
            mutants: &self.mutants,
            monotone: &self.monotone,
            toolchain: &self.toolchain,
            gate: &self.gate,
            changed: &self.changed,
            mutant_roots: &self.mutant_roots,
            packages: &self.packages,
            custom_mutants: self.custom_mutants.as_deref(),
        }
    }
}

/// What each mutant of `record` changed in the translation, as its result
/// reported (#92): the input an exact mutant's import cone starts from.
fn changed_of(record: Option<&Record>) -> BTreeMap<String, Vec<String>> {
    record
        .into_iter()
        .flat_map(|r| &r.claims)
        .flat_map(|c| &c.mutant_results)
        .filter_map(|m| m.changed.clone().map(|c| (m.mutant.clone(), c)))
        .collect()
}

/// The names of the packages the project's Lean files import from outside
/// it: `lake-manifest.json`'s and the `[[require]]` entries of
/// `lakefile.toml`, lower-cased.
fn lean_packages(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    if let Some(manifest) = fs::read_to_string(root.join("proofs/lake-manifest.json"))
        .ok()
        .and_then(|t| serde_json::from_str::<serde_json::Value>(&t).ok())
    {
        for package in manifest
            .get("packages")
            .and_then(serde_json::Value::as_array)
            .into_iter()
            .flatten()
        {
            if let Some(name) = package.get("name").and_then(serde_json::Value::as_str) {
                out.insert(name.to_lowercase());
            }
        }
    }
    if let Some(lakefile) = fs::read_to_string(root.join("proofs/lakefile.toml"))
        .ok()
        .and_then(|t| t.parse::<toml::Table>().ok())
    {
        for require in lakefile
            .get("require")
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            if let Some(name) = require.get("name").and_then(toml::Value::as_str) {
                out.insert(name.to_lowercase());
            }
        }
    }
    out
}

/// The bytes of every file under the `[gate] mutants` entries, paths
/// included; `None` when they name no file.
fn custom_mutants(root: &Path, file: &ClaimsFile) -> Result<Option<String>> {
    let mut found = Vec::new();
    for entry in &file.gate.mutants {
        let relative = Path::new(entry);
        if relative.is_absolute()
            || relative
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir))
        {
            continue;
        }
        if root.join(relative).is_dir() {
            files_under(root, relative, &[], &mut found)?;
        } else if let Ok(bytes) = fs::read(root.join(relative)) {
            found.push((entry.trim_start_matches("./").to_owned(), bytes));
        }
    }
    found.sort();
    found.dedup_by(|a, b| a.0 == b.0);
    Ok((!found.is_empty()).then(|| {
        found
            .iter()
            .map(|(k, b)| format!("{k}\0{}\0", String::from_utf8_lossy(b)))
            .collect()
    }))
}

fn read_sources(
    root: &Path,
    file: &ClaimsFile,
    changed: BTreeMap<String, Vec<String>>,
) -> Result<Sources> {
    let proofs_dir = root.join("proofs");
    let mut extracted = BTreeMap::new();
    let mut lean = BTreeMap::new();
    let mut all = Vec::new();
    files_under(root, Path::new("proofs"), &[CLAIMS_JSON], &mut all)?;
    for (path, bytes) in all {
        let Some(rel) = path.strip_prefix("proofs/") else {
            continue;
        };
        if rel.starts_with(".lake/") || !rel.ends_with(".lean") {
            continue;
        }
        let text = String::from_utf8_lossy(&bytes).into_owned();
        if let Some(name) = rel.strip_prefix("Extracted/") {
            extracted.insert(name.to_owned(), text);
        } else {
            lean.insert(rel.to_owned(), text);
        }
    }
    let mut mutants: BTreeMap<String, String> = file
        .mutant
        .iter()
        .map(|m| {
            (
                m.name.clone(),
                // Length-prefixed fields: no two entries share a text.
                [
                    m.name.as_str(),
                    m.file.as_str(),
                    m.before.as_str(),
                    m.after.as_str(),
                    &format!("{:?}", m.direct),
                ]
                .iter()
                .map(|f| format!("{}:{f}\n", f.len()))
                .collect::<String>(),
            )
        })
        .collect();
    let monotone: BTreeSet<String> = file
        .mutant
        .iter()
        .filter(|m| m.direct.is_empty())
        .map(|m| m.name.clone())
        .collect();
    let python = proofs_dir.join("mutants.py");
    if python.is_file() {
        let text =
            fs::read_to_string(&python).with_context(|| format!("reading {}", python.display()))?;
        // A name in both is bound to both definitions: which one the gate
        // uses is its own business.
        for (name, def) in proofs::inputs::python_mutants(&text) {
            mutants
                .entry(name)
                .and_modify(|t| {
                    t.push('\0');
                    t.push_str(&def);
                })
                .or_insert(def);
        }
    }
    let mut toolchain = String::new();
    for name in [
        "proofs/lean-toolchain",
        "proofs/lake-manifest.json",
        "proofs/lakefile.toml",
        "rust-toolchain.toml",
        "rust-toolchain",
    ] {
        if let Ok(text) = fs::read_to_string(root.join(name)) {
            toolchain.push_str(name);
            toolchain.push('\n');
            toolchain.push_str(&text);
        }
    }
    toolchain.push_str(&format!("{:?}", file.gate));
    Ok(Sources {
        extracted,
        lean,
        mutants,
        monotone,
        toolchain,
        gate: gate_inputs(root, file)?,
        changed,
        mutant_roots: file.gate.mutant_roots.clone(),
        packages: lean_packages(root),
        custom_mutants: custom_mutants(root, file)?,
    })
}

/// The files of `proofs/` that are neither Lean, Markdown nor the registry
/// and record: scripts, Compose files, configuration. What `check` binds a
/// record to ([`shared_check_inputs`]) and a ship run binds every claim to
/// ([`gate_inputs`]).
fn proofs_support_files(root: &Path) -> Result<Vec<(String, Vec<u8>)>> {
    let mut files = Vec::new();
    files_under(
        root,
        Path::new("proofs"),
        &[CLAIMS_JSON, CLAIMS_TOML],
        &mut files,
    )?;
    files.retain(|(key, _)| {
        let rel = key.strip_prefix("proofs/").unwrap_or(key);
        !(rel.starts_with(".lake/")
            || Path::new(rel)
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("lean") || e.eq_ignore_ascii_case("md")))
    });
    Ok(files)
}

/// The mutant definitions: bound per mutant, so not a gate file.
const MUTANT_DEFINITIONS: &[&str] = &["proofs/mutants.py"];

/// The gate's code as inputs of every claim (#91): `proofs:<path>` for each
/// support file under `proofs/` except the mutant definitions, and
/// `gate:<path>` for each file under a `[gate] code` entry. An entry that
/// names no file is the unbound input `unbound:gate:<entry>`, so that a gate
/// whose code is not fully listed is never reused across.
fn gate_inputs(root: &Path, file: &ClaimsFile) -> Result<BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    for (key, bytes) in proofs_support_files(root)? {
        if MUTANT_DEFINITIONS.contains(&key.as_str()) {
            continue;
        }
        out.insert(format!("proofs:{key}"), print(&key, &bytes));
    }
    for entry in &file.gate.code {
        let relative = Path::new(entry);
        let mut found = Vec::new();
        if relative.is_absolute()
            || relative
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir))
        {
            out.insert(
                format!("{}gate:{entry}", proofs::inputs::UNBOUND),
                "leaves the workspace".to_owned(),
            );
            continue;
        }
        if root.join(relative).is_dir() {
            files_under(root, relative, &[], &mut found)?;
        } else if let Ok(bytes) = fs::read(root.join(relative)) {
            found.push((entry.trim_start_matches("./").to_owned(), bytes));
        }
        if found.is_empty() {
            out.insert(
                format!("{}gate:{entry}", proofs::inputs::UNBOUND),
                "names no file".to_owned(),
            );
        }
        for (key, bytes) in found {
            out.insert(format!("gate:{key}"), print(&key, &bytes));
        }
    }
    Ok(out)
}

/// What a run settles after the gate reported (#92, #94): the claims'
/// inputs as they stand for the results recorded, the mutants whose rebuilt
/// files left their import cone, and per claim the declarations its proofs
/// used that the scanner did not bind.
struct Finalized {
    /// Per exact mutant bound to an import cone: how many Lean files, and
    /// the files it changed.
    cones: BTreeMap<String, (usize, Vec<String>)>,
    inputs: Vec<BTreeMap<String, String>>,
    outside: BTreeMap<String, Vec<String>>,
    uses: Vec<Vec<String>>,
}

/// The inputs to record: an exact mutant is bound to the import cone of the
/// files its result reports changed; a mutant whose reported rebuilds leave
/// that cone falls back to every Lean file and is never reused; and what
/// each claim's proofs used is checked against what is bound.
fn finalize(
    root: &Path,
    file: &ClaimsFile,
    mut changed: BTreeMap<String, Vec<String>>,
    rebuilt: &BTreeMap<String, Vec<String>>,
    uses: &BTreeMap<String, BTreeSet<String>>,
) -> Result<Finalized> {
    let mut sources = read_sources(root, file, changed.clone())?;
    let mut index = proofs::inputs::Index::new(&sources.borrow());
    let mut outside: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (mutant, built) in rebuilt {
        if let Some(files) = changed
            .get(mutant)
            .and_then(|c| index.outside_cone(c, built))
            .filter(|files| !files.is_empty())
        {
            outside.insert(mutant.clone(), files);
        }
    }
    if !outside.is_empty() {
        for mutant in outside.keys() {
            changed.remove(mutant);
        }
        sources.changed.clone_from(&changed);
        index = proofs::inputs::Index::new(&sources.borrow());
    }
    let inputs: Vec<BTreeMap<String, String>> = file
        .claim
        .iter()
        .map(|claim| proofs::inputs::claim_inputs(claim, &sources.borrow(), &index))
        .collect();
    let cones = file
        .claim
        .iter()
        .flat_map(|c| &c.mutants)
        .filter_map(|m| {
            let files = changed.get(m)?;
            let n = index.cone_size(files)?;
            inputs
                .iter()
                .any(|i| i.contains_key(&format!("exact:{m}")))
                .then(|| (m.clone(), (n, files.clone())))
        })
        .collect();
    let uses = file
        .claim
        .iter()
        .zip(&inputs)
        .map(|(claim, now)| {
            let bound: BTreeSet<String> = now
                .keys()
                .filter_map(|k| k.strip_prefix("lean:").map(str::to_owned))
                .collect();
            let used: Vec<String> = claim
                .theorems
                .iter()
                .chain(&claim.witness)
                .chain(&claim.necessity)
                .filter_map(|t| uses.get(t))
                .flatten()
                .cloned()
                .collect();
            index.unbound_uses(&used, &bound)
        })
        .collect();
    Ok(Finalized {
        cones,
        inputs,
        outside,
        uses,
    })
}

/// A snapshot of `HEAD` in a private directory, removed on drop.
struct Snapshot {
    /// The snapshot of the whole repository.
    dir: PathBuf,
    /// The workspace root inside it.
    workspace: PathBuf,
    commit: String,
}

impl Snapshot {
    /// `None` outside a Git checkout. Refuses uncommitted changes.
    fn take(root: &Path) -> Result<Option<Self>> {
        let git = |args: &[&str]| Command::new("git").args(args).current_dir(root).output();
        // Only a workspace whose manifest Git tracks is snapshotted (not, for
        // example, a scratch copy inside an ignored directory).
        let Ok(tracked) = git(&["ls-files", "--error-unmatch", "Cargo.toml"]) else {
            return Ok(None);
        };
        if !tracked.status.success() {
            return Ok(None);
        }
        let top = git(&["rev-parse", "--show-toplevel"]).context("running git rev-parse")?;
        let top = PathBuf::from(String::from_utf8_lossy(&top.stdout).trim());
        let relative = root
            .canonicalize()
            .ok()
            .and_then(|r| {
                top.canonicalize()
                    .ok()
                    .and_then(|t| r.strip_prefix(t).ok().map(Path::to_path_buf))
            })
            .context("locating the workspace inside its Git checkout")?;
        let status = git(&[
            "status",
            "--porcelain",
            "--untracked-files=normal",
            "--",
            ".",
        ])
        .context("running git status")?;
        let dirty = String::from_utf8_lossy(&status.stdout).into_owned();
        if !dirty.trim().is_empty() {
            anyhow::bail!(
                "the checkout has uncommitted changes; the gate checks a snapshot of a commit, so commit them first, or pass --live to gate the working tree:\n{}",
                dirty.trim_end()
            );
        }
        let head = git(&["rev-parse", "HEAD"]).context("running git rev-parse")?;
        if !head.status.success() {
            anyhow::bail!("no commit to snapshot (git rev-parse HEAD failed)");
        }
        let commit = String::from_utf8_lossy(&head.stdout).trim().to_owned();
        let dir = std::env::temp_dir().join(format!(
            "tauten-gate-{}-{}",
            commit.get(..12).unwrap_or(&commit),
            std::process::id()
        ));
        if dir.exists() {
            fs::remove_dir_all(&dir).with_context(|| format!("clearing {}", dir.display()))?;
        }
        fs::create_dir_all(&dir).with_context(|| format!("creating {}", dir.display()))?;
        let snap = Self {
            workspace: dir.join(&relative),
            dir,
            commit,
        };
        let mut archive = Command::new("git")
            .args(["archive", "--format=tar", "HEAD"])
            .current_dir(&top)
            .stdout(Stdio::piped())
            .spawn()
            .context("running git archive")?;
        let tar = Command::new("tar")
            .args(["-x", "-C"])
            .arg(&snap.dir)
            .stdin(archive.stdout.take().context("git archive output")?)
            .status()
            .context("running tar")?;
        let archived = archive.wait().context("waiting for git archive")?;
        if !archived.success() || !tar.success() {
            anyhow::bail!("could not snapshot commit {}", snap.commit);
        }
        Ok(Some(snap))
    }
}

impl Drop for Snapshot {
    fn drop(&mut self) {
        // Best effort: a leftover snapshot only costs temporary space.
        if fs::remove_dir_all(&self.dir).is_err() {
            eprintln!("tauten: could not remove {}", self.dir.display());
        }
    }
}

/// `proofs/claims.toml` under `root`, with its assumptions checked.
fn read_claims(root: &Path) -> Result<ClaimsFile> {
    let path = root.join(CLAIMS_TOML);
    let text = fs::read_to_string(&path).with_context(|| {
        format!(
            "reading {}; set up the proof tier with `cargo tauten init --proofs <crate>`",
            path.display()
        )
    })?;
    let file = ClaimsFile::parse(&text)?;
    let assumptions_path = root.join(ASSUMPTIONS_TOML);
    let assumptions = if assumptions_path.is_file() {
        let text = fs::read_to_string(&assumptions_path)
            .with_context(|| format!("reading {}", assumptions_path.display()))?;
        AssumptionsFile::parse(&text)?
    } else {
        AssumptionsFile::default()
    };
    file.check_assumptions(&assumptions)?;
    Ok(file)
}

/// Each claim's current inputs, in the order of the claims.
fn current_inputs(
    root: &Path,
    file: &ClaimsFile,
    changed: BTreeMap<String, Vec<String>>,
) -> Result<Vec<BTreeMap<String, String>>> {
    let sources = read_sources(root, file, changed)?;
    let index = proofs::inputs::Index::new(&sources.borrow());
    Ok(file
        .claim
        .iter()
        .map(|claim| proofs::inputs::claim_inputs(claim, &sources.borrow(), &index))
        .collect())
}

fn run_in(
    ws: &Loaded,
    live_root: &Path,
    write: bool,
    commit: Option<String>,
    level: Level,
) -> Result<ExitCode> {
    let root = ws.root();
    let file = read_claims(root)?;
    let before = fingerprints(ws, &file)?;
    let previous = committed_record(live_root)?;
    let inputs = current_inputs(
        root,
        &file,
        changed_of(previous.as_ref().and_then(RecordFile::result)),
    )?;
    // What would refuse the record is known before the gate starts (#77):
    // refuse now instead of after a full run. A run that records nothing
    // only warns.
    if let Some(committed) = &previous
        && let Some(why) = recording_refused(live_root, &file, committed, commit.as_deref())?
    {
        if write {
            eprintln!(
                "tauten: not running the gate: its result could not be recorded: {why}; {CLAIMS_JSON} is unchanged"
            );
            return Ok(ExitCode::FAILURE);
        }
        eprintln!("tauten: warning: this result could not be recorded: {why}");
    }
    let own = file.claim.iter().any(|c| c.inherit.is_none());
    let reusable = previous.as_ref().and_then(RecordFile::result);
    let plan = match (level, reusable, &file.gate.try_) {
        (Level::Ship, Some(previous), Some(try_)) => {
            Some(ship_plan(&file, &inputs, previous, try_))
        }
        (Level::Ship, None, _) if matches!(previous, Some(RecordFile::Pending(_))) => {
            eprintln!(
                "tauten: {CLAIMS_JSON} is a pending merge record: no evidence to reuse, so every claim is re-calibrated (the full gate)"
            );
            None
        }
        (Level::Ship, _, _) => {
            eprintln!(
                "tauten: ship level needs `[gate] try` and a recorded {CLAIMS_JSON} with inputs; running the full gate"
            );
            None
        }
        (Level::Full, _, _) => None,
    };
    if own && !sites_admitted(root, &file) {
        if write {
            eprintln!("tauten: not running the gate; {CLAIMS_JSON} is unchanged");
        }
        return Ok(ExitCode::FAILURE);
    }
    // Calibrations an interrupted run finished at the same bindings (#98).
    let partial_path = live_root.join(PARTIAL);
    let mut resumed = 0;
    let mut partial = Partial {
        commit: commit.clone(),
        tools: BTreeMap::new(),
        claims: Vec::new(),
    };
    let mut plan = plan;
    if own {
        let earlier = read_partial(&partial_path);
        partial.claims = admitted_partial(&file, &inputs, &earlier, commit.as_deref());
        if !partial.claims.is_empty() {
            partial.tools.clone_from(&earlier.tools);
        }
        resumed = resume(&file, &partial, &mut plan, file.gate.try_.as_deref());
        if resumed > 0 {
            eprintln!(
                "tauten: resuming an interrupted run: {resumed} finished mutant calibration(s) reused from {PARTIAL}"
            );
        }
        write_partial(&partial_path, &partial);
    }
    let command = plan.as_ref().map_or(&file.gate.command, |p| &p.command);
    // Inherited claims need no gate run of their own.
    // The tools the carried results were recorded under (#91): the gate's
    // reported tools must be those, or nothing can be reused.
    let carried_tools: Vec<BTreeMap<String, String>> = plan
        .as_ref()
        .filter(|p| !p.carried.is_empty())
        .map(|p| p.tools.iter().cloned().collect())
        .unwrap_or_default();
    let mut reported: BTreeMap<String, String> = BTreeMap::new();
    let mut tools_checked = false;
    let mut tools_moved_why: Option<String> = None;
    let mut report = if own {
        let mut keep = |event: &Event| -> bool {
            match event {
                Event::Tool { tool, identity } => {
                    reported.insert(tool.clone(), identity.clone());
                }
                Event::Stage { stage, status, .. }
                    if stage == "tools" && status == "ok" && !tools_checked =>
                {
                    tools_checked = true;
                    if let Some(why) = tools_moved(&carried_tools, &reported) {
                        tools_moved_why = Some(why);
                        return false;
                    }
                    if !carried_tools.is_empty() {
                        eprintln!(
                            "tauten: ship level: tools: {} (as recorded)",
                            describe_tools(&reported)
                        );
                    }
                    partial.tools.clone_from(&reported);
                }
                Event::Mutant { .. } => {
                    if record_partial(&mut partial, &file, &inputs, event) {
                        write_partial(&partial_path, &partial);
                    }
                }
                Event::Stage { .. }
                | Event::Theorem { .. }
                | Event::Total { .. }
                | Event::Premises { .. }
                | Event::Establishes { .. }
                | Event::Uses { .. }
                | Event::Subject { .. } => {}
            }
            true
        };
        run_gate_with(root, command, &mut keep)?
    } else {
        proofs::Report::default()
    };
    // A gate that never reported its `tools` stage is compared at the end.
    if own && !tools_checked && tools_moved_why.is_none() {
        tools_moved_why = tools_moved(&carried_tools, &report.tools());
    }
    if let Some(why) = tools_moved_why {
        eprintln!(
            "tauten: the gate's tools moved since the record ({why}); nothing can be reused. Stopped the gate; run `cargo tauten proofs` (full). {CLAIMS_JSON} is unchanged"
        );
        if resumed > 0 {
            // What an interrupted run finished was made by other tools.
            eprintln!(
                "tauten: discarding the {resumed} calibration(s) of an interrupted run: {PARTIAL}"
            );
            #[expect(
                clippy::let_underscore_must_use,
                reason = "best-effort cleanup: a leftover side file is re-admitted only under unchanged bindings"
            )]
            let _ = fs::remove_file(&partial_path);
        }
        return Ok(ExitCode::FAILURE);
    }
    if let Some(why) = report.preflight_refusal() {
        eprintln!(
            "tauten: the gate refused before any proof stage: {why}; {CLAIMS_JSON} is unchanged"
        );
        return Ok(ExitCode::FAILURE);
    }
    // An attempt that never reached a proof stage is reported but never
    // recorded (#52): the committed record stays byte-identical, so a plain
    // retry finds a clean checkout once the tool is back.
    let attempt_only = own && !report.started();
    report.changed_during_run = !proofs::unchanged(&before, &fingerprints(ws, &file)?);
    report.expected_direct = proofs::expected_direct(&file);
    report.alloc_module = alloc_module(root);
    if let Some(plan) = &plan {
        if level == Level::Ship {
            eprintln!(
                "tauten: ship level: {} of {} claim(s) re-calibrated ({} mutant(s) run), {} reused",
                plan.stale,
                file.claim.len(),
                plan.run.len(),
                file.claim.len().saturating_sub(plan.stale)
            );
            // Which mutants ran and which were reused: for the reader, not a
            // format (#83).
            let names = |v: Vec<&str>| {
                if v.is_empty() {
                    "none".to_owned()
                } else {
                    v.join(", ")
                }
            };
            eprintln!(
                "tauten: ship level: run: {}",
                names(plan.run.iter().map(String::as_str).collect())
            );
            eprintln!(
                "tauten: ship level: reused: {}",
                names(plan.carried.iter().map(|c| c.mutant.as_str()).collect())
            );
            for (claim, now) in file.claim.iter().zip(&inputs) {
                for key in now
                    .keys()
                    .filter(|k| k.starts_with(proofs::inputs::UNBOUND))
                {
                    eprintln!(
                        "tauten: ship level: {} `{}` is never reused: {} ({})",
                        claim.file, claim.function, key, now[key]
                    );
                }
            }
        }
        report
            .events
            .extend(plan.carried.iter().map(proofs::MutantResult::event));
    }

    // What the gate reported about each mutant's change and rebuilds (#92)
    // and about what each proof uses (#94), against what was bound.
    let mut results: Vec<Vec<proofs::MutantResult>> = file
        .claim
        .iter()
        .map(|claim| {
            stamped(
                report.mutant_results(&claim.mutants),
                plan.as_ref().map_or(&[], |p| p.carried.as_slice()),
                commit.as_deref(),
            )
        })
        .collect();
    let rebuilt: BTreeMap<String, Vec<String>> = report
        .events
        .iter()
        .filter_map(|event| {
            let Event::Mutant {
                mutant,
                rebuilt: Some(rebuilt),
                ..
            } = event
            else {
                return None;
            };
            Some((mutant.clone(), rebuilt.clone()))
        })
        .collect();
    let changed_now: BTreeMap<String, Vec<String>> = results
        .iter()
        .flatten()
        .filter_map(|r| r.changed.clone().map(|c| (r.mutant.clone(), c)))
        .collect();
    let finished = if own {
        finalize(root, &file, changed_now, &rebuilt, &report.uses())?
    } else {
        Finalized {
            cones: BTreeMap::new(),
            inputs: inputs.clone(),
            outside: BTreeMap::new(),
            uses: vec![Vec::new(); file.claim.len()],
        }
    };
    if level == Level::Ship {
        for (mutant, (n, files)) in &finished.cones {
            eprintln!(
                "tauten: ship level: {mutant}: bound to {n} Lean file(s) (import cone of {})",
                files.join(", ")
            );
        }
    }
    for (mutant, files) in &finished.outside {
        eprintln!(
            "tauten: warning: mutant `{mutant}` rebuilt {} file(s) outside its import cone ({}): its import cone is not shown complete, so it is never reused",
            files.len(),
            files.join(", ")
        );
        for result in results.iter_mut().flatten().filter(|r| r.mutant == *mutant) {
            result.changed = None;
        }
    }
    for (claim, missing) in file.claim.iter().zip(&finished.uses) {
        for declaration in missing {
            eprintln!(
                "tauten: warning: {} `{}`: its proof uses `{declaration}`, which the scanner did not bind: the claim is re-calibrated on every ship run (a defect of the scanner: please report it)",
                claim.file, claim.function
            );
        }
    }
    let inputs = finished.inputs;
    let check_inputs = check_inputs(ws, &file, &inputs)?;
    let mut records = Vec::new();
    let mut resolved: BTreeMap<String, (Option<String>, Option<Record>)> = BTreeMap::new();
    for (((claim, inputs), check_inputs), (results, missing)) in file
        .claim
        .iter()
        .zip(inputs)
        .zip(check_inputs)
        .zip(results.into_iter().zip(finished.uses))
    {
        if let Some(inherit) = claim.inherit.as_deref().and_then(proofs::Inherit::parse) {
            let (locked, shipped) = match resolved.get(&inherit.krate) {
                Some(found) => found.clone(),
                None => {
                    let found = dependency_record(root, &inherit.krate)?;
                    resolved.insert(inherit.krate.clone(), found.clone());
                    found
                }
            };
            let (record_claim, outcome, badge, detail) =
                proofs::inherited(claim, locked.as_deref(), shipped.as_ref());
            records.push(ClaimRecord {
                claim: record_claim,
                outcome,
                badge,
                detail,
                fingerprint: String::new(),
                inputs: BTreeMap::new(),
                check_inputs: BTreeMap::new(),
                mutant_results: Vec::new(),
                axioms: Vec::new(),
            });
            continue;
        }
        let (outcome, detail) = proofs::outcome(claim, &report);
        let fingerprint = before.get(&claim.krate).cloned().unwrap_or_default();
        // What the gate reported it ran, beside the tree's inputs (#91).
        let mut recorded_inputs = proofs::inputs::recordable(&inputs);
        // What this run found the bindings to lack: recorded, never
        // current, so the proved `binding::fresh` finds the claim (or the
        // mutant) stale on every later run.
        recorded_inputs.extend(missing.iter().map(|d| {
            (
                format!("{}uses:{d}", proofs::inputs::UNBOUND),
                "used by a proof, not bound".to_owned(),
            )
        }));
        for mutant in finished
            .outside
            .keys()
            .filter(|m| claim.mutants.contains(m))
        {
            recorded_inputs.insert(
                format!("{}exact:{mutant}", proofs::inputs::UNBOUND),
                "rebuilt outside its import cone".to_owned(),
            );
        }
        recorded_inputs.extend(
            report
                .tools()
                .into_iter()
                .map(|(name, identity)| (format!("{}{name}", proofs::inputs::TOOL), identity)),
        );
        let axioms = report.axioms_of(&claim.theorems);
        records.push(ClaimRecord {
            claim: claim.clone(),
            outcome,
            badge: proofs::badge(claim, outcome, true),
            detail,
            fingerprint,
            inputs: recorded_inputs,
            check_inputs,
            mutant_results: results,
            axioms,
        });
    }
    let stdout = io::stdout();
    let mut out = stdout.lock();
    for record in &records {
        serde_json::to_writer(&mut out, record)?;
        writeln!(out)?;
    }
    if attempt_only {
        let proved = records
            .iter()
            .filter(|r| r.outcome == Outcome::Proved)
            .count();
        eprintln!(
            "tauten: {proved} of {} claim(s) proved: the proof gate never started a proof stage (tool missing or unavailable)",
            records.len()
        );
        if write {
            eprintln!(
                "tauten: not recording {CLAIMS_JSON}: an attempt that could not run is not a result; the committed record is unchanged, so retry the same command once the tool is available"
            );
        }
        return Ok(ExitCode::FAILURE);
    }
    // Again after the run: the record may have changed while the gate ran.
    if write && let Some(committed) = committed_record(live_root)? {
        if let Some(why) = recording_refused(live_root, &file, &committed, commit.as_deref())? {
            eprintln!("tauten: not recording {CLAIMS_JSON}: {why}");
            return Ok(ExitCode::FAILURE);
        }
        if matches!(committed, RecordFile::Pending(_)) && !proofs::records_pass(&records) {
            eprintln!(
                "tauten: not recording {CLAIMS_JSON}: only a gate that proves every claim replaces a pending merge record"
            );
            return Ok(ExitCode::FAILURE);
        }
    }
    if records.is_empty() {
        // An empty inventory proves nothing: no gate ran, and the proved
        // admission refuses an empty required set (#51). The committed
        // record, if any, stays as it is.
        eprintln!(
            "tauten: {CLAIMS_TOML} lists no claim, so no theorem was checked; add a [[claim]] (or an `inherit` one) or remove {CLAIMS_TOML} if the project has no proof tier"
        );
        if write {
            eprintln!("tauten: not recording {CLAIMS_JSON}: a record of no claims is not a result");
        }
        return Ok(ExitCode::FAILURE);
    }
    if write {
        let record = Record {
            version: Record::VERSION,
            generated_by: "cargo tauten proofs".to_owned(),
            tool: Some(tool()),
            level: Some(
                match level {
                    Level::Full => provenance::FULL,
                    Level::Ship => provenance::SHIP,
                }
                .to_owned(),
            ),
            claims: records.clone(),
            commit,
        };
        let mut json = serde_json::to_string_pretty(&record)?;
        json.push('\n');
        let target = live_root.join(CLAIMS_JSON);
        fs::write(&target, json).with_context(|| format!("writing {}", target.display()))?;
        // The run completed and its record is in place: nothing is left to
        // resume. A side file that survives is still admitted only under
        // the same bindings, so a failed removal costs nothing.
        #[expect(
            clippy::let_underscore_must_use,
            reason = "best-effort cleanup; a leftover side file is re-admitted only under unchanged bindings"
        )]
        let _ = fs::remove_file(&partial_path);
    }
    let proved = records
        .iter()
        .filter(|r| r.outcome == Outcome::Proved)
        .count();
    let under = records
        .iter()
        .filter(|r| r.badge == Badge::ProvedUnder)
        .count();
    let under = if under == 0 {
        String::new()
    } else {
        format!(", {under} of them under named assumptions")
    };
    eprintln!(
        "tauten: {proved} of {} claim(s) proved{under}{}",
        records.len(),
        if write {
            format!(" (recorded in {CLAIMS_JSON})")
        } else {
            String::new()
        }
    );
    Ok(if proofs::records_pass(&records) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

/// `name identity` pairs, comma separated.
fn describe_tools(tools: &BTreeMap<String, String>) -> String {
    if tools.is_empty() {
        return "none reported".to_owned();
    }
    tools
        .iter()
        .map(|(name, identity)| format!("{name} {identity}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Why the tools the gate reported are not those a carried result was
/// recorded under, or `None` when they are the same: the proved
/// `binding::fresh` ([`proofs::unchanged`]) per recorded set, the first
/// difference named for the reader.
fn tools_moved(
    recorded: &[BTreeMap<String, String>],
    reported: &BTreeMap<String, String>,
) -> Option<String> {
    let found = recorded.iter().find(|r| !proofs::unchanged(r, reported))?;
    if found.contains_key("proofs-image") && reported.contains_key("proofs-toolchain") {
        return Some("proofs-image changed to proofs-toolchain; a full run is due once".to_owned());
    }
    let names: BTreeSet<&String> = found.keys().chain(reported.keys()).collect();
    let first = names
        .into_iter()
        .find(|n| found.get(*n) != reported.get(*n))?;
    let show = |m: &BTreeMap<String, String>| {
        m.get(first)
            .cloned()
            .unwrap_or_else(|| "not reported".to_owned())
    };
    Some(format!(
        "{first}: {} \u{2192} {}",
        show(found),
        show(reported)
    ))
}

/// Run the gate command from the workspace root. Its output goes to stderr
/// (progress); result lines are collected. A command that cannot start is
/// reported, never treated as a pass.
pub(crate) fn run_gate(root: &Path, command: &[String]) -> Result<Report> {
    run_gate_with(root, command, &mut |_| true)
}

/// [`run_gate`], calling `on_event` for each event as the gate prints it;
/// when it returns `false` the gate is stopped (terminated, then killed
/// when it does not exit).
fn run_gate_with(
    root: &Path,
    command: &[String],
    on_event: &mut dyn FnMut(&Event) -> bool,
) -> Result<Report> {
    let mut report = Report::default();
    let Some((program, args)) = command.split_first() else {
        report.not_started = Some("[gate] command is empty".to_owned());
        return Ok(report);
    };
    let mut command = Command::new(program);
    command
        .args(args)
        .current_dir(root)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());
    // A snapshot lives in a directory named per run; Compose would name a
    // new project (and leave a new network behind) for each. One stable
    // project name reuses one network.
    if std::env::var_os("COMPOSE_PROJECT_NAME").is_none() {
        command.env("COMPOSE_PROJECT_NAME", "tauten-proofs");
    }
    let spawned = command.spawn();
    let mut child = match spawned {
        Ok(child) => child,
        Err(error) => {
            report.not_started = Some(format!("cannot run `{program}`: {error}"));
            return Ok(report);
        }
    };
    if let Some(stdout) = child.stdout.take() {
        let stderr = io::stderr();
        for line in BufReader::new(stdout).lines() {
            let line = line.context("reading the gate's output")?;
            writeln!(stderr.lock(), "{line}")?;
            if let Some(event) = Event::parse(&line) {
                let go_on = on_event(&event);
                report.events.push(event);
                if !go_on {
                    stop(&mut child);
                    break;
                }
            }
        }
    }
    let status = child.wait().context("waiting for the gate")?;
    eprintln!("tauten: proof gate exited with {status}");
    Ok(report)
}

/// Ask the gate to stop (SIGTERM, which `docker compose run` hands on to the
/// container), and kill it if it has not exited after a while.
fn stop(child: &mut std::process::Child) {
    let asked = Command::new("kill")
        .args(["-TERM", &child.id().to_string()])
        .status()
        .is_ok_and(|s| s.success());
    if asked {
        for _ in 0..100 {
            if matches!(child.try_wait(), Ok(Some(_))) {
                return;
            }
            std::thread::sleep(std::time::Duration::from_millis(100));
        }
    }
    #[expect(
        clippy::let_underscore_must_use,
        reason = "best effort: the process may have exited already"
    )]
    let _ = child.kill();
}

/// A dependency's locked version and the `claims.json` it ships (next to
/// its `Cargo.toml`), from `cargo metadata` with dependencies.
fn dependency_record(root: &Path, krate: &str) -> Result<(Option<String>, Option<Record>)> {
    let metadata = cargo_metadata::MetadataCommand::new()
        .manifest_path(root.join("Cargo.toml"))
        .exec()
        .context("running `cargo metadata` to resolve inherited claims")?;
    let Some(package) = metadata.packages.iter().find(|p| p.name.as_str() == krate) else {
        return Ok((None, None));
    };
    let shipped = package
        .manifest_path
        .parent()
        .map(|dir| dir.as_std_path().join("claims.json"))
        .filter(|p| p.is_file())
        .map(|p| -> Result<Record> {
            let text =
                fs::read_to_string(&p).with_context(|| format!("reading {}", p.display()))?;
            Record::parse(&text).map_err(|e| anyhow::anyhow!("{}: {e}", p.display()))
        })
        .transpose()?;
    Ok((Some(package.version.to_string()), shipped))
}

/// `cargo tauten proofs export --crate <name>`: the recorded claims of one
/// crate, as the `claims.json` that crate ships for `inherit`.
pub fn export(ws: &Loaded, krate: &str) -> Result<ExitCode> {
    let record = match committed_record(ws.root())? {
        None => anyhow::bail!("no {CLAIMS_JSON} to export from"),
        Some(RecordFile::Pending(_)) => anyhow::bail!(
            "{CLAIMS_JSON} is a pending merge record, not evidence; run `cargo tauten proofs` on the merged commit before exporting"
        ),
        Some(RecordFile::Result(record)) => record,
    };
    // A shipped record is read by consumers on other tauten versions: it
    // keeps the format that has no `check_inputs`.
    let shipped = Record {
        version: 1,
        generated_by: "cargo tauten proofs export".to_owned(),
        tool: None,
        level: None,
        claims: record
            .claims
            .into_iter()
            .filter(|c| c.claim.krate == krate)
            .map(|mut c| {
                // What a consumer needs: the claim, its outcome and badge.
                c.inputs.clear();
                c.check_inputs.clear();
                c.mutant_results.clear();
                c
            })
            .collect(),
        commit: record.commit,
    };
    let mut json = serde_json::to_string_pretty(&shipped)?;
    json.push('\n');
    print!("{json}");
    Ok(ExitCode::SUCCESS)
}

/// The tool that writes a record: this `cargo-tauten`, and the commit it was
/// built from when it was built from a checkout (`build.rs`).
fn tool() -> provenance::Tool {
    provenance::Tool {
        name: "cargo-tauten".to_owned(),
        version: env!("CARGO_PKG_VERSION").to_owned(),
        revision: option_env!("TAUTEN_REVISION").map(str::to_owned),
    }
}

/// Where each result of this run came from: a result the plan carried keeps
/// what the plan says (`carried`, and the commit that observed it); every
/// other was observed by this run, at `commit` when the run has one.
fn stamped(
    results: Vec<proofs::MutantResult>,
    carried: &[proofs::MutantResult],
    commit: Option<&str>,
) -> Vec<proofs::MutantResult> {
    results
        .into_iter()
        .map(|mut result| {
            if let Some(kept) = carried.iter().find(|c| c.mutant == result.mutant) {
                result.source.clone_from(&kept.source);
                result.observed_at.clone_from(&kept.observed_at);
            } else {
                result.source = Some(provenance::OBSERVED.to_owned());
                result.observed_at = commit.map(str::to_owned);
            }
            result
        })
        .collect()
}

/// What a ship-level run executes and reuses.
struct ShipPlan {
    /// The `[gate] try` command with the mutants to run.
    command: Vec<String>,
    /// Kills reused from the record, for the mutants not run.
    carried: Vec<proofs::MutantResult>,
    /// Claims re-calibrated.
    stale: usize,
    /// Mutants run.
    run: BTreeSet<String>,
    /// The tools (name -> identity) the carried results were recorded
    /// under: what the gate's reported tools must equal before any of them
    /// is reused (#91).
    tools: BTreeSet<BTreeMap<String, String>>,
    /// Why, for `--plan` (#93): what was decided is above.
    why: PlanWhy,
}

/// The reasons behind a [`ShipPlan`], for reading only.
#[derive(Default)]
struct PlanWhy {
    /// Per claim (file, function): `None` if fresh, else the first reason.
    claims: Vec<(String, String, Option<String>)>,
    /// Per mutant that runs: why.
    run: BTreeMap<String, String>,
}

/// Where the calibrations of a run in progress are kept (#98), under
/// `target/` of the live tree: a side file, never part of `claims.json`.
const PARTIAL: &str = "target/tauten-proofs-partial.json";

/// What a gate run had finished when it stopped: per claim, the claim, its
/// recorded inputs and the mutant results seen. Evidence only for a run
/// whose bindings still hold ([`admitted_partial`]); never a result.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
struct Partial {
    commit: Option<String>,
    /// The tools the gate reported while it ran (#91): results are reused
    /// only when the next run's gate reports the same.
    #[serde(default)]
    tools: BTreeMap<String, String>,
    claims: Vec<PartialClaim>,
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
struct PartialClaim {
    claim: tauten_check::proofs::Claim,
    inputs: BTreeMap<String, String>,
    mutant_results: Vec<proofs::MutantResult>,
}

/// The side file, or nothing when it is absent or unreadable.
fn read_partial(path: &Path) -> Partial {
    fs::read_to_string(path)
        .ok()
        .and_then(|text| serde_json::from_str(&text).ok())
        .unwrap_or_default()
}

/// Best effort: losing the side file only loses progress.
fn write_partial(path: &Path, partial: &Partial) {
    if partial.claims.iter().all(|c| c.mutant_results.is_empty()) {
        #[expect(
            clippy::let_underscore_must_use,
            reason = "best-effort cleanup: losing the side file only loses progress"
        )]
        let _ = fs::remove_file(path);
        return;
    }
    let written = path
        .parent()
        .map_or(Ok(()), fs::create_dir_all)
        .and_then(|()| {
            let json = serde_json::to_string(partial).map_err(io::Error::other)?;
            fs::write(path, json)
        });
    if let Err(error) = written {
        eprintln!(
            "tauten: could not save progress to {}: {error}",
            path.display()
        );
    }
}

/// The recorded mutant results of `earlier` that may be reused now, under
/// the bindings ship reuse uses: the same snapshot commit, the same claim,
/// its claim-wide inputs and the mutant's own inputs holding as decided by
/// the proved `binding::fresh` ([`holds`]). Everything else is dropped.
fn admitted_partial(
    file: &ClaimsFile,
    inputs: &[BTreeMap<String, String>],
    earlier: &Partial,
    commit: Option<&str>,
) -> Vec<PartialClaim> {
    // Without a reported tool identity nothing says what made the results.
    if earlier.commit.as_deref() != commit || earlier.tools.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (claim, now) in file.claim.iter().zip(inputs) {
        let Some(prior) = earlier.claims.iter().find(|p| p.claim == *claim) else {
            continue;
        };
        if prior.inputs.is_empty() || !holds(&part(&prior.inputs, None), &part(now, None)) {
            continue;
        }
        let kept: Vec<proofs::MutantResult> = prior
            .mutant_results
            .iter()
            .filter(|r| {
                claim.mutants.contains(&r.mutant)
                    && holds(
                        &part(&prior.inputs, Some(&r.mutant)),
                        &part(now, Some(&r.mutant)),
                    )
            })
            .cloned()
            .collect();
        if !kept.is_empty() {
            out.push(PartialClaim {
                claim: claim.clone(),
                inputs: prior.inputs.clone(),
                mutant_results: kept,
            });
        }
    }
    out
}

/// Move the mutants `partial` holds out of what the run executes, into the
/// results it carries. Returns how many. Needs the `try` command to run the
/// rest; without it nothing is reused.
fn resume(
    file: &ClaimsFile,
    partial: &Partial,
    plan: &mut Option<ShipPlan>,
    try_: Option<&[String]>,
) -> usize {
    let Some(try_) = try_ else {
        return 0;
    };
    let had = plan.is_some();
    let mut base = plan.take().unwrap_or_else(|| ShipPlan {
        command: Vec::new(),
        carried: Vec::new(),
        stale: file.claim.len(),
        run: file
            .claim
            .iter()
            .flat_map(|c| c.mutants.iter().cloned())
            .collect(),
        tools: BTreeSet::new(),
        why: PlanWhy::default(),
    });
    let mut moved = 0;
    for claim in &partial.claims {
        for result in &claim.mutant_results {
            if base.run.remove(&result.mutant) {
                // Observed by the interrupted run on this commit; for this
                // run it is carried (RFC record-provenance, question 1).
                let mut result = result.clone();
                result.source = Some(provenance::CARRIED.to_owned());
                result.observed_at.clone_from(&partial.commit);
                base.carried.push(result);
                moved += 1;
            }
        }
    }
    if moved > 0 {
        base.tools.insert(partial.tools.clone());
    }
    base.command = try_.to_vec();
    base.command
        .push(base.run.iter().cloned().collect::<Vec<_>>().join(","));
    if moved > 0 || had {
        *plan = Some(base);
    }
    moved
}

/// Note a mutant result the gate just reported, with its claim's inputs.
/// Whether the side file changed.
fn record_partial(
    partial: &mut Partial,
    file: &ClaimsFile,
    inputs: &[BTreeMap<String, String>],
    event: &Event,
) -> bool {
    let Event::Mutant {
        mutant,
        status,
        broken,
        direct,
        dependent,
        changed,
        calibration,
        ..
    } = event
    else {
        return false;
    };
    let Some((claim, now)) = file
        .claim
        .iter()
        .zip(inputs)
        .find(|(c, _)| c.mutants.contains(mutant))
    else {
        return false;
    };
    let result = proofs::MutantResult {
        mutant: mutant.clone(),
        status: status.clone(),
        broken: broken.clone(),
        direct: direct.clone(),
        dependent: dependent.clone(),
        changed: changed.clone(),
        source: None,
        observed_at: None,
        calibration: calibration.clone(),
    };
    if !partial.claims.iter().any(|p| p.claim == *claim) {
        partial.claims.push(PartialClaim {
            claim: claim.clone(),
            inputs: proofs::inputs::recordable(now),
            mutant_results: Vec::new(),
        });
    }
    let Some(entry) = partial.claims.iter_mut().find(|p| p.claim == *claim) else {
        return false;
    };
    entry.mutant_results.retain(|r| r.mutant != *mutant);
    entry.mutant_results.push(result);
    true
}

/// Inputs `of` (the whole claim's with `None`, else one mutant's).
fn part(inputs: &BTreeMap<String, String>, of: Option<&str>) -> BTreeMap<String, String> {
    inputs
        .iter()
        .filter(|(k, _)| proofs::inputs::mutant_of(k) == of && !k.starts_with(proofs::inputs::TOOL))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

/// Whether the recorded inputs `recorded` still hold for `now`, decided by
/// the proved `binding::fresh` ([`proofs::unchanged`]). A current input
/// that is unbound never holds.
fn holds(recorded: &BTreeMap<String, String>, now: &BTreeMap<String, String>) -> bool {
    !now.keys().any(|k| k.starts_with(proofs::inputs::UNBOUND)) && proofs::unchanged(recorded, now)
}

/// `cargo tauten proofs --level ship --plan` (#93): what a ship run would
/// re-run and why, and what it would be refused for before the gate. Starts
/// no process of the gate, writes nothing, and reads the working tree (a
/// real run gates a snapshot of `HEAD`). It prints the result of the
/// planner a real run uses ([`ship_plan`]); it decides nothing itself.
///
/// Exit 0: a plan was computed. 1: a real run would be refused.
pub fn plan(ws: &Loaded) -> Result<ExitCode> {
    let root = ws.root();
    let file = read_claims(root)?;
    let previous = committed_record(root)?;
    let inputs = current_inputs(
        root,
        &file,
        changed_of(previous.as_ref().and_then(RecordFile::result)),
    )?;
    println!(
        "ship plan for {} (working tree; nothing is started or written)",
        root.display()
    );
    let mut refusals: Vec<String> = Vec::new();
    if let Some(committed) = &previous {
        let head = git(root, &["rev-parse", "--verify", "-q", "HEAD"]);
        if let Some(why) = recording_refused(root, &file, committed, head.as_deref())? {
            refusals.push(why);
        }
    }
    if file.claim.iter().any(|c| c.inherit.is_none()) && !sites_admitted(root, &file) {
        refusals.push(
            "a `[[mutant]]` site does not apply to the bytes the gate would mutate".to_owned(),
        );
    }
    let reusable = previous.as_ref().and_then(RecordFile::result);
    match (reusable, &file.gate.try_) {
        (Some(previous), Some(try_)) => {
            let plan = ship_plan(&file, &inputs, previous, try_);
            println!(
                "\nclaims: {} stale, {} fresh",
                plan.stale,
                file.claim.len().saturating_sub(plan.stale)
            );
            for (f, function, why) in &plan.why.claims {
                match why {
                    None => println!("  fresh  {f} `{function}`"),
                    Some(why) => println!("  stale  {f} `{function}`: {why}"),
                }
            }
            println!(
                "\nmutants: {} to run, {} reused",
                plan.run.len(),
                plan.carried.len()
            );
            for name in &plan.run {
                let why = plan.why.run.get(name).map_or("", String::as_str);
                println!("  run    {name} ({why})");
            }
            for result in &plan.carried {
                println!("  reuse  {}", result.mutant);
            }
            print_unbound(&file, &inputs);
        }
        (_, try_) => {
            let why = match (&previous, try_) {
                (Some(RecordFile::Pending(_)), _) => {
                    format!("{CLAIMS_JSON} is a pending merge record: no evidence to reuse")
                }
                (_, None) => "no `[gate] try` command".to_owned(),
                (_, Some(_)) => format!("no recorded {CLAIMS_JSON} with inputs"),
            };
            let all: BTreeSet<&str> = file
                .claim
                .iter()
                .flat_map(|c| c.mutants.iter().map(String::as_str))
                .collect();
            println!(
                "\na real ship run would run the full gate ({why}): {} claim(s), {} mutant(s)",
                file.claim.len(),
                all.len()
            );
            for name in &all {
                println!("  run    {name} (full gate)");
            }
            print_unbound(&file, &inputs);
        }
    }
    if refusals.is_empty() {
        println!("\nrefusals: none");
        Ok(ExitCode::SUCCESS)
    } else {
        println!("\nrefusals: a real run would be refused:");
        for why in &refusals {
            println!("  {why}");
        }
        Ok(ExitCode::FAILURE)
    }
}

/// The inputs a claim is never reused with ([`proofs::inputs::UNBOUND`]).
fn print_unbound(file: &ClaimsFile, inputs: &[BTreeMap<String, String>]) {
    let mut any = false;
    for (claim, now) in file.claim.iter().zip(inputs) {
        for key in now
            .keys()
            .filter(|k| k.starts_with(proofs::inputs::UNBOUND))
        {
            if !any {
                println!("\nunbound inputs (never reused):");
                any = true;
            }
            println!(
                "  {} `{}`: {} ({})",
                claim.file, claim.function, key, now[key]
            );
        }
    }
}

/// Why `recorded` no longer holds for `now`, or `None` if it holds: an
/// unbound input, else the first input (in key order) whose value moved,
/// appeared or vanished. Only names a cause; [`holds`] decides.
fn moved_input(
    recorded: &BTreeMap<String, String>,
    now: &BTreeMap<String, String>,
) -> Option<String> {
    if holds(recorded, now) {
        return None;
    }
    if let Some(key) = now.keys().find(|k| k.starts_with(proofs::inputs::UNBOUND)) {
        return Some(format!("unbound input `{key}`"));
    }
    // What the recording run itself found incomplete (#92, #94).
    if let Some(key) = recorded
        .keys()
        .find(|k| k.starts_with(proofs::inputs::UNBOUND))
    {
        return Some(format!(
            "the recording run found the binding incomplete (`{key}`)"
        ));
    }
    let keys: BTreeSet<&String> = recorded.keys().chain(now.keys()).collect();
    let first = keys.into_iter().find(|k| recorded.get(*k) != now.get(*k));
    Some(first.map_or_else(
        || "inputs changed".to_owned(),
        |k| format!("input `{k}` moved"),
    ))
}

/// A claim is re-calibrated unless it was recorded proved with its
/// claim-wide inputs (translation reached, proof files, toolchain) still
/// holding; then each of its mutants runs again only if its own inputs
/// (definition, and the project's Lean files for an exact one) moved or no
/// result was recorded. Every other mutant's recorded result is reused.
fn ship_plan(
    file: &ClaimsFile,
    inputs: &[BTreeMap<String, String>],
    previous: &Record,
    try_: &[String],
) -> ShipPlan {
    let mut run: BTreeSet<String> = BTreeSet::new();
    let mut reusable: Vec<&proofs::MutantResult> = Vec::new();
    let mut stale: usize = 0;
    let mut tools: BTreeSet<BTreeMap<String, String>> = BTreeSet::new();
    let mut why = PlanWhy::default();
    // In the full image the build supplies the base identity even for a
    // read-only plan. This can only add an input to binding::fresh; the
    // real gate must still report *all* the recorded tools (#91).
    let base = std::env::var("TAUTEN_PROOFS_TOOLCHAIN_ID").ok();
    for (claim, now) in file.claim.iter().zip(inputs) {
        let recorded = previous
            .claims
            .iter()
            .find(|r| r.claim.file == claim.file && r.claim.function == claim.function);
        let mut current = part(now, None);
        let mut prior = recorded.map(|r| part(&r.inputs, None)).unwrap_or_default();
        if let (Some(r), Some(id)) = (recorded, &base)
            && let Some(old) = r.inputs.get("tool:proofs-toolchain")
        {
            prior.insert("tool:proofs-toolchain".into(), old.clone());
            current.insert("tool:proofs-toolchain".into(), id.clone());
        }
        let fresh = recorded.filter(|r| {
            r.outcome == Outcome::Proved
                && !r.inputs.is_empty()
                && r.claim == *claim
                && holds(&prior, &current)
                // A record that names no tool says nothing about what made
                // its results: `unbound:tools` (#91).
                && !proofs::inputs::tools_of(&r.inputs).is_empty()
        });
        let Some(r) = fresh else {
            stale = stale.saturating_add(1);
            run.extend(claim.mutants.iter().cloned());
            let reason = match recorded {
                None => "not in the record".to_owned(),
                Some(r) if r.outcome != Outcome::Proved => {
                    format!("recorded {:?}, not proved", r.outcome)
                }
                Some(r) if r.inputs.is_empty() => "recorded without inputs".to_owned(),
                Some(r) if r.claim != *claim => "the claim's declaration changed".to_owned(),
                Some(_) if holds(&prior, &current) => format!(
                    "unbound input `{}tools`: the gate reported no tool identity when the record was made; print `{MARKER}{{\"tool\": \"<name>\", \"identity\": \"<id>\"}}` lines before the tools stage",
                    proofs::inputs::UNBOUND
                ),
                Some(_) => {
                    moved_input(&prior, &current).unwrap_or_else(|| "inputs changed".to_owned())
                }
            };
            for mutant in &claim.mutants {
                why.run
                    .insert(mutant.clone(), "its claim is stale".to_owned());
            }
            why.claims
                .push((claim.file.clone(), claim.function.clone(), Some(reason)));
            continue;
        };
        why.claims
            .push((claim.file.clone(), claim.function.clone(), None));
        tools.insert(proofs::inputs::tools_of(&r.inputs));
        for mutant in &claim.mutants {
            let result = r.mutant_results.iter().find(|m| m.mutant == *mutant);
            match result {
                Some(result) if holds(&part(&r.inputs, Some(mutant)), &part(now, Some(mutant))) => {
                    reusable.push(result);
                }
                _ => {
                    let reason = result.map_or_else(
                        || "no recorded result".to_owned(),
                        |_| {
                            moved_input(&part(&r.inputs, Some(mutant)), &part(now, Some(mutant)))
                                .unwrap_or_else(|| "inputs changed".to_owned())
                        },
                    );
                    why.run.insert(mutant.clone(), reason);
                    run.insert(mutant.clone());
                }
            }
        }
    }
    let mut carried: Vec<proofs::MutantResult> = Vec::new();
    for result in reusable {
        if !run.contains(&result.mutant) && !carried.iter().any(|c| c.mutant == result.mutant) {
            // Its `observed_at` stays: the run that observed it, not this one.
            let mut result = result.clone();
            result.source = Some(provenance::CARRIED.to_owned());
            carried.push(result);
        }
    }
    let mut command = try_.to_vec();
    command.push(run.iter().cloned().collect::<Vec<_>>().join(","));
    ShipPlan {
        command,
        carried,
        stale,
        run,
        tools,
        why,
    }
}

/// `cargo tauten proofs extract`: run `[gate] extract` and report each
/// crate's translation. Exit 0 iff every crate translated
/// ([`proofs::extraction`]).
pub fn extract(ws: &Loaded, only: Option<&str>) -> Result<ExitCode> {
    let started = std::time::Instant::now();
    let run = run_extract(ws.root(), only)?;
    for (krate, seen) in &run.results {
        match seen {
            proofs::Extracted::Ok => println!("{krate}: translates"),
            proofs::Extracted::Failed(why) => println!("{krate}: does not translate: {why}"),
            proofs::Extracted::NotRun => match &run.missing {
                Some(why) => println!("{krate}: tool-missing: {why}"),
                None => println!("{krate}: not run"),
            },
        }
    }
    eprintln!(
        "tauten: extract {} in {}s",
        if run.admitted { "passed" } else { "failed" },
        started.elapsed().as_secs()
    );
    Ok(if run.admitted {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

/// `cargo tauten proofs try`: a partial gate over the selected mutants.
/// Prints each affected claim's outcome on this run, marked partial; never
/// writes `proofs/claims.json`. Exit 0 iff each of them is proved here.
pub fn try_run(ws: &Loaded, theorems: &[String], mutants: &[String]) -> Result<ExitCode> {
    let root = ws.root();
    let path = root.join(CLAIMS_TOML);
    let text = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let file = ClaimsFile::parse(&text)?;
    let Some(mut command) = file.gate.try_.clone() else {
        anyhow::bail!(
            "{CLAIMS_TOML} has no `[gate] try` command; the template's is \
             [\"sh\", \"proofs/run.sh\", \"python3\", \"proofs/gate.py\", \"--only-mutants\"]"
        );
    };
    let unknown = proofs::try_unknown(&file, theorems, mutants);
    if !unknown.is_empty() {
        anyhow::bail!(
            "nothing in {CLAIMS_TOML} declares {}: name theorems a claim states and mutants a claim lists or a `[[mutant]]` declares",
            unknown.join(", ")
        );
    }
    let (selected, affected) = proofs::try_selection(&file, theorems, mutants);
    if selected.is_empty() {
        anyhow::bail!(
            "no mutant selected: name theorems that claims state (--theorems) or mutants (--mutants)"
        );
    }
    command.push(selected.join(","));
    if !sites_admitted(root, &file) {
        return Ok(ExitCode::FAILURE);
    }
    let started = std::time::Instant::now();
    let mut report = run_gate(root, &command)?;
    if let Some(why) = report.preflight_refusal() {
        eprintln!("tauten: the gate refused before any proof stage: {why}");
        return Ok(ExitCode::FAILURE);
    }
    report.expected_direct = proofs::expected_direct(&file);
    report.alloc_module = alloc_module(root);
    let mut all = true;
    for claim in &affected {
        let (outcome, detail) = proofs::outcome(claim, &report);
        all = all && outcome == Outcome::Proved;
        println!(
            "PARTIAL {}: {} on mutants {}{}",
            claim.function,
            outcome.name(),
            claim.mutants.join(", "),
            detail.map(|d| format!(" ({d})")).unwrap_or_default()
        );
    }
    eprintln!(
        "tauten: PARTIAL run of {} mutant(s) in {}s; not recorded, and not a gate result: run `cargo tauten proofs` for that",
        selected.len(),
        started.elapsed().as_secs()
    );
    Ok(if all {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

/// The result of an extract-only run.
struct ExtractRun {
    admitted: bool,
    results: Vec<(String, proofs::Extracted)>,
    /// Why the tools did not run, when they did not.
    missing: Option<String>,
}

fn run_extract(root: &Path, only: Option<&str>) -> Result<ExtractRun> {
    let path = root.join(CLAIMS_TOML);
    let text = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let file = ClaimsFile::parse(&text)?;
    let Some(mut command) = file.gate.extract.clone() else {
        anyhow::bail!(
            "{CLAIMS_TOML} has no `[gate] extract` command; the template's is \
             [\"sh\", \"proofs/run.sh\", \"python3\", \"proofs/gate.py\", \"--extract-only\"]"
        );
    };
    let crates: Vec<String> = match only {
        Some(c) => {
            command.extend(["--crate".to_owned(), c.to_owned()]);
            vec![c.to_owned()]
        }
        None => file.gate.crates.clone(),
    };
    let report = run_gate(root, &command)?;
    let (admitted, results) = proofs::extraction(&crates, &report);
    let missing = report.not_started.clone().or_else(|| {
        report.events.iter().find_map(|e| match e {
            Event::Stage {
                stage,
                status,
                detail,
                ..
            } if stage == "tools" && status != "ok" => {
                Some(detail.clone().unwrap_or_else(|| status.clone()))
            }
            Event::Stage { .. }
            | Event::Theorem { .. }
            | Event::Total { .. }
            | Event::Subject { .. }
            | Event::Premises { .. }
            | Event::Establishes { .. }
            | Event::Tool { .. }
            | Event::Uses { .. }
            | Event::Mutant { .. } => None,
        })
    });
    Ok(ExtractRun {
        admitted,
        results,
        missing,
    })
}

/// TAU-K004 for `cargo tauten check --extract`: one error per proved crate
/// that does not translate, or that could not be translated (tool-missing
/// is never clean). Nothing when the project has no `proofs/claims.toml`.
pub fn extract_diagnostics(
    root: &Path,
    profile: &tauten_check::Profile,
) -> Result<Vec<Diagnostic>> {
    if !root.join(CLAIMS_TOML).is_file() {
        return Ok(Vec::new());
    }
    let Some(rule) = profile.rule("TAU-K004") else {
        return Ok(Vec::new());
    };
    let text = fs::read_to_string(root.join(CLAIMS_TOML))
        .with_context(|| format!("reading {CLAIMS_TOML}"))?;
    if ClaimsFile::parse(&text)?.gate.extract.is_none() {
        return Ok(vec![
            Diagnostic::for_rule(
                rule,
                tauten_check::Severity::Error,
                "workspace",
                None,
                format!("{CLAIMS_TOML} has no `[gate] extract` command, so the proved crates cannot be translated"),
            )
            .at(Some(CLAIMS_TOML.to_owned()), None, None),
        ]);
    }
    let run = run_extract(root, None)?;
    let mut out = Vec::new();
    for (krate, seen) in &run.results {
        let message = match seen {
            proofs::Extracted::Ok => continue,
            proofs::Extracted::Failed(why) => format!("`{krate}` does not translate: {why}"),
            proofs::Extracted::NotRun => match &run.missing {
                Some(why) => format!(
                    "`{krate}` was not translated (tool-missing: {why}); TAU-K004 is never clean without the toolchain"
                ),
                None => format!("`{krate}` was not translated: the run reported no result for it"),
            },
        };
        out.push(
            Diagnostic::for_rule(rule, tauten_check::Severity::Error, krate, None, message).at(
                Some(format!("{krate}/src/lib.rs")),
                None,
                None,
            ),
        );
    }
    if !run.admitted && out.is_empty() {
        out.push(Diagnostic::for_rule(
            rule,
            tauten_check::Severity::Error,
            "workspace",
            None,
            "the translation results were incomplete or repeated".to_owned(),
        ));
    }
    Ok(out)
}

/// The directory of a member crate, relative to the workspace root.
fn crate_dir(ws: &Loaded, krate: &str) -> Option<PathBuf> {
    let member = ws.model.members.iter().find(|m| m.name == krate)?;
    Some(
        Path::new(&member.manifest)
            .parent()
            .map_or_else(PathBuf::new, Path::to_path_buf),
    )
}

/// Every file under `dir`, skipping `target`, `__pycache__`, hidden entries
/// and `skip`.
fn files_under(
    root: &Path,
    dir: &Path,
    skip: &[&str],
    out: &mut Vec<(String, Vec<u8>)>,
) -> Result<()> {
    let full = root.join(dir);
    if !full.is_dir() {
        return Ok(());
    }
    let mut entries: Vec<_> = fs::read_dir(&full)
        .with_context(|| format!("reading {}", full.display()))?
        .collect::<Result<_, _>>()?;
    entries.sort_by_key(fs::DirEntry::file_name);
    for entry in entries {
        let name = entry.file_name().to_string_lossy().into_owned();
        let relative = dir.join(&name);
        let key = relative.to_string_lossy().replace('\\', "/");
        if name.starts_with('.')
            || name == "target"
            || name == "__pycache__"
            || skip.contains(&key.as_str())
        {
            continue;
        }
        if entry.file_type()?.is_dir() {
            files_under(root, &relative, skip, out)?;
        } else {
            let bytes = fs::read(entry.path()).with_context(|| format!("reading {}", key))?;
            out.push((key, bytes));
        }
    }
    Ok(())
}

/// `krate` and every workspace member it depends on, transitively (their
/// sources are translated with it).
fn with_workspace_deps<'a>(ws: &'a Loaded, krate: &'a str) -> Vec<&'a str> {
    let mut found = vec![krate];
    let mut index = 0;
    while let Some(&name) = found.get(index) {
        if let Some(member) = ws.model.members.iter().find(|m| m.name == name) {
            for dep in &member.workspace_deps {
                if !found.contains(&dep.as_str()) {
                    found.push(dep);
                }
            }
        }
        index = index.saturating_add(1);
    }
    found
}

/// `text` without its `version = ..` lines: a release bump does not change
/// what extraction sees, and must not stale every claim. (Kernel crates
/// have no external dependencies whose version could matter.)
fn without_versions(text: &str) -> String {
    text.lines()
        .filter(|line| {
            line.trim_start()
                .strip_prefix("version")
                .is_none_or(|rest| !rest.trim_start().starts_with('='))
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// Root files that change what extraction sees.
const WORKSPACE_FILES: &[&str] = &["Cargo.toml", "rust-toolchain", "rust-toolchain.toml"];

/// Per claimed crate: the fingerprint of the crate's directory, the
/// directories of the workspace members it depends on, the workspace
/// manifest and toolchain pin, and the proofs
/// directory (theorems, extraction, scripts, claims.toml; not the
/// recorded claims.json), as the gate sees them.
fn fingerprints(ws: &Loaded, file: &ClaimsFile) -> Result<BTreeMap<String, String>> {
    let crates: Vec<&str> = file.claim.iter().map(|c| c.krate.as_str()).collect();
    current_fingerprints(ws, &crates)
}

fn current_fingerprints(ws: &Loaded, crates: &[&str]) -> Result<BTreeMap<String, String>> {
    let root = ws.root();
    let mut shared = Vec::new();
    files_under(root, Path::new("proofs"), &[CLAIMS_JSON], &mut shared)?;
    // Extraction also reads the workspace manifest (edition, lints,
    // profiles) and the toolchain pin.
    for name in WORKSPACE_FILES {
        let path = root.join(name);
        if path.is_file() {
            let text = fs::read_to_string(&path).with_context(|| format!("reading {name}"))?;
            shared.push(((*name).to_owned(), without_versions(&text).into_bytes()));
        }
    }
    let mut out = BTreeMap::new();
    for &krate in crates {
        if out.contains_key(krate) {
            continue;
        }
        let mut files = shared.clone();
        for member in with_workspace_deps(ws, krate) {
            if let Some(dir) = crate_dir(ws, member) {
                files_under(root, &dir, &[], &mut files)?;
            }
        }
        out.insert(krate.to_owned(), proofs::fingerprint(&files));
    }
    Ok(out)
}

/// A claim's identity in the record and in `claims.toml`.
/// A claim's identity in `claims.toml`: crate, file and function.
type ClaimKey = (String, String, String);

/// One input map per claim, by claim.
type InputsByClaim = BTreeMap<ClaimKey, BTreeMap<String, String>>;

fn claim_key(claim: &proofs::Claim) -> ClaimKey {
    (
        claim.krate.clone(),
        claim.file.clone(),
        claim.function.clone(),
    )
}

/// The fingerprint of one named input's bytes.
fn print(key: &str, bytes: &[u8]) -> String {
    proofs::fingerprint(&[(key.to_owned(), bytes.to_vec())])
}

/// Top-level directories of a crate that the translation does not read.
const NOT_TRANSLATED: &[&str] = &["tests", "benches", "examples"];

/// Whether Rust source names a file outside the module tree it can be
/// scanned from: `#[path]`, `include!`, `include_str!`, `include_bytes!`.
/// Over-approximates (a comment or string matches too), which only widens
/// the bound set.
fn escapes(text: &str) -> bool {
    ["#[path", "include!", "include_str!", "include_bytes!"]
        .iter()
        .any(|needle| text.contains(needle))
}

/// `rust:` and `manifest:` inputs of `krate` and the workspace members it
/// depends on: every `.rs` file except under `tests/`, `benches/` and
/// `examples/`, unless one of them escapes the scan, then every file of the
/// crate directory (as the crate-level fingerprint binds it).
fn rust_inputs(ws: &Loaded, krate: &str) -> Result<BTreeMap<String, String>> {
    let root = ws.root();
    let mut out = BTreeMap::new();
    for member in with_workspace_deps(ws, krate) {
        let Some(dir) = crate_dir(ws, member) else {
            continue;
        };
        let mut files = Vec::new();
        files_under(root, &dir, &[], &mut files)?;
        let prefix = if dir.as_os_str().is_empty() {
            String::new()
        } else {
            format!("{}/", dir.to_string_lossy().replace('\\', "/"))
        };
        let below = |key: &str| key.strip_prefix(prefix.as_str()).unwrap_or(key).to_owned();
        let translated = |key: &str| {
            let rel = below(key);
            let first = rel.split('/').next().unwrap_or("");
            !(rel.contains('/') && NOT_TRANSLATED.contains(&first))
        };
        let rust: Vec<&(String, Vec<u8>)> = files
            .iter()
            .filter(|(key, _)| key.ends_with(".rs") && translated(key))
            .collect();
        let whole = rust
            .iter()
            .any(|(_, bytes)| escapes(&String::from_utf8_lossy(bytes)));
        for (key, bytes) in &files {
            if below(key) == "Cargo.toml" {
                let text = String::from_utf8_lossy(bytes);
                out.insert(
                    format!("manifest:{key}"),
                    print(key, without_versions(&text).as_bytes()),
                );
            } else if whole || (key.ends_with(".rs") && translated(key)) {
                out.insert(format!("rust:{key}"), print(key, bytes));
            }
        }
    }
    Ok(out)
}

/// The inputs every claim shares: the gate, the workspace manifest, the
/// non-Lean, non-Markdown files of `proofs/` other than the registry and its
/// record (gate scripts, image pin, lakefile).
fn shared_check_inputs(ws: &Loaded, file: &ClaimsFile) -> Result<BTreeMap<String, String>> {
    let root = ws.root();
    let mut out = BTreeMap::new();
    out.insert(
        "gate".to_owned(),
        print("gate", format!("{:?}", file.gate).as_bytes()),
    );
    for name in WORKSPACE_FILES {
        if let Ok(text) = fs::read_to_string(root.join(name)) {
            out.insert(
                format!("manifest:{name}"),
                print(name, without_versions(&text).as_bytes()),
            );
        }
    }
    for (key, bytes) in proofs_support_files(root)? {
        out.insert(format!("proofs:{key}"), print(&key, &bytes));
    }
    Ok(out)
}

/// The `check_inputs` of every claim of `file`, in its order: what `check`
/// binds a claim's subsumption to (RFC check-time-freshness). `inputs` are
/// the claims' ship inputs ([`proofs::inputs::claim_inputs`]). An inherited
/// claim has none.
fn check_inputs(
    ws: &Loaded,
    file: &ClaimsFile,
    inputs: &[BTreeMap<String, String>],
) -> Result<Vec<BTreeMap<String, String>>> {
    let shared = shared_check_inputs(ws, file)?;
    let mut by_crate: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    let mut out = Vec::new();
    for (claim, ship) in file.claim.iter().zip(inputs) {
        if claim.inherit.is_some() {
            out.push(BTreeMap::new());
            continue;
        }
        if !by_crate.contains_key(&claim.krate) {
            by_crate.insert(claim.krate.clone(), rust_inputs(ws, &claim.krate)?);
        }
        let mut map = shared.clone();
        if let Some(rust) = by_crate.get(&claim.krate) {
            map.extend(rust.iter().map(|(k, v)| (k.clone(), v.clone())));
        }
        map.extend(proofs::inputs::recordable(ship));
        let canonical = serde_json::to_string(claim)?;
        map.insert("claim".to_owned(), print("claim", canonical.as_bytes()));
        out.push(map);
    }
    Ok(out)
}

/// The current `check_inputs` of every claim of the working tree's
/// `proofs/claims.toml`, by claim; empty when it is missing or unreadable
/// (then no version 2 record is fresh).
fn current_check_inputs(ws: &Loaded) -> Result<InputsByClaim> {
    let root = ws.root();
    let Ok(text) = fs::read_to_string(root.join(CLAIMS_TOML)) else {
        return Ok(BTreeMap::new());
    };
    let Ok(file) = ClaimsFile::parse(&text) else {
        return Ok(BTreeMap::new());
    };
    let changed = changed_of(
        committed_record(root)
            .ok()
            .flatten()
            .as_ref()
            .and_then(RecordFile::result),
    );
    let sources = read_sources(root, &file, changed)?;
    let index = proofs::inputs::Index::new(&sources.borrow());
    let inputs: Vec<BTreeMap<String, String>> = file
        .claim
        .iter()
        .map(|claim| proofs::inputs::claim_inputs(claim, &sources.borrow(), &index))
        .collect();
    let maps = check_inputs(ws, &file, &inputs)?;
    Ok(file.claim.iter().map(claim_key).zip(maps).collect())
}

/// The committed `proofs/claims.json`, if present: a gate result or a
/// pending merge record (#50).
fn committed_record(root: &Path) -> Result<Option<RecordFile>> {
    let path = root.join(CLAIMS_JSON);
    if !path.is_file() {
        return Ok(None);
    }
    let text = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    RecordFile::parse(&text)
        .map(Some)
        .map_err(|e| anyhow::anyhow!("parsing {}: {e}", path.display()))
}

/// Print one TAU-R002 line per unexcused weakening; `against` names the
/// record compared with (empty for the committed one).
fn report_weakened(found: &proofs::Conservation, against: &str) {
    for (_, f, function, kind, name) in &found.weakened {
        let change = match kind {
            proofs::AmendKind::Assumption => "gain assumption",
            proofs::AmendKind::Theorem => "lose theorem",
            proofs::AmendKind::Mutant => "lose mutant",
        };
        eprintln!(
            "tauten: TAU-R002: {f}: claim `{function}` would {change} `{name}`{against} without an `[[amend]]` entry"
        );
    }
}

/// `git` in `root`: its trimmed standard output, or `None` if it failed.
fn git(root: &Path, args: &[&str]) -> Option<String> {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .output()
        .ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

/// The gate result `proofs/claims.json` held at commit `oid`.
fn parent_record(root: &Path, oid: &str) -> Result<Record> {
    let Some(text) = git(root, &["show", &format!("{oid}:{CLAIMS_JSON}")]) else {
        anyhow::bail!("commit {oid} has no readable {CLAIMS_JSON}");
    };
    match RecordFile::parse(&text) {
        Ok(RecordFile::Result(record)) => Ok(record),
        Ok(RecordFile::Pending(_)) => anyhow::bail!(
            "{CLAIMS_JSON} at {oid} is itself a pending merge record; run its gate first"
        ),
        Err(e) => anyhow::bail!("parsing {CLAIMS_JSON} at {oid}: {e}"),
    }
}

/// TAU-R002 of `file` against each parent's record, decided together by
/// [`proofs::parents_conserved`]; prints every weakening.
fn parents_conserve(root: &Path, file: &ClaimsFile, parents: &[String]) -> Result<bool> {
    let mut found = Vec::new();
    for oid in parents {
        let record = parent_record(root, oid)?;
        let declared: Vec<&proofs::Claim> = record.claims.iter().map(|c| &c.claim).collect();
        let conserved = proofs::conservation_of(file, &declared);
        report_weakened(&conserved, &format!(" (recorded at parent {oid})"));
        found.push(conserved);
    }
    Ok(proofs::parents_conserved(&found))
}

/// Why a gate run may not replace a pending merge record, if it may not:
/// it must check a snapshot of the merge commit the record names (its two
/// parents, in order), and the resolved claims must still conserve both
/// parents' obligations. A hand-written pending file is not promoted just
/// because it parses.
/// Whether every `[[mutant]]` of `file` applies to the bytes under `root`
/// the gate will mutate ([`proofs::mutant_sites`]); prints each problem.
/// All of them are checked, at every level: a reused kill of a mutant whose
/// site is gone would be a result no full run could give.
fn sites_admitted(root: &Path, file: &ClaimsFile) -> bool {
    let read = |rel: &str| fs::read_to_string(root.join(rel)).ok();
    let problems = proofs::mutant_sites(file, &read);
    for p in &problems {
        eprintln!("tauten: {p}");
    }
    problems.is_empty()
}

/// Why a result of `file` could not replace the committed record, as far
/// as that is known without running the gate: an unexcused weakening
/// (TAU-R002, reported line by line), or a pending merge record this run
/// may not replace. Whether every claim passes is known only after it.
fn recording_refused(
    root: &Path,
    file: &ClaimsFile,
    committed: &RecordFile,
    commit: Option<&str>,
) -> Result<Option<String>> {
    let found = proofs::conservation_of(file, &committed.declared());
    if !found.weakened.is_empty() {
        report_weakened(&found, "");
        return Ok(Some("a recorded claim would be weakened".to_owned()));
    }
    if let RecordFile::Pending(pending) = committed
        && let Some(why) = promotion_refused(root, file, pending, commit)?
    {
        return Ok(Some(format!("{why}; the pending merge record is kept")));
    }
    Ok(None)
}

fn promotion_refused(
    root: &Path,
    file: &ClaimsFile,
    pending: &proofs::Pending,
    commit: Option<&str>,
) -> Result<Option<String>> {
    let Some(commit) = commit else {
        return Ok(Some(
            "a pending merge record is replaced only by a gate on a snapshot of the merge commit (run without --live)".to_owned(),
        ));
    };
    let parents: Vec<String> = ["^1", "^2"]
        .iter()
        .filter_map(|n| {
            git(
                root,
                &["rev-parse", "--verify", "-q", &format!("{commit}{n}")],
            )
        })
        .collect();
    if parents != pending.parents {
        return Ok(Some(format!(
            "commit {commit} is not the merge of {} the pending record names",
            pending.parents.join(" and ")
        )));
    }
    if !parents_conserve(root, file, &pending.parents)? {
        return Ok(Some(
            "the resolved claims weaken a parent's obligations".to_owned(),
        ));
    }
    Ok(None)
}

/// TAU-R002: `proofs/claims.toml` against the committed
/// `proofs/claims.json`, when both exist.
/// Applied after the lint baseline, so a baseline can never absorb it.
pub fn conservation(root: &Path, profile: &tauten_check::Profile) -> Result<Vec<Diagnostic>> {
    let toml_path = root.join(CLAIMS_TOML);
    if !toml_path.is_file() {
        return Ok(Vec::new());
    }
    let Some(record) = committed_record(root)? else {
        return Ok(Vec::new());
    };
    let text = fs::read_to_string(&toml_path)
        .with_context(|| format!("reading {}", toml_path.display()))?;
    let file = ClaimsFile::parse(&text)?;
    // A pending merge record's registry is the baseline until its gate runs.
    let found = proofs::conservation_of(&file, &record.declared());
    Ok(proofs::conservation_diagnostics(profile, &file, &found))
}

/// The recorded claims and whether each is fresh, if `proofs/claims.json`
/// exists.
pub struct RecordedProofs {
    record: Record,
    fresh: Vec<bool>,
    /// One verdict per claim the record holds for this workspace (an
    /// inherited claim is the dependency's, not this record's to keep fresh).
    verdicts: Vec<proofs::Verdict>,
    functions: BTreeMap<String, Vec<FunctionSpan>>,
    /// The working tree's vendored `TautenAlloc.lean` ([`alloc_module`]).
    alloc_module: Option<Vec<u8>>,
}

/// The project's vendored `TautenAlloc.lean`: the contents of the one file of
/// that name under `proofs/` (not in `.lake`, `Extracted` or `target`), or
/// `None` when there is none or more than one. Whether it is tauten's own is
/// decided by [`proofs::admitted`].
#[must_use]
pub fn alloc_module(root: &Path) -> Option<Vec<u8>> {
    fn walk(dir: &Path, depth: usize, found: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let Ok(kind) = entry.file_type() else {
                continue;
            };
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if kind.is_dir() && depth < 4 && !matches!(&*name, ".lake" | "Extracted" | "target") {
                walk(&entry.path(), depth.saturating_add(1), found);
            } else if kind.is_file() && name == proofs::ALLOC_MODULE_FILE {
                found.push(entry.path());
            }
        }
    }
    let mut found = Vec::new();
    walk(&root.join("proofs"), 0, &mut found);
    match found.as_slice() {
        [only] => fs::read(only).ok(),
        _ => None,
    }
}

/// Read `proofs/claims.json`, if present, and decide for each claim whether
/// it is still about the current sources: by its `check_inputs` (format
/// version 2), recomputed from the working tree, or by the crate-level
/// fingerprint (version 1).
pub fn load(ws: &Loaded) -> Result<Option<RecordedProofs>> {
    let path = ws.root().join(CLAIMS_JSON);
    if !path.is_file() {
        return Ok(None);
    }
    let text = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let record = match RecordFile::parse(&text) {
        Ok(RecordFile::Result(record)) => record,
        // A pending merge is not evidence: it subsumes nothing.
        Ok(RecordFile::Pending(_)) => return Ok(None),
        Err(e) => anyhow::bail!("parsing {}: {e}", path.display()),
    };
    let crates: Vec<&str> = record
        .claims
        .iter()
        .map(|c| c.claim.krate.as_str())
        .collect();
    let current = current_fingerprints(ws, &crates)?;
    let now = if record.claims.iter().any(|c| !c.check_inputs.is_empty()) {
        current_check_inputs(ws)?
    } else {
        BTreeMap::new()
    };
    let mut fresh = Vec::new();
    let mut verdicts = Vec::new();
    for c in &record.claims {
        let key = claim_key(&c.claim);
        let inputs = now.get(&key);
        let is_fresh = proofs::check_fresh(c, inputs, &current);
        fresh.push(is_fresh);
        if c.claim.inherit.is_some() {
            continue;
        }
        verdicts.push(proofs::Verdict {
            function: c.claim.function.clone(),
            fresh: is_fresh,
            moved: (!is_fresh && !c.check_inputs.is_empty())
                .then(|| proofs::first_moved(&c.check_inputs, inputs))
                .flatten(),
        });
    }
    let mut functions = BTreeMap::new();
    for claim in &record.claims {
        let file = &claim.claim.file;
        if functions.contains_key(file) {
            continue;
        }
        let source = ws
            .model
            .members
            .iter()
            .flat_map(|m| &m.sources)
            .find(|s| &s.path == file);
        if let Some(source) = source {
            functions.insert(file.clone(), proofs::functions(&source.text));
        }
    }
    Ok(Some(RecordedProofs {
        record,
        fresh,
        verdicts,
        functions,
        alloc_module: alloc_module(ws.root()),
    }))
}

impl RecordedProofs {
    /// Whether every claim of the record is about the current sources.
    #[must_use]
    pub fn all_fresh(&self) -> bool {
        proofs::all_fresh(&self.verdicts)
    }

    /// How many claims of the record are fresh.
    #[must_use]
    pub fn fresh_count(&self) -> usize {
        self.verdicts.iter().filter(|v| v.fresh).count()
    }

    /// TAU-R003, when some claim's record is stale.
    #[must_use]
    pub fn stale(&self, profile: &tauten_check::Profile) -> Option<Diagnostic> {
        proofs::stale_record(profile, &self.verdicts, self.record.commit.as_deref())
    }
}

/// Mark the findings a fresh proof subsumes.
pub fn subsume(diags: Vec<Diagnostic>, loaded: Option<&RecordedProofs>) -> Vec<Diagnostic> {
    let Some(loaded) = loaded else {
        return diags;
    };
    let recorded: Vec<Recorded<'_>> = loaded
        .record
        .claims
        .iter()
        .zip(&loaded.fresh)
        .map(|(record, &fresh)| Recorded {
            record,
            fresh,
            admitted: proofs::admitted(&record.claim, loaded.alloc_module.as_deref()),
        })
        .collect();
    proofs::subsume(diags, &recorded, &loaded.functions)
}

/// `cargo tauten proofs reconcile` (#50): in a two-parent merge whose
/// human-authored conflicts are resolved, check the resolved claims against
/// both parents' records, regenerate the declared extraction, and write a
/// pending merge record. It never stages, commits, or edits a hand-written
/// file; only the extraction outputs and `proofs/claims.json` change, and the
/// result is pending, not proved, until a gate runs on the merge commit.
pub fn reconcile(ws: &Loaded, entry_name: Option<&str>) -> Result<ExitCode> {
    let root = ws.root();
    // The merge: HEAD and exactly one MERGE_HEAD.
    let merge_head = git(root, &["rev-parse", "--git-path", "MERGE_HEAD"])
        .map(|p| root.join(p))
        .filter(|p| p.is_file());
    let Some(merge_head) = merge_head else {
        anyhow::bail!(
            "no merge in progress: run reconcile in a two-parent merge, after resolving and staging the human-authored conflicts"
        );
    };
    let heads: Vec<String> = fs::read_to_string(&merge_head)
        .with_context(|| format!("reading {}", merge_head.display()))?
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_owned)
        .collect();
    let [second] = heads.as_slice() else {
        anyhow::bail!(
            "reconcile supports a two-parent merge; this one has {} merge heads",
            heads.len().saturating_add(1)
        );
    };
    let Some(first) = git(root, &["rev-parse", "--verify", "HEAD"]) else {
        anyhow::bail!("cannot read HEAD");
    };
    if &first == second {
        anyhow::bail!("the merge's parents are the same commit");
    }
    let parents = vec![first.clone(), second.clone()];

    // The declared extraction, unambiguously.
    let entries = crate::generated::entries(root)?;
    let candidates: Vec<&tauten_check::generated::Entry> = entries
        .iter()
        .filter(|e| !e.outputs.is_empty())
        .filter(|e| match entry_name {
            Some(name) => e.name == name,
            None => e
                .outputs
                .iter()
                .any(|o| o == EXTRACTED || o.starts_with(&format!("{EXTRACTED}/"))),
        })
        .collect();
    let [entry] = candidates.as_slice() else {
        anyhow::bail!(
            "reconcile needs exactly one [[workspace.metadata.tauten.generated]] entry with `outputs` producing {EXTRACTED} (or name one with --generated); found {}",
            candidates.len()
        );
    };

    // Only generated outputs and the record may still be unmerged.
    let under = |path: &str| {
        path == CLAIMS_JSON
            || entry
                .outputs
                .iter()
                .any(|o| path == o || path.starts_with(&format!("{o}/")))
    };
    let unmerged = git(root, &["diff", "--name-only", "--diff-filter=U"]).unwrap_or_default();
    let human: Vec<&str> = unmerged
        .lines()
        .filter(|p| !p.is_empty() && !under(p))
        .collect();
    if !human.is_empty() {
        anyhow::bail!(
            "resolve and stage these conflicts first (reconcile only regenerates {} and {CLAIMS_JSON}): {}",
            entry.outputs.join(", "),
            human.join(", ")
        );
    }

    // Both parents' obligations, in the resolved claims.
    let path = root.join(CLAIMS_TOML);
    let text = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let file = ClaimsFile::parse(&text)?;
    if !parents_conserve(root, &file, &parents)? {
        eprintln!(
            "tauten: not reconciling: the resolved {CLAIMS_TOML} weakens a parent's obligations (add a reasoned [[amend]] if intended)"
        );
        return Ok(ExitCode::FAILURE);
    }

    // Regenerate in scratch before touching the checkout.
    let (scratch, produced) = match crate::generated::produce(root, entry, &[CLAIMS_JSON])? {
        Ok(found) => found,
        Err(why) => anyhow::bail!("regenerating `{}` failed: {why}", entry.name),
    };
    let mut committed = BTreeMap::new();
    for out in &entry.outputs {
        crate::generated::files_under(root, out, &mut committed)?;
    }
    let changed = match tauten_check::generated::compare(&entry.outputs, &committed, &produced) {
        tauten_check::generated::Outcome::Same => Vec::new(),
        tauten_check::generated::Outcome::Drift(paths) => paths,
        tauten_check::generated::Outcome::Missing(paths) => {
            anyhow::bail!(
                "regenerating `{}` produced no {}",
                entry.name,
                paths.join(", ")
            )
        }
        tauten_check::generated::Outcome::Failed(why) => anyhow::bail!("{why}"),
    };

    // The pending record first, then the regenerated outputs: an
    // interruption leaves the record pending, and a rerun finishes.
    let pending = proofs::Pending {
        version: 2,
        state: proofs::PENDING_MERGE.to_owned(),
        parents: parents.clone(),
        registry: file.claim.clone(),
    };
    let mut json = serde_json::to_string_pretty(&pending)?;
    json.push('\n');
    let target = root.join(CLAIMS_JSON);
    fs::write(&target, json).with_context(|| format!("writing {}", target.display()))?;
    for out in &entry.outputs {
        let dest = root.join(out);
        if dest.is_dir() {
            fs::remove_dir_all(&dest).with_context(|| format!("clearing {}", dest.display()))?;
        } else if dest.is_file() {
            fs::remove_file(&dest).with_context(|| format!("clearing {}", dest.display()))?;
        }
    }
    for (rel, bytes) in &produced {
        let dest = root.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&dest, bytes).with_context(|| format!("writing {}", dest.display()))?;
    }
    drop(scratch);

    eprintln!(
        "tauten: reconciled the merge of {first} and {second}: {} regenerated path(s) changed",
        changed.len()
    );
    for path in &changed {
        println!("{path}");
    }
    println!("{CLAIMS_JSON}");
    eprintln!(
        "tauten: {CLAIMS_JSON} is pending, not proved: stage the paths above, commit the merge, then run `cargo tauten proofs --level ship` on the merge commit"
    );
    Ok(ExitCode::SUCCESS)
}

/// Check-time freshness per claim (RFC 2026-11-28-check-time-freshness): one
/// scratch copy of `fixtures/proofs-subsume` per edit, whose record is
/// upgraded to version 2 with the same scanner the recorder uses, then the
/// edit, then the verdicts `check` would reach.
#[cfg(test)]
mod freshness {
    use super::*;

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

    /// A scratch copy, removed on drop.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new(name: &str) -> Self {
            let dir = std::env::temp_dir()
                .join(format!("tauten-freshness-{}-{name}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            copy(&fixture(), &dir);
            Self(dir)
        }

        fn path(&self, rel: &str) -> PathBuf {
            self.0.join(rel)
        }

        fn edit(&self, rel: &str, f: impl FnOnce(String) -> String) {
            let path = self.path(rel);
            let text = fs::read_to_string(&path).expect("read");
            fs::write(&path, f(text)).expect("write");
        }

        fn write(&self, rel: &str, text: &str) {
            let path = self.path(rel);
            fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
            fs::write(path, text).expect("write");
        }

        fn ws(&self) -> Loaded {
            crate::workspace::load(Some(&self.0.join("Cargo.toml")), &[]).expect("load")
        }

        /// Rewrite the record as a version 2 record for the tree as it is.
        fn record(&self) {
            let ws = self.ws();
            let path = self.path("proofs/claims.json");
            let mut record =
                Record::parse(&fs::read_to_string(&path).expect("read")).expect("record");
            let now = current_check_inputs(&ws).expect("inputs");
            for c in &mut record.claims {
                c.check_inputs = now.get(&claim_key(&c.claim)).cloned().unwrap_or_default();
            }
            record.version = 2;
            fs::write(&path, serde_json::to_string_pretty(&record).expect("json")).expect("write");
        }

        /// function -> whether its record is fresh now.
        fn fresh(&self) -> BTreeMap<String, bool> {
            let loaded = load(&self.ws()).expect("load").expect("a record");
            loaded
                .verdicts
                .into_iter()
                .map(|v| (v.function, v.fresh))
                .collect()
        }

        /// The crate-level fingerprint, as before version 2.
        fn crate_fingerprint(&self) -> String {
            current_fingerprints(&self.ws(), &["sub-kernel"])
                .expect("fingerprints")
                .remove("sub-kernel")
                .expect("sub-kernel")
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    const FUNCTIONS: [&str; 7] = [
        "add_capped",
        "first_or_zero",
        "double",
        "latest",
        "copy_all",
        "bump_all",
        "append_deref",
    ];

    fn all(fresh: bool) -> BTreeMap<String, bool> {
        FUNCTIONS.iter().map(|f| ((*f).to_owned(), fresh)).collect()
    }

    /// An edit and what it must do: `Some(true)` leaves every claim fresh,
    /// `Some(false)` stales every claim, `None` is decided by the test.
    struct Case {
        name: &'static str,
        /// Applied after the version 2 record was written.
        edit: fn(&Scratch),
        fresh: bool,
        /// Input classes the old crate-level fingerprint binds and the new
        /// rule does not: only these may make "fresh" differ from it.
        excluded: bool,
    }

    const CASES: &[Case] = &[
        Case {
            name: "a test file is added under tests/",
            edit: |s| s.write("sub-kernel/tests/extra.rs", "#[test]\nfn t() {}\n"),
            fresh: true,
            excluded: true,
        },
        Case {
            name: "a comment in claims.toml",
            edit: |s| s.edit("proofs/claims.toml", |t| format!("{t}\n# a note\n")),
            fresh: true,
            excluded: true,
        },
        Case {
            name: "documentation under proofs/",
            edit: |s| s.write("proofs/NOTES.md", "notes\n"),
            fresh: true,
            excluded: true,
        },
        Case {
            name: "a version bump in a manifest",
            edit: |s| {
                s.edit("Cargo.toml", |t| {
                    t.replace("version = \"0.0.0\"", "version = \"0.0.1\"")
                })
            },
            fresh: true,
            excluded: false,
        },
        Case {
            name: "a source edit",
            edit: |s| {
                s.edit("sub-kernel/src/lib.rs", |t| {
                    t.replace("u32::MAX } else", "u32::MAX - 0 } else")
                });
            },
            fresh: false,
            excluded: false,
        },
        Case {
            name: "a new source file",
            edit: |s| s.write("sub-kernel/src/extra.rs", "pub fn f() {}\n"),
            fresh: false,
            excluded: false,
        },
        Case {
            name: "a gate script",
            edit: |s| s.edit("proofs/gate.py", |t| format!("{t}\n# changed\n")),
            fresh: false,
            excluded: false,
        },
        Case {
            name: "the gate table",
            edit: |s| {
                s.edit("proofs/claims.toml", |t| {
                    t.replace("sh\", \"proofs/run.sh", "sh\", \"proofs/other.sh")
                })
            },
            fresh: false,
            excluded: false,
        },
        Case {
            name: "a proof file",
            edit: |s| {
                s.edit("proofs/Proofs/SubKernel.lean", |t| {
                    format!("{t}\n-- edited\n")
                })
            },
            fresh: false,
            excluded: false,
        },
        Case {
            name: "the toolchain pin",
            edit: |s| s.edit("proofs/lean-toolchain", |t| format!("{t}# pin\n")),
            fresh: false,
            excluded: false,
        },
        Case {
            name: "a manifest dependency",
            edit: |s| {
                s.edit("sub-kernel/Cargo.toml", |t| {
                    format!("{t}\n[package.metadata.charon]\nstart_from = [\"x\"]\n")
                });
            },
            fresh: false,
            excluded: false,
        },
    ];

    #[test]
    fn each_input_class_stales_or_not() {
        for case in CASES {
            let scratch = Scratch::new("class");
            scratch.record();
            assert_eq!(
                scratch.fresh(),
                all(true),
                "{}: fresh before the edit",
                case.name
            );
            let before = scratch.crate_fingerprint();
            (case.edit)(&scratch);
            assert_eq!(scratch.fresh(), all(case.fresh), "{}", case.name);
            // The property: whenever the new rule says fresh and the old
            // crate-level fingerprint moved, the edit was to an excluded
            // input.
            let moved = scratch.crate_fingerprint() != before;
            if case.fresh && moved {
                assert!(
                    case.excluded,
                    "{}: fresh but the old fingerprint moved",
                    case.name
                );
            }
        }
    }

    #[test]
    fn a_retired_amend_stales_nothing() {
        let scratch = Scratch::new("amend");
        scratch.edit("proofs/claims.toml", |t| {
            format!(
                "{t}\n[[amend]]\nfile = \"sub-kernel/src/lib.rs\"\nfunction = \"double\"\nkind = \"mutant\"\nname = \"quadruple\"\nreason = \"temporary\"\n"
            )
        });
        scratch.record();
        // The amendment is spent: the next recording run removes it.
        scratch.edit("proofs/claims.toml", |t| {
            let at = t.find("\n[[amend]]").expect("amend");
            t[..at].to_owned()
        });
        assert_eq!(scratch.fresh(), all(true));
    }

    #[test]
    fn another_claims_entry_stales_only_itself() {
        let scratch = Scratch::new("entry");
        scratch.record();
        scratch.edit("proofs/claims.toml", |t| {
            t.replace(
                "subsumes = [\"TAU-P003\"]",
                "subsumes = [\"TAU-P003\", \"TAU-N001\"]",
            )
        });
        let mut want = all(true);
        want.insert("first_or_zero".to_owned(), false);
        assert_eq!(scratch.fresh(), want);
    }

    #[test]
    fn a_path_escape_binds_the_whole_crate_directory() {
        let scratch = Scratch::new("escape");
        scratch.edit("sub-kernel/src/lib.rs", |t| {
            format!("{t}\n#[path = \"../tests/extra.rs\"]\nmod extra;\n")
        });
        scratch.write("sub-kernel/tests/extra.rs", "pub fn f() {}\n");
        scratch.record();
        assert_eq!(scratch.fresh(), all(true));
        scratch.write("sub-kernel/tests/extra.rs", "pub fn f() { /* edited */ }\n");
        assert_eq!(scratch.fresh(), all(false), "the included file is an input");
    }

    #[test]
    fn a_version_1_record_is_decided_by_the_crate_fingerprint() {
        let scratch = Scratch::new("v1");
        // A version 1 record has a fingerprint of its own tree and no
        // `check_inputs`: an edit anywhere in the crate directory makes it
        // stale, including a test file the new rule would ignore.
        let path = scratch.path("proofs/claims.json");
        let mut record: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&path).expect("read")).expect("json");
        record["version"] = 1.into();
        for claim in record["claims"].as_array_mut().expect("claims") {
            claim.as_object_mut().expect("claim").remove("check_inputs");
        }
        fs::write(&path, serde_json::to_string_pretty(&record).expect("json")).expect("write");
        let before = scratch.fresh();
        scratch.write("sub-kernel/tests/extra.rs", "#[test]\nfn t() {}\n");
        let after = scratch.fresh();
        assert!(before.values().all(|f| *f), "{before:?}");
        assert!(after.values().all(|f| !*f), "{after:?}");
    }

    #[test]
    fn no_claims_toml_stales_a_version_2_record() {
        let scratch = Scratch::new("no-toml");
        scratch.record();
        fs::remove_file(scratch.path("proofs/claims.toml")).expect("remove");
        assert_eq!(scratch.fresh(), all(false));
    }
}

/// The level `proofs --check-record --require-level` asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum Required {
    /// A full-level record whose every mutant result was observed by it.
    Full,
    /// A record of either level whose every result has a known origin.
    Ship,
}

/// `cargo tauten proofs --check-record [--require-level L]` (#85): whether
/// the committed `proofs/claims.json` is present, conserved, fresh, proved
/// and, when asked, of the required level. Read-only: no gate, no process,
/// and the record is not touched. Exit 0 when every control passes, 1 when
/// one does not; an unreadable record or workspace is an error (2).
///
/// The five controls are observed here and decided by the proved
/// [`provenance::admitted`] (`control::admit`); the level is the proved
/// `provenance::meets`.
pub fn check_record(ws: &Loaded, require: Option<Required>) -> Result<ExitCode> {
    let root = ws.root();
    let mut controls: Vec<provenance::Control> = Vec::new();
    let committed = committed_record(root)?;
    let record = match &committed {
        Some(RecordFile::Result(record)) => Some(record),
        Some(RecordFile::Pending(_)) | None => None,
    };
    controls.push(provenance::Control {
        name: "present",
        passed: record.is_some(),
    });
    let Some(record) = record else {
        let why = if committed.is_some() {
            "is a pending merge record, not a result"
        } else {
            "does not exist"
        };
        println!("record: {CLAIMS_JSON} {why}");
        return Ok(ExitCode::FAILURE);
    };
    let file = read_claims(root)?;
    let weakened = proofs::conservation(&file, record).weakened;
    controls.push(provenance::Control {
        name: "conserved",
        passed: weakened.is_empty(),
    });
    let loaded = load(ws)?;
    let fresh_now = loaded.as_ref().is_some_and(RecordedProofs::all_fresh);
    controls.push(provenance::Control {
        name: "fresh",
        passed: fresh_now,
    });
    let proved = proofs::records_pass(&record.claims);
    controls.push(provenance::Control {
        name: "proved",
        passed: proved,
    });
    let level = record.level.as_deref().unwrap_or("unknown");
    let tool = record.tool.as_ref().map_or_else(
        || "an unknown tool".to_owned(),
        |t| format!("{} {}", t.name, t.version),
    );
    let at = record
        .commit
        .as_deref()
        .map_or(String::new(), |c| format!(" at {}", provenance::short(c)));
    println!("record: {CLAIMS_JSON}{at}, {tool}, level {level}");
    let verdict = |ok: bool| if ok { "ok" } else { "NOT MET" };
    let fresh_count = loaded.as_ref().map_or(0, |l| l.fresh_count());
    println!(
        "  conserved: {}    fresh: {} ({fresh_count} of {} claims)    proved: {}",
        verdict(weakened.is_empty()),
        verdict(fresh_now),
        record.claims.len(),
        verdict(proved),
    );
    if let Some(required) = require {
        let (kernel_level, name) = match required {
            Required::Full => (provenance::Level::Full, "full"),
            Required::Ship => (provenance::Level::Ship, "ship"),
        };
        let met = provenance::meets(kernel_level, record);
        controls.push(provenance::Control {
            name: "level",
            passed: met,
        });
        if met {
            println!("  level: ok (requires {name})");
        } else {
            println!(
                "  level: NOT MET (requires {name}): {}",
                provenance::shortfall(kernel_level, record)
            );
        }
    }
    let passed = provenance::admitted(&controls);
    Ok(if passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}
