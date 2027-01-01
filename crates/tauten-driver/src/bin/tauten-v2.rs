// `tauten-v2` / `cargo-tauten`: isolated driver and Sovel-grade analyzer CLI for tauten 2.0.
//
// Subcommands:
// - `extract`: run `cargo check --workspace` under `RUSTC_WORKSPACE_WRAPPER=tauten-driver`
//   using an isolated target directory (`target/tauten-v2`) to emit `.facts.json`.
// - `check`: extract (unless `--no-extract`) and run the full Lean-proved + MIR
//   analysis suite (`TAU-E001`, `TAU-R006`, `TAU-A020`, `TAU-A008`, `TAU-U003`,
//   `TAU-S050`, `TAU-S051`, `TAU-P001`, `TAU-M001..M003`).
// - `audit`: transitive `unsafe` and `extern "C"` reachability report (`A40/A43`).
// - `effects`: bottom-up MIR effect/capability propagation (`--lock` / `--record`).
// - `persisted`: transitive persisted shape lock (`#140`, `--record`).
// - `modules`: intra-crate module dependency cycles & boundary ratchets (`#193`).
// - `emit-lean`: idiomatic OCaml-style pure-Rust -> Lean 4 emitter (`#218`).

use std::collections::BTreeMap;
use std::env;
use std::ffi::OsString;
use std::fs;
use std::io::{BufRead, BufReader, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::thread;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use tauten_analyzer::advise::{AdvisePhase, analyze_advise};
use tauten_analyzer::config::{StructureRatchet, V2Config};
use tauten_analyzer::coverage::{gaps, load_workspace, units_of_run, unmatched_components};
use tauten_analyzer::deps::CargoMetadata;
use tauten_analyzer::effects::EffectsLock;
use tauten_analyzer::modules::ModuleRatchet;
use tauten_analyzer::persisted::{
    PersistedRatchet, compute_persisted_ratchet, write_persisted_lock,
};
use tauten_analyzer::startup::{StartupRatchet, compute_startup_ratchet};
use tauten_analyzer::{AnalysisReport, ClaimBasis, Diagnostic, Severity, analyze_workspace};
use tauten_driver::split_lean::{
    SplitOptions, collect_lean_tree, diff_lean_trees, find_single_lean_file, narrow_imports,
    split_text, write_split_dir,
};
use tauten_facts::{
    CrateFacts, TAUTEN_VERSION, Unit, discard_unusable, load_run, lock_dir, record_run, reported,
    summarize,
};

fn find_driver_bin() -> Result<PathBuf, String> {
    if let Ok(explicit) = env::var("TAUTEN_DRIVER_BIN") {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return Ok(p);
        }
        return Err(format!("TAUTEN_DRIVER_BIN={} does not exist", p.display()));
    }
    let exe = env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let sibling = exe
        .parent()
        .ok_or("cannot determine parent directory of tauten-v2")?
        .join("tauten-driver");
    if sibling.is_file() {
        return Ok(sibling);
    }
    Err(format!(
        "tauten-driver binary not found next to {} (expected {})",
        exe.display(),
        sibling.display()
    ))
}

/// The flags of a subcommand that reads facts, and those of one that also reads
/// the policy. `--` stands for arguments passed on to Cargo.
macro_rules! flags {
    (facts $($own:literal)*) => {
        &["--manifest-path", "--target-dir", "--facts-dir", "--all-targets", "--", $($own),*]
    };
    (policy $($own:literal)*) => {
        flags!(facts "--no-extract" "--config" "--no-config" "--json" $($own)*)
    };
}

/// Every subcommand that [`CommonOpts`] serves, with the flags it uses. Any other
/// flag is refused: a flag that is accepted and ignored looks like a check that ran.
const SUBCOMMANDS: &[(&str, &[&str])] = &[
    ("extract", flags!(facts "--json")),
    ("check", flags!(policy)),
    ("audit", flags!(policy)),
    ("effects", flags!(policy "--lock" "--record")),
    (
        "startup",
        flags!(policy "--write-ratchet" "--allow-increase"),
    ),
    (
        "persisted",
        flags!(policy "--record" "--write-ratchet" "--allow-increase"),
    ),
    (
        "modules",
        flags!(policy "--write-ratchet" "--allow-increase"),
    ),
    (
        "structure",
        flags!(policy "--top" "--write-ratchet" "--allow-increase"),
    ),
    ("advise", flags!(policy "--top" "--markdown")),
    (
        "init",
        flags!(facts "--no-extract" "--config" "--write" "--force" "--agent-guide"),
    ),
    (
        "emit-lean",
        &[
            "--manifest-path",
            "--target-dir",
            "--out-dir",
            "--predicates-only",
            "--",
        ],
    ),
    (
        "proofs",
        &[
            "--manifest-path",
            "--script",
            "--update",
            "--check-record",
            "--json",
            "--",
        ],
    ),
];

struct CommonOpts {
    manifest_path: Option<PathBuf>,
    config_path: Option<PathBuf>,
    no_config: bool,
    facts_dir: Option<PathBuf>,
    out_dir: Option<PathBuf>,
    target_dir: Option<PathBuf>,
    script_path: Option<PathBuf>,
    all_targets: bool,
    no_extract: bool,
    json: bool,
    markdown: bool,
    predicates_only: bool,
    agent_guide: bool,
    record: bool,
    write: bool,
    force: bool,
    update: bool,
    check_record: bool,
    allow_increase: bool,
    lock_path: Option<PathBuf>,
    write_ratchet: Option<Option<PathBuf>>,
    top: usize,
    extra_cargo: Vec<String>,
}

impl CommonOpts {
    fn parse(subcmd: &str, accepted: &[&str], args: &[String]) -> Result<Self, String> {
        let mut opts = Self {
            manifest_path: None,
            config_path: None,
            no_config: false,
            facts_dir: None,
            out_dir: None,
            target_dir: None,
            script_path: None,
            all_targets: false,
            no_extract: false,
            json: false,
            markdown: false,
            predicates_only: false,
            agent_guide: false,
            record: false,
            write: false,
            force: false,
            update: false,
            check_record: false,
            allow_increase: false,
            lock_path: None,
            write_ratchet: None,
            top: 20,
            extra_cargo: Vec::new(),
        };
        let mut i = 0;
        while i < args.len() {
            let flag = args[i].as_str();
            if !accepted.contains(&flag) {
                let known = SUBCOMMANDS.iter().any(|(_, flags)| flags.contains(&flag));
                return Err(if known {
                    format!(
                        "`{subcmd}` does not use `{flag}`; it accepts {}",
                        accepted.join(" ")
                    )
                } else {
                    format!("unknown flag `{flag}`")
                });
            }
            match flag {
                "--manifest-path" => {
                    i += 1;
                    opts.manifest_path = Some(PathBuf::from(
                        args.get(i).ok_or("--manifest-path requires a value")?,
                    ));
                }
                "--config" => {
                    i += 1;
                    opts.config_path = Some(PathBuf::from(
                        args.get(i).ok_or("--config requires a value")?,
                    ));
                }
                "--facts-dir" => {
                    i += 1;
                    opts.facts_dir = Some(PathBuf::from(
                        args.get(i).ok_or("--facts-dir requires a value")?,
                    ));
                }
                "--out-dir" => {
                    i += 1;
                    opts.out_dir = Some(PathBuf::from(
                        args.get(i).ok_or("--out-dir requires a value")?,
                    ));
                }
                "--target-dir" => {
                    i += 1;
                    opts.target_dir = Some(PathBuf::from(
                        args.get(i).ok_or("--target-dir requires a value")?,
                    ));
                }
                "--script" => {
                    i += 1;
                    opts.script_path = Some(PathBuf::from(
                        args.get(i).ok_or("--script requires a value")?,
                    ));
                }
                "--lock" => {
                    if let Some(next) = args.get(i + 1)
                        && !next.starts_with('-')
                    {
                        i += 1;
                        opts.lock_path = Some(PathBuf::from(next));
                    } else {
                        opts.lock_path = Some(PathBuf::from("tauten-effects.lock"));
                    }
                }
                "--write-ratchet" => {
                    if let Some(next) = args.get(i + 1)
                        && !next.starts_with('-')
                    {
                        i += 1;
                        opts.write_ratchet = Some(Some(PathBuf::from(next)));
                    } else {
                        opts.write_ratchet = Some(None);
                    }
                }
                "--top" => {
                    i += 1;
                    let raw = args.get(i).ok_or("--top requires a positive integer")?;
                    opts.top = raw
                        .parse::<usize>()
                        .map_err(|_| format!("--top requires a positive integer (got `{raw}`)"))?;
                }
                "--no-config" => opts.no_config = true,
                "--all-targets" => opts.all_targets = true,
                "--no-extract" => opts.no_extract = true,
                "--json" => opts.json = true,
                "--markdown" => opts.markdown = true,
                "--predicates-only" => opts.predicates_only = true,
                "--agent-guide" => opts.agent_guide = true,
                "--record" => opts.record = true,
                "--write" => opts.write = true,
                "--force" => opts.force = true,
                "--update" => opts.update = true,
                "--check-record" => opts.check_record = true,
                "--allow-increase" => opts.allow_increase = true,
                "--" => {
                    opts.extra_cargo.extend_from_slice(&args[i + 1..]);
                    break;
                }
                other => return Err(format!("unknown flag `{other}`")),
            }
            i += 1;
        }
        opts.check_combinations(subcmd)?;
        Ok(opts)
    }

    /// Refuse a flag that only does something together with another one, or not
    /// together with it.
    fn check_combinations(&self, subcmd: &str) -> Result<(), String> {
        let ratchet = self.write_ratchet.is_some();
        for (given, flag, used, other) in [
            (
                self.record && subcmd == "effects",
                "--record",
                self.lock_path.is_some(),
                "--lock",
            ),
            (
                self.allow_increase,
                "--allow-increase",
                ratchet,
                "--write-ratchet",
            ),
            (self.force, "--force", self.write, "--write"),
        ] {
            if given && !used {
                return Err(format!("`{flag}` has no effect without `{other}`"));
            }
        }
        if self.no_extract && self.all_targets {
            return Err("`--all-targets` has no effect with `--no-extract`".into());
        }
        if self.no_extract && !self.extra_cargo.is_empty() {
            return Err("arguments after `--` have no effect with `--no-extract`".into());
        }
        if self.no_config && self.config_path.is_some() {
            return Err("`--no-config` and `--config` exclude each other".into());
        }
        Ok(())
    }

    fn repo_root(&self) -> PathBuf {
        self.manifest_path
            .as_deref()
            .and_then(Path::parent)
            .filter(|p| !p.as_os_str().is_empty())
            .map(Path::to_path_buf)
            .unwrap_or_else(|| env::current_dir().unwrap_or_else(|_| PathBuf::from(".")))
    }

    /// `(build directory, facts directory)`.
    fn resolve_dirs(&self, root: &Path) -> (PathBuf, PathBuf) {
        let target_dir = self
            .target_dir
            .clone()
            .unwrap_or_else(|| root.join("target/tauten-v2"));
        let facts_dir = self
            .facts_dir
            .clone()
            .unwrap_or_else(|| target_dir.join("facts"));
        (target_dir, facts_dir)
    }
}

/// The toolchain to run Cargo with, unless the caller already chose one.
fn driver_toolchain() -> Option<OsString> {
    if env::var_os("RUSTUP_TOOLCHAIN").is_some() {
        return None;
    }
    let toolchain = env::var_os("TAUTEN_DRIVER_TOOLCHAIN");
    Some(toolchain.unwrap_or_else(|| "nightly-2026-09-17".into()))
}

/// Everything the facts depend on that Cargo does not track: which driver writes
/// them, where to, and for which checkout. Cargo compiles again what was compiled
/// under another stamp. It takes two checkouts that share a build directory for one
/// workspace, because it names packages by their path below the root.
fn facts_stamp(driver: &Path, facts_dir: &Path, root: &Path) -> std::io::Result<String> {
    let meta = fs::metadata(driver)?;
    let modified = meta.modified()?.duration_since(UNIX_EPOCH);
    Ok(format!(
        "{TAUTEN_VERSION} {} {} {} {}",
        meta.len(),
        modified.map_or(0, |d| d.as_nanos()),
        std::path::absolute(facts_dir)?.display(),
        root.canonicalize()?.display()
    ))
}

fn run_extract(
    opts: &CommonOpts,
    workspace: &CargoMetadata,
    target_dir: &Path,
    facts_dir: &Path,
) -> Result<u128, ExitCode> {
    let driver = match find_driver_bin() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("tauten-v2: {e}");
            return Err(ExitCode::from(2));
        }
    };
    let prepared = facts_stamp(&driver, facts_dir, &workspace.workspace_root).and_then(|stamp| {
        discard_unusable(facts_dir)?;
        Ok((stamp, std::path::absolute(facts_dir)?))
    });
    let (stamp, absolute_facts_dir) = match prepared {
        Ok(prepared) => prepared,
        Err(e) => {
            eprintln!("error: cannot prepare the extraction of facts: {e}");
            return Err(ExitCode::FAILURE);
        }
    };

    let mut cmd = Command::new("cargo");
    cmd.args(["check", "--workspace"]);
    if let Some(mp) = &opts.manifest_path {
        cmd.arg("--manifest-path").arg(mp);
    }
    if opts.all_targets {
        cmd.arg("--all-targets");
    }
    cmd.args(&opts.extra_cargo);
    // Cargo names the output of every unit of this run, compiled now or fresh.
    cmd.arg("--message-format=json-render-diagnostics");
    cmd.stderr(Stdio::inherit());
    cmd.env("RUSTC_WORKSPACE_WRAPPER", &driver);
    // The compiler runs in the workspace root, wherever this command runs.
    cmd.env("TAUTEN_FACTS_DIR", absolute_facts_dir);
    cmd.env("TAUTEN_FACTS_STAMP", stamp);
    cmd.env("CARGO_TARGET_DIR", target_dir);
    if let Some(toolchain) = driver_toolchain() {
        cmd.env("RUSTUP_TOOLCHAIN", toolchain);
    }

    let started = Instant::now();
    let output = match cmd.output() {
        Ok(o) => o,
        Err(e) => {
            eprintln!("tauten-v2: failed to run cargo: {e}");
            return Err(ExitCode::FAILURE);
        }
    };
    let elapsed_ms = started.elapsed().as_millis();
    if !output.status.success() {
        return Err(ExitCode::from(output.status.code().unwrap_or(1) as u8));
    }
    if let Err(e) = units_of_run(&output.stdout, workspace).and_then(|units| {
        record_run(facts_dir, &workspace.workspace_root, units).map_err(|e| e.to_string())
    }) {
        eprintln!("tauten-v2: cannot record the units of this run: {e}");
        return Err(ExitCode::FAILURE);
    }
    Ok(elapsed_ms)
}

/// Complete and current facts of a workspace.
struct Extracted {
    root: PathBuf,
    facts_dir: PathBuf,
    crates: Vec<CrateFacts>,
    units: Vec<Unit>,
    elapsed_ms: Option<u128>,
}

fn fail(message: String) -> ExitCode {
    eprintln!("error: {message}");
    ExitCode::FAILURE
}

fn find_workspace(opts: &CommonOpts) -> Result<CargoMetadata, ExitCode> {
    let toolchain = if opts.no_extract {
        None
    } else {
        driver_toolchain()
    };
    load_workspace(opts.manifest_path.as_deref(), toolchain.as_deref())
        .map_err(|e| fail(format!("cannot list the members of the workspace: {e}")))
}

/// Extract the facts (unless `--no-extract`) and load them. Fails unless there are
/// facts for every library and binary of every member, and no others.
fn load_facts(opts: &CommonOpts, workspace: &CargoMetadata) -> Result<Extracted, ExitCode> {
    let root = workspace.workspace_root.clone();
    let (target_dir, facts_dir) = opts.resolve_dirs(&root);
    // Until the facts are in memory: another run replaces them.
    let _lock = lock_dir(&facts_dir, !opts.no_extract)
        .map_err(|e| fail(format!("cannot lock the facts directory: {e}")))?;
    let elapsed_ms = if opts.no_extract {
        None
    } else {
        Some(run_extract(opts, workspace, &target_dir, &facts_dir)?)
    };

    let (crates, units) = load_run(&facts_dir, Some(&root)).map_err(|e| {
        let help = if opts.no_extract {
            "run again without `--no-extract`; if that does not help, delete".to_owned()
        } else {
            "delete".to_owned()
        };
        fail(format!(
            "the facts do not describe this workspace, so nothing was checked\n{e}\n  \
             help: {help} the tauten target directory {} and run again",
            target_dir.display()
        ))
    })?;
    let gaps = gaps(workspace, &units);
    for left_out in &gaps.left_out {
        eprintln!("note: not analysed: {left_out}");
    }
    if !gaps.missing.is_empty() {
        let missing: Vec<String> = gaps
            .missing
            .iter()
            .map(|t| format!("{t} is not part of the last run of Cargo"))
            .collect();
        return Err(fail(format!(
            "part of the workspace was not analysed\n{}\n  help: run again without \
             `--no-extract` and without arguments to Cargo that leave targets out",
            missing.join("\n")
        )));
    }
    Ok(Extracted {
        root,
        facts_dir,
        crates,
        units,
        elapsed_ms,
    })
}

/// The policy to check against: a file, or the default one if `--no-config` asks
/// for it. Running with no rules by mistake looks the same as having no violations.
fn load_config(opts: &CommonOpts, root: &Path) -> Result<V2Config, ExitCode> {
    let found = V2Config::find(root);
    if opts.no_config {
        let Some(path) = found else {
            return Ok(V2Config::default());
        };
        eprintln!(
            "error: `--no-config` was given and {} exists\n  help: drop the flag to apply the \
             file, or name another one with `--config PATH`",
            path.display()
        );
        return Err(ExitCode::from(2));
    }
    let Some(path) = opts.config_path.clone().or(found) else {
        eprintln!(
            "error: no configuration: {} does not exist\n  help: create it with `cargo tauten \
             init --write`, name another file with `--config PATH`, or pass `--no-config` to \
             use the default policy, which declares no components",
            root.join("tauten.v2.toml").display()
        );
        return Err(ExitCode::from(2));
    };
    V2Config::load_file(&path).map_err(|e| {
        eprintln!(
            "error: cannot read the configuration {}: {e}",
            path.display()
        );
        ExitCode::from(2)
    })
}

fn load_facts_and_config(
    opts: &CommonOpts,
) -> Result<(PathBuf, Vec<CrateFacts>, V2Config), ExitCode> {
    let workspace = find_workspace(opts)?;
    // First, because extraction can take minutes.
    let config = load_config(opts, &workspace.workspace_root)?;
    let extracted = load_facts(opts, &workspace)?;
    let unmatched = unmatched_components(&config, &extracted.crates, &workspace, &extracted.units);
    if !unmatched.is_empty() {
        for (name, patterns) in unmatched {
            eprintln!("error: component `{name}` matches no module of the workspace: {patterns:?}");
        }
        eprintln!(
            "  help: correct `match` in `[components.<name>]`, or remove the component; a \
             pattern starts with the name of a crate, as in `my_crate::module`"
        );
        return Err(ExitCode::from(2));
    }
    Ok((extracted.root, extracted.crates, config))
}

/// Analyze for a subcommand that reports, locks or ratchets one part of the
/// result. With an unresolved workspace reference (`TAU-I001`) every part is
/// incomplete, so there is nothing to report or record. `check` lists the
/// diagnostics itself.
fn analyze_resolved(
    crates: &[CrateFacts],
    config: &V2Config,
    root: &Path,
) -> Result<AnalysisReport, ExitCode> {
    let report = analyze_workspace(crates, config, Some(root));
    let unresolved: Vec<&Diagnostic> = report
        .diagnostics
        .iter()
        .filter(|d| d.rule == "TAU-I001")
        .collect();
    if unresolved.is_empty() {
        return Ok(report);
    }
    for d in &unresolved {
        eprintln!("error[{}]: {}", d.rule, d.message);
        if let Some(detail) = &d.detail {
            eprintln!("  {detail}");
        }
    }
    eprintln!(
        "tauten-v2: {} unresolved workspace reference(s); nothing was reported or recorded",
        unresolved.len()
    );
    Err(ExitCode::FAILURE)
}

fn basis_tag(b: ClaimBasis) -> &'static str {
    match b {
        ClaimBasis::ProvedUnderAssumptions => "proved-under-assumptions",
        ClaimBasis::CompilerMir => "compiler-mir",
        ClaimBasis::Heuristic => "heuristic",
    }
}

fn print_diagnostic(d: &Diagnostic) {
    let sev = match d.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Info => "info",
    };
    let loc = if d.span.file.is_empty() {
        d.item.clone()
    } else {
        format!("{}:{}:{}", d.span.file, d.span.line, d.span.col)
    };
    println!(
        "{sev}[{}] ({}): {} [{}]",
        d.rule,
        basis_tag(d.claim_basis),
        d.message,
        loc
    );
    if let Some(detail) = &d.detail {
        println!("  note: {detail}");
    }
    if let Some(help) = &d.help {
        println!("  help: {help}");
    }
}

/// Guard `--write-ratchet` so an existing ratchet file can only shrink unless
/// `--allow-increase` is explicitly passed (`#252`).
fn guard_shrink_only_ratchet<T, L, C>(
    subcmd: &str,
    path: &Path,
    allow_increase: bool,
    load_existing: L,
    check_shrink: C,
) -> Result<(), ExitCode>
where
    L: FnOnce(&Path) -> std::io::Result<T>,
    C: FnOnce(&T) -> Vec<String>,
{
    if !path.exists() {
        return Ok(());
    }
    match load_existing(path) {
        Ok(existing) => {
            let increases = check_shrink(&existing);
            if increases.is_empty() {
                return Ok(());
            }
            if allow_increase {
                eprintln!(
                    "tauten-v2 {subcmd}: allowing {} ratchet increase(s) in {} due to --allow-increase:",
                    increases.len(),
                    path.display()
                );
                for entry in &increases {
                    eprintln!("  + {entry}");
                }
                return Ok(());
            }
            eprintln!(
                "error[ratchet-shrink-only]: refusing to raise existing ratchet {} ({} entry/entries grew or were added; file left untouched):",
                path.display(),
                increases.len()
            );
            for entry in &increases {
                eprintln!("  - {entry}");
            }
            eprintln!(
                "  help: fix the regressions, or pass `--allow-increase` if intentionally raising the baseline"
            );
            Err(ExitCode::FAILURE)
        }
        Err(e) if allow_increase => {
            eprintln!(
                "tauten-v2 {subcmd}: existing ratchet {} could not be parsed ({e}); overwriting due to --allow-increase",
                path.display()
            );
            Ok(())
        }
        Err(e) => {
            eprintln!(
                "error[ratchet-shrink-only]: failed to parse existing ratchet {} ({e}); refusing to overwrite without --allow-increase",
                path.display()
            );
            Err(ExitCode::FAILURE)
        }
    }
}

fn agent_guide_markdown() -> &'static str {
    "# Tauten 2.11 Agent Trigger Table\n\
\n\
When writing or refactoring Rust in this repository, reach for the matching `tauten` primitive instead of plain stdlib patterns:\n\
\n\
| When you are writing... | Reach for (`tauten` / `tauten-macros`) | Enforced by |\n\
|---|---|---|\n\
| Filesystem, HTTP, clock, entropy, env, identity, or subprocess I/O | `tauten::cap::{ReadDir, WriteDir, ReadDirFd, WriteDirFd, ReadStream, HttpEndpoint, WallClock, MonotonicClock, Subprocess, Entropy, Environment, Identity}` minted once in `#[tauten::startup]` | `TAU-E001`, `TAU-S050`, `TAU-S051` |\n\
| Atomic crash-safe file writes | `WriteDir::write` (atomic temp+fsync+rename replacing symlink entries) or `tauten::durable::publish_atomic` with `WriteDir` (`FakeFs` + `SharedManualClock` in tests) | `TAU-S050`, `TAU-S051` |\n\
| Custom syscall/DB/FFI crate effects | `[effects.extern]` in `tauten.v2.toml` (with `= []` carve-outs and optional `ambient = true`) | `TAU-E001`, `TAU-E003`, `TAU-S050` |\n\
| Closed third-party crate allowlists or banned packages | `[components.<name>].external_deps` and `[dependencies_policy].deny` in `tauten.v2.toml` | `TAU-M004`, `TAU-M005` |\n\
| Persisted / serialized config, ledger, or wire root | `#[tauten::persisted]` + `cargo tauten persisted --record` | `TAU-P001`, `TAU-P002` |\n\
| Bounded numeric/string domain invariant at a boundary | `#[tauten::refined(expr, serde)]` (`const fn lit::<V>()`, validating Serde, `PREDICATE_LEAN`) | compile-time + `emit-lean` |\n\
| Transaction, guard, or handle that must be explicitly closed | `#[tauten::must_finish]` (consuming finisher calling `core::mem::forget(self)`) | `TAU-R006` |\n\
| Guard/handle that must not cross `.await` (or cross-`.await` workflow state) | `#[tauten::non_suspendable]`; for cross-`.await` state use `#[derive(tauten::Marked)]` + `tauten::stamped::{StateCell, Stamped}` | `TAU-A008` |\n\
| Pure value-oriented domain math / pre- & postconditions | `#[tauten::pure]`, `#[tauten::requires(...)]`, `#[tauten::ensures(...)]` + `cargo tauten emit-lean` | `TAU-E001`, Lean 4 |\n\
| Generational arena / slot table or stateful protocol loop | Lean-proved `tauten::pool::Pool<T>` (`edit_pair`), `Brand<'id>`, or `Machine` + `WorldDriver` + `#[derive(tauten::Conform)]` | Lean 4 / conformance |\n\
| Per-module Charon/Aeneas Lean extraction | `[proofs]` in `tauten.v2.toml` + `cargo tauten proofs extract [--check]` / `cargo tauten split-lean` | conservation check + Lean |\n\
\n\
### Quick Workflow\n\
- Check everything: `cargo tauten check`\n\
- Inspect non-blocking improvement opportunities: `cargo tauten advise --markdown`\n\
- Tighten shrink-only ratchets after cleanup (refuses growth unless `--allow-increase` is passed): `cargo tauten {modules,structure,startup,persisted} --write-ratchet`\n"
}

fn usage() {
    eprintln!(
        "usage: tauten-v2 <subcommand> [options] [-- <cargo args>]\n\
         \n\
         subcommands:\n\
           extract     Extract compiler-resolved MIR Fact Graphs (.facts.json)\n\
           check       Run all v2 Lean-proved + MIR protocol/boundary/persisted/deps checks\n\
           audit       Transitive unsafe and extern \"C\" reachability audit (Sovel A40/A43)\n\
           effects     Bottom-up effect/capability propagation (--lock [PATH], --record)\n\
           startup     Startup boundary & ambient authority report (#243, --write-ratchet [PATH], --allow-increase)\n\
           persisted   Transitive persisted ADT shape lock & TAU-P002 (#140, #244, --record, --write-ratchet [PATH], --allow-increase)\n\
           modules     Intra-crate module cycles & component boundaries (#193, --write-ratchet [PATH], --allow-increase)\n\
           structure   HIR/MIR structural health & complexity hotspots (#240, --top N, --write-ratchet [PATH], --allow-increase)\n\
           advise      Non-blocking 3-phase \"Road to Valhalla\" MIR radar (#246, --markdown, --json, --top N)\n\
           emit-lean   Emit idiomatic OCaml-style Lean 4 for pure Rust & contracts (#218, #245, --predicates-only)\n\
           split-lean  Split single-file Aeneas Lean output into per-module files (#263, DIR [--check] [--narrow-imports FILES...])\n\
           init        Infer workspace effects and generate starter tauten.v2.toml (--write, --force, --agent-guide)\n\
           proofs      Run proofs/gate.sh (or `proofs extract [--check]` for Charon+Aeneas extraction, #263)\n\
         \n\
         common flags (a subcommand refuses a flag it does not use):\n\
           --manifest-path PATH   Path to workspace Cargo.toml\n\
           --config PATH          Path to tauten.v2.toml (default: in the workspace root)\n\
           --no-config            Use the default policy; otherwise a missing file is an error\n\
           --facts-dir DIR        Directory containing/receiving *.facts.json\n\
           --target-dir DIR       Isolated cargo target directory (default: target/tauten-v2)\n\
           --no-extract           Analyze existing --facts-dir without invoking cargo\n\
           --all-targets          Extract tests/bins/examples as well\n\
           --allow-increase       Explicitly permit --write-ratchet to raise or add entries\n\
           --json                 Emit machine-readable JSON"
    );
}

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_dir_skip_target(src: &Path, dst: &Path) -> std::io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let name = entry.file_name();
        if name == "target" {
            continue;
        }
        let src_path = entry.path();
        let dst_path = dst.join(&name);
        let ft = entry.file_type()?;
        if ft.is_dir() {
            copy_dir_skip_target(&src_path, &dst_path)?;
        } else if ft.is_file() {
            fs::copy(&src_path, &dst_path)?;
        }
    }
    Ok(())
}

fn collect_scoped_lean_tree(
    extracted_dir: &Path,
    crate_pascal: &str,
) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    let top_file = extracted_dir.join(format!("{crate_pascal}.lean"));
    if top_file.is_file() {
        let text = fs::read_to_string(&top_file)
            .map_err(|e| format!("failed to read `{}`: {e}", top_file.display()))?;
        out.insert(format!("{crate_pascal}.lean"), text);
    }
    let sub_dir = extracted_dir.join(crate_pascal);
    if sub_dir.is_dir() {
        let sub_tree = collect_lean_tree(&sub_dir).map_err(|e| e.to_string())?;
        for (rel, content) in sub_tree {
            out.insert(format!("{crate_pascal}/{rel}"), content);
        }
    }
    Ok(out)
}

fn run_split_lean(args: &[String]) -> ExitCode {
    let mut dir: Option<PathBuf> = None;
    let mut check_only = false;
    let mut strict_discriminant_names = false;
    let mut import_root = String::from("Extracted");
    let mut crate_pascal: Option<String> = None;
    let mut narrow_files: Vec<PathBuf> = Vec::new();
    let mut json = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "usage: cargo tauten split-lean <DIR> [--check] [--strict-discriminant-names] [--import-root ROOT] [--crate-name NAME] [--narrow-imports <FILES...>]"
                );
                return ExitCode::SUCCESS;
            }
            "--check" => check_only = true,
            "--strict-discriminant-names" => strict_discriminant_names = true,
            "--json" => json = true,
            "--import-root" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("tauten split-lean: --import-root requires a value");
                    return ExitCode::from(2);
                };
                import_root = val.clone();
            }
            "--crate-name" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("tauten split-lean: --crate-name requires a value");
                    return ExitCode::from(2);
                };
                crate_pascal = Some(val.clone());
            }
            "--narrow-imports" => {
                i += 1;
                while i < args.len() && !args[i].starts_with('-') {
                    narrow_files.push(PathBuf::from(&args[i]));
                    i += 1;
                }
                continue;
            }
            other if other.starts_with('-') => {
                eprintln!("tauten split-lean: unknown flag `{other}`");
                return ExitCode::from(2);
            }
            pos => {
                if dir.is_none() {
                    dir = Some(PathBuf::from(pos));
                } else {
                    eprintln!("tauten split-lean: unexpected extra argument `{pos}`");
                    return ExitCode::from(2);
                }
            }
        }
        i += 1;
    }

    let Some(dir) = dir else {
        eprintln!("tauten split-lean: missing <DIR> argument");
        return ExitCode::from(2);
    };
    let opts = SplitOptions {
        crate_pascal,
        import_root,
        strict_discriminant_names,
    };

    if !narrow_files.is_empty() {
        match narrow_imports(&dir, &narrow_files, &opts) {
            Ok(summary) => {
                if json {
                    let items: Vec<_> = summary
                        .iter()
                        .map(|(p, n)| serde_json::json!({ "file": p, "modules": n }))
                        .collect();
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({ "narrowed": items }))
                            .unwrap_or_default()
                    );
                } else {
                    for (path, count) in &summary {
                        println!(
                            "tauten split-lean: {} imports {count} module(s)",
                            path.display()
                        );
                    }
                }
                return ExitCode::SUCCESS;
            }
            Err(err) => {
                eprintln!("tauten split-lean: FAIL: {err}");
                return ExitCode::FAILURE;
            }
        }
    }

    if check_only {
        let (source, stem) = match find_single_lean_file(&dir) {
            Ok(v) => v,
            Err(err) => {
                eprintln!("tauten split-lean: FAIL: {err}");
                return ExitCode::FAILURE;
            }
        };
        let text = match fs::read_to_string(&source) {
            Ok(t) => t,
            Err(err) => {
                eprintln!(
                    "tauten split-lean: failed to read `{}`: {err}",
                    source.display()
                );
                return ExitCode::FAILURE;
            }
        };
        let mut merged_opts = opts.clone();
        if merged_opts.crate_pascal.is_none() {
            merged_opts.crate_pascal = Some(stem);
        }
        let split_out = match split_text(&text, &merged_opts) {
            Ok(o) => o,
            Err(err) => {
                eprintln!("tauten split-lean: FAIL: {err}");
                return ExitCode::FAILURE;
            }
        };
        let sub_dir = dir.join(&split_out.crate_pascal);
        let diffs = if sub_dir.is_dir() {
            match collect_scoped_lean_tree(&dir, &split_out.crate_pascal) {
                Ok(mut existing) => {
                    // Only compare split module files if top-level file is still the single-file input.
                    existing.insert(
                        format!("{}.lean", split_out.crate_pascal),
                        split_out.files[&format!("{}.lean", split_out.crate_pascal)].clone(),
                    );
                    diff_lean_trees(&split_out.files, &existing)
                }
                Err(err) => {
                    eprintln!("tauten split-lean: {err}");
                    return ExitCode::FAILURE;
                }
            }
        } else {
            Vec::new()
        };
        if !diffs.is_empty() {
            eprintln!(
                "tauten split-lean --check: drift detected ({} difference(s)):",
                diffs.len()
            );
            for d in &diffs {
                eprintln!("  - {d}");
            }
            return ExitCode::FAILURE;
        }
        if json {
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "ok": true,
                    "crate_snake": split_out.crate_snake,
                    "crate_pascal": split_out.crate_pascal,
                    "modules": split_out.files.len().saturating_sub(1),
                }))
                .unwrap_or_default()
            );
        } else {
            println!(
                "tauten split-lean --check: OK ({} modules verified for {})",
                split_out.files.len().saturating_sub(1),
                split_out.crate_pascal
            );
        }
        return ExitCode::SUCCESS;
    }

    match write_split_dir(&dir, &opts) {
        Ok(out) => {
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "ok": true,
                        "crate_snake": out.crate_snake,
                        "crate_pascal": out.crate_pascal,
                        "modules": out.files.len().saturating_sub(1),
                        "files": out.files.keys().collect::<Vec<_>>(),
                    }))
                    .unwrap_or_default()
                );
            } else {
                println!(
                    "tauten split-lean: wrote {} module(s) + {}.lean in {}",
                    out.files.len().saturating_sub(1),
                    out.crate_pascal,
                    dir.display()
                );
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("tauten split-lean: FAIL: {err}");
            ExitCode::FAILURE
        }
    }
}

fn run_proofs_extract(args: &[String]) -> ExitCode {
    let mut manifest_path: Option<PathBuf> = None;
    let mut config_path: Option<PathBuf> = None;
    let mut crate_arg: Option<PathBuf> = None;
    let mut extracted_arg: Option<PathBuf> = None;
    let mut split_arg: Option<String> = None;
    let mut import_root = String::from("Extracted");
    let mut check_only = false;
    let mut no_sequential = false;
    let mut json = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "usage: cargo tauten proofs extract [--check] [--crate DIR] [--extracted DIR] [--split module|single] [--import-root ROOT] [--no-sequential] [--config PATH] [--manifest-path PATH] [--json]"
                );
                return ExitCode::SUCCESS;
            }
            "--check" => check_only = true,
            "--no-sequential" => no_sequential = true,
            "--json" => json = true,
            "--manifest-path" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("tauten proofs extract: --manifest-path requires a value");
                    return ExitCode::from(2);
                };
                manifest_path = Some(PathBuf::from(val));
            }
            "--config" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("tauten proofs extract: --config requires a value");
                    return ExitCode::from(2);
                };
                config_path = Some(PathBuf::from(val));
            }
            "--crate" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("tauten proofs extract: --crate requires a value");
                    return ExitCode::from(2);
                };
                crate_arg = Some(PathBuf::from(val));
            }
            "--extracted" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("tauten proofs extract: --extracted requires a value");
                    return ExitCode::from(2);
                };
                extracted_arg = Some(PathBuf::from(val));
            }
            "--split" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!(
                        "tauten proofs extract: --split requires a value (`module` or `single`)"
                    );
                    return ExitCode::from(2);
                };
                split_arg = Some(val.clone());
            }
            "--import-root" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("tauten proofs extract: --import-root requires a value");
                    return ExitCode::from(2);
                };
                import_root = val.clone();
            }
            other => {
                eprintln!("tauten proofs extract: unknown argument `{other}`");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let root = manifest_path
        .as_deref()
        .and_then(Path::parent)
        .filter(|p| !p.as_os_str().is_empty())
        .map(Path::to_path_buf)
        .unwrap_or_else(|| env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));

    let config = match &config_path {
        Some(p) => V2Config::load_file(p),
        // Every setting it needs is checked below or has a flag.
        None => V2Config::find(&root).map_or(Ok(V2Config::default()), |p| V2Config::load_file(&p)),
    };
    let config = match config {
        Ok(c) => c,
        Err(e) => {
            eprintln!("tauten proofs extract: failed to load config: {e}");
            return ExitCode::from(2);
        }
    };

    let crate_rel = match crate_arg.or_else(|| config.proofs.crate_path.as_ref().map(PathBuf::from))
    {
        Some(p) => p,
        None => {
            eprintln!(
                "tauten proofs extract: missing kernel crate path (set `[proofs].crate` in tauten.v2.toml or pass `--crate DIR`)"
            );
            return ExitCode::from(2);
        }
    };
    let crate_abs = if crate_rel.is_absolute() {
        crate_rel.clone()
    } else {
        root.join(&crate_rel)
    };
    if !crate_abs.join("Cargo.toml").is_file() {
        eprintln!(
            "tauten proofs extract: `{}` does not contain Cargo.toml",
            crate_abs.display()
        );
        return ExitCode::from(2);
    }

    let extracted_rel = extracted_arg
        .or_else(|| config.proofs.extracted.as_ref().map(PathBuf::from))
        .unwrap_or_else(|| PathBuf::from("proofs/Extracted"));
    let extracted_abs = if extracted_rel.is_absolute() {
        extracted_rel
    } else {
        root.join(&extracted_rel)
    };

    let split_mode = split_arg
        .or_else(|| config.proofs.split.clone())
        .unwrap_or_else(|| "single".to_owned());
    if !matches!(split_mode.as_str(), "module" | "single") {
        eprintln!(
            "tauten proofs extract: invalid split mode `{split_mode}` (expected `module` or `single`)"
        );
        return ExitCode::from(2);
    }
    let sequential = if no_sequential {
        false
    } else {
        config.proofs.sequential
    };

    // Parse kernel Cargo.toml to detect package name and workspace-inherited fields.
    let kernel_toml_text = match fs::read_to_string(crate_abs.join("Cargo.toml")) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("tauten proofs extract: failed to read kernel Cargo.toml: {e}");
            return ExitCode::FAILURE;
        }
    };
    let kernel_toml: toml::Value = match toml::from_str(&kernel_toml_text) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("tauten proofs extract: failed to parse kernel Cargo.toml: {e}");
            return ExitCode::FAILURE;
        }
    };
    let pkg_table = match kernel_toml.get("package").and_then(toml::Value::as_table) {
        Some(t) => t,
        None => {
            eprintln!("tauten proofs extract: kernel Cargo.toml missing [package]");
            return ExitCode::FAILURE;
        }
    };
    let pkg_name = match pkg_table.get("name").and_then(toml::Value::as_str) {
        Some(n) => n.to_owned(),
        None => {
            eprintln!("tauten proofs extract: kernel Cargo.toml missing package.name");
            return ExitCode::FAILURE;
        }
    };
    let llbc_name = pkg_name.replace('-', "_");

    // Preserve relative path inside shadow workspace (e.g. `crates/gripsack-kernel`)
    // so Aeneas emits identical `Source: 'crates/...'` comments.
    let shadow_rel: PathBuf = crate_abs
        .strip_prefix(&root)
        .map(Path::to_path_buf)
        .unwrap_or_else(|_| {
            PathBuf::from("crates").join(
                crate_abs
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or(&pkg_name),
            )
        });
    let shadow_member = shadow_rel.to_string_lossy().replace('\\', "/");

    let mut inherited_pkg_lines = Vec::new();
    let root_manifest = root.join("Cargo.toml");
    if root_manifest.is_file()
        && let Ok(root_text) = fs::read_to_string(&root_manifest)
        && let Ok(root_val) = toml::from_str::<toml::Value>(&root_text)
        && let Some(ws_pkg) = root_val
            .get("workspace")
            .and_then(|w| w.get("package"))
            .and_then(toml::Value::as_table)
    {
        for (k, v) in pkg_table {
            if v.as_table()
                .and_then(|t| t.get("workspace"))
                .and_then(toml::Value::as_bool)
                == Some(true)
                && let Some(ws_val) = ws_pkg.get(k)
            {
                inherited_pkg_lines.push(format!("{k} = {ws_val}"));
            }
        }
    }

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let work = env::temp_dir().join(format!(
        "tauten-proofs-extract-{}-{nanos}",
        std::process::id()
    ));
    let _guard = TempDirGuard(work.clone());

    let shadow_crate = work.join(&shadow_rel);
    if let Err(e) = copy_dir_skip_target(&crate_abs, &shadow_crate) {
        eprintln!("tauten proofs extract: failed to prepare shadow workspace: {e}");
        return ExitCode::FAILURE;
    }

    let mut shadow_toml =
        format!("[workspace]\nmembers = [\"{shadow_member}\"]\nresolver = \"2\"\n");
    if !inherited_pkg_lines.is_empty() {
        shadow_toml.push_str("\n[workspace.package]\n");
        for line in &inherited_pkg_lines {
            shadow_toml.push_str(line);
            shadow_toml.push('\n');
        }
    }
    if let Err(e) = fs::write(work.join("Cargo.toml"), shadow_toml) {
        eprintln!("tauten proofs extract: failed to write shadow Cargo.toml: {e}");
        return ExitCode::FAILURE;
    }

    let started = Instant::now();
    let llbc_path = work.join(format!("{llbc_name}.llbc"));
    let out_dir = work.join("out");
    if let Err(e) = fs::create_dir_all(&out_dir) {
        eprintln!("tauten proofs extract: failed to create output dir: {e}");
        return ExitCode::FAILURE;
    }

    let mut charon_cmd = Command::new("charon");
    charon_cmd
        .args(["cargo", "--preset=aeneas", "--dest-file"])
        .arg(&llbc_path)
        .args(["--", "--lib"])
        .current_dir(&shadow_crate)
        .env("CARGO_TARGET_DIR", work.join("target"));
    // Avoid ~4-minute stalls in `--network none` containers when `charon cargo`
    // invokes `cargo miri setup` (#269): default `CARGO_NET_OFFLINE=true` unless
    // the caller explicitly set it.
    if env::var_os("CARGO_NET_OFFLINE").is_none() {
        charon_cmd.env("CARGO_NET_OFFLINE", "true");
        if !json {
            eprintln!(
                "tauten proofs extract: running charon offline (CARGO_NET_OFFLINE=true; any `cargo miri setup` / `cfg-if` fallback message below is expected)"
            );
        }
    }
    let charon_status = charon_cmd.status();
    match charon_status {
        Ok(s) if s.success() => {}
        Ok(s) => {
            eprintln!("tauten proofs extract: charon exited with {s}");
            return ExitCode::FAILURE;
        }
        Err(e) => {
            eprintln!("tauten proofs extract: failed to spawn `charon`: {e}");
            return ExitCode::FAILURE;
        }
    }

    let mut aeneas_cmd = Command::new("aeneas");
    aeneas_cmd.args(["-backend", "lean", "-no-progress-bar", "-abort-on-error"]);
    if sequential {
        aeneas_cmd.arg("-sequential");
    }
    aeneas_cmd.arg("-dest").arg(&out_dir).arg(&llbc_path);
    match aeneas_cmd.status() {
        Ok(s) if s.success() => {}
        Ok(s) => {
            eprintln!("tauten proofs extract: aeneas exited with {s}");
            return ExitCode::FAILURE;
        }
        Err(e) => {
            eprintln!("tauten proofs extract: failed to spawn `aeneas`: {e}");
            return ExitCode::FAILURE;
        }
    }

    let crate_pascal = match find_single_lean_file(&out_dir) {
        Ok((_, stem)) => stem,
        Err(e) => {
            eprintln!("tauten proofs extract: {e}");
            return ExitCode::FAILURE;
        }
    };

    if split_mode == "module" {
        let split_opts = SplitOptions {
            crate_pascal: Some(crate_pascal.clone()),
            import_root,
            strict_discriminant_names: false,
        };
        if let Err(err) = write_split_dir(&out_dir, &split_opts) {
            eprintln!("tauten proofs extract: split-lean FAIL: {err}");
            return ExitCode::FAILURE;
        }
    }

    let expected = match collect_lean_tree(&out_dir) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("tauten proofs extract: {e}");
            return ExitCode::FAILURE;
        }
    };
    let elapsed_ms = started.elapsed().as_millis();

    if check_only {
        let actual = match collect_scoped_lean_tree(&extracted_abs, &crate_pascal) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("tauten proofs extract --check: {e}");
                return ExitCode::FAILURE;
            }
        };
        let diffs = diff_lean_trees(&expected, &actual);
        if !diffs.is_empty() {
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "ok": false,
                        "crate": pkg_name,
                        "crate_pascal": crate_pascal,
                        "split": split_mode,
                        "diffs": diffs,
                        "elapsed_ms": elapsed_ms,
                    }))
                    .unwrap_or_default()
                );
            } else {
                eprintln!(
                    "tauten proofs extract --check: DRIFT detected for `{pkg_name}` ({} difference(s)):",
                    diffs.len()
                );
                for d in &diffs {
                    eprintln!("  - {d}");
                }
            }
            return ExitCode::FAILURE;
        }
        if json {
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "ok": true,
                    "crate": pkg_name,
                    "crate_pascal": crate_pascal,
                    "split": split_mode,
                    "files": expected.len(),
                    "elapsed_ms": elapsed_ms,
                }))
                .unwrap_or_default()
            );
        } else {
            println!(
                "tauten proofs extract --check: OK for `{pkg_name}` ({} Lean file(s), 0 diffs in {:.2}s)",
                expected.len(),
                elapsed_ms as f64 / 1000.0
            );
        }
        return ExitCode::SUCCESS;
    }

    if let Err(e) = fs::create_dir_all(&extracted_abs) {
        eprintln!(
            "tauten proofs extract: failed to create `{}`: {e}",
            extracted_abs.display()
        );
        return ExitCode::FAILURE;
    }
    let old_top = extracted_abs.join(format!("{crate_pascal}.lean"));
    if old_top.is_file() {
        let _ = fs::remove_file(&old_top);
    }
    let old_dir = extracted_abs.join(&crate_pascal);
    if old_dir.is_dir()
        && let Err(e) = fs::remove_dir_all(&old_dir)
    {
        eprintln!(
            "tauten proofs extract: failed to clean `{}`: {e}",
            old_dir.display()
        );
        return ExitCode::FAILURE;
    }
    for (rel, content) in &expected {
        let dest = extracted_abs.join(rel);
        if let Some(parent) = dest.parent()
            && let Err(e) = fs::create_dir_all(parent)
        {
            eprintln!(
                "tauten proofs extract: failed to create `{}`: {e}",
                parent.display()
            );
            return ExitCode::FAILURE;
        }
        if let Err(e) = fs::write(&dest, content) {
            eprintln!(
                "tauten proofs extract: failed to write `{}`: {e}",
                dest.display()
            );
            return ExitCode::FAILURE;
        }
    }

    if json {
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "ok": true,
                "crate": pkg_name,
                "crate_pascal": crate_pascal,
                "split": split_mode,
                "extracted": extracted_abs,
                "files": expected.len(),
                "elapsed_ms": elapsed_ms,
            }))
            .unwrap_or_default()
        );
    } else {
        println!(
            "tauten proofs extract: wrote {} Lean file(s) for `{pkg_name}` to {} in {:.2}s",
            expected.len(),
            extracted_abs.display(),
            elapsed_ms as f64 / 1000.0
        );
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let mut args: Vec<String> = env::args().skip(1).collect();
    // When invoked via `cargo tauten <subcommand>`, Cargo passes `tauten` as arg 1.
    if args.first().map(String::as_str) == Some("tauten") {
        args.remove(0);
    }
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        usage();
        return ExitCode::SUCCESS;
    }
    if matches!(args[0].as_str(), "-V" | "--version") {
        println!("cargo-tauten {}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }

    let subcmd = args[0].as_str();
    if subcmd == "split-lean" {
        return run_split_lean(&args[1..]);
    }
    if subcmd == "proofs" && args.get(1).map(String::as_str) == Some("extract") {
        return run_proofs_extract(&args[2..]);
    }
    let before_dash: &[String] = match args[1..].iter().position(|a| a == "--") {
        Some(pos) => &args[1..1 + pos],
        None => &args[1..],
    };
    if before_dash.iter().any(|a| a == "-h" || a == "--help") {
        usage();
        return ExitCode::SUCCESS;
    }
    let Some((_, accepted)) = SUBCOMMANDS.iter().find(|(name, _)| *name == subcmd) else {
        eprintln!("tauten-v2: unknown subcommand `{subcmd}`");
        usage();
        return ExitCode::from(2);
    };
    let opts = match CommonOpts::parse(subcmd, accepted, &args[1..]) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("tauten-v2 {subcmd}: {e}");
            return ExitCode::from(2);
        }
    };

    match subcmd {
        "extract" => {
            let Extracted {
                facts_dir,
                crates,
                elapsed_ms,
                ..
            } = match find_workspace(&opts).and_then(|ws| load_facts(&opts, &ws)) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let elapsed_ms = elapsed_ms.unwrap_or(0);
            let summary = summarize(&crates);
            if opts.json {
                let report = serde_json::json!({
                    "elapsed_ms": elapsed_ms,
                    "facts_dir": facts_dir,
                    "summary": summary,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).unwrap_or_default()
                );
            } else {
                println!(
                    "tauten-v2: extracted {} crate(s), {} items, {} ADTs, {} call edges, {} captures, {} dyn coercions, {} unsafe sites, {} drops, {} await-live types in {:.2}s ({})",
                    summary.crates,
                    summary.items,
                    summary.adts,
                    summary.calls,
                    summary.captures,
                    summary.dyn_coercions,
                    summary.unsafe_sites,
                    summary.drops,
                    summary.await_live_types,
                    elapsed_ms as f64 / 1000.0,
                    facts_dir.display(),
                );
            }
            ExitCode::SUCCESS
        }

        "check" => {
            let (root, crates, config) = match load_facts_and_config(&opts) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let report = analyze_workspace(&crates, &config, Some(&root));
            if opts.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).unwrap_or_default()
                );
            } else {
                for d in &report.diagnostics {
                    print_diagnostic(d);
                }
                println!(
                    "tauten-v2 check: {} error(s), {} warning(s) across {} crate(s) (kernel budget_clean={})",
                    report.error_count,
                    report.warning_count,
                    reported(&crates).len(),
                    report.effects.budget_clean,
                );
            }
            if report.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }

        "audit" => {
            let (root, crates, config) = match load_facts_and_config(&opts) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let report = match analyze_resolved(&crates, &config, &root) {
                Ok(r) => r,
                Err(code) => return code,
            };
            let unwind_errors: Vec<&Diagnostic> = report
                .diagnostics
                .iter()
                .filter(|d| d.rule == "TAU-U003")
                .collect();
            if opts.json {
                let payload = serde_json::json!({
                    "audit": report.audit,
                    "extern_c_unwind_errors": unwind_errors,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                println!(
                    "tauten-v2 audit: {} direct unsafe items, {} transitive unsafe items, {} total unsafe sites, {} exported extern fn(s)",
                    report.audit.direct_unsafe_items,
                    report.audit.transitive_unsafe_items,
                    report.audit.total_unsafe_sites,
                    report.audit.exported_extern_fns.len(),
                );
                for (k, c) in &report.audit.unsafe_by_crate {
                    if c.unsafe_sites > 0 || c.transitive_items > 0 || c.ffi_items > 0 {
                        println!(
                            "  crate {k}: direct_items={}, transitive_items={}, sites={}, ffi_items={}",
                            c.direct_items, c.transitive_items, c.unsafe_sites, c.ffi_items
                        );
                    }
                }
                if !report.audit.unsafe_by_kind.is_empty() {
                    let kinds: Vec<String> = report
                        .audit
                        .unsafe_by_kind
                        .iter()
                        .map(|(k, v)| format!("{k}={v}"))
                        .collect();
                    println!("  by kind: {}", kinds.join(", "));
                }
                for d in &unwind_errors {
                    print_diagnostic(d);
                }
            }
            if unwind_errors.is_empty() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }

        "effects" => {
            let (root, crates, config) = match load_facts_and_config(&opts) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let report = match analyze_resolved(&crates, &config, &root) {
                Ok(r) => r,
                Err(code) => return code,
            };
            let lock = report.effects.to_lock();

            if let Some(rel_lock) = &opts.lock_path {
                let full_lock = if rel_lock.is_absolute() {
                    rel_lock.clone()
                } else {
                    root.join(rel_lock)
                };
                if opts.record {
                    let json = serde_json::to_string_pretty(&lock).unwrap_or_default();
                    if let Err(e) = fs::write(&full_lock, format!("{json}\n")) {
                        eprintln!(
                            "tauten-v2 effects: failed to write {}: {e}",
                            full_lock.display()
                        );
                        return ExitCode::FAILURE;
                    }
                    println!("tauten-v2 effects: recorded {}", full_lock.display());
                    return ExitCode::SUCCESS;
                }
                match fs::read_to_string(&full_lock)
                    .ok()
                    .and_then(|s| serde_json::from_str::<EffectsLock>(&s).ok())
                {
                    Some(prev) if prev == lock => {
                        println!(
                            "tauten-v2 effects: lock {} is up to date",
                            full_lock.display()
                        );
                    }
                    Some(_) => {
                        eprintln!(
                            "error[TAU-E002]: inferred effects drifted from {} (re-run with `--lock --record` after review)",
                            full_lock.display()
                        );
                        return ExitCode::FAILURE;
                    }
                    None => {
                        eprintln!(
                            "error[TAU-E002]: effects lock {} missing or invalid (run with `--lock --record`)",
                            full_lock.display()
                        );
                        return ExitCode::FAILURE;
                    }
                }
            }

            if opts.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report.effects).unwrap_or_default()
                );
            } else {
                println!(
                    "tauten-v2 effects: {} nodes, {} edges, budget_clean={}",
                    report.effects.nodes, report.effects.edges, report.effects.budget_clean
                );
                for (crate_name, effs) in &report.effects.by_crate {
                    let display = if effs.is_empty() {
                        "pure".to_owned()
                    } else {
                        effs.join(", ")
                    };
                    println!("  crate {crate_name}: [{display}]");
                }
                for (comp_name, effs) in &report.effects.by_component {
                    let display = if effs.is_empty() {
                        "pure".to_owned()
                    } else {
                        effs.join(", ")
                    };
                    if let Some(unmodeled) =
                        report.effects.unmodeled_external_in_pure.get(comp_name)
                    {
                        println!(
                            "  component {comp_name}: [{display}] (unmodeled external crates: {})",
                            unmodeled.join(", ")
                        );
                    } else {
                        println!("  component {comp_name}: [{display}]");
                    }
                }
                let eff_diags: Vec<&Diagnostic> = report
                    .diagnostics
                    .iter()
                    .filter(|d| d.rule == "TAU-E001" || d.rule == "TAU-E003")
                    .collect();
                for d in &eff_diags {
                    print_diagnostic(d);
                }
            }
            let has_eff_errors = report.diagnostics.iter().any(|d| {
                (d.rule == "TAU-E001" || d.rule == "TAU-E003") && d.severity == Severity::Error
            });
            if report.effects.budget_clean && !has_eff_errors {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }

        "startup" => {
            let (root, crates, config) = match load_facts_and_config(&opts) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let report = match analyze_resolved(&crates, &config, &root) {
                Ok(r) => r,
                Err(code) => return code,
            };
            if let Some(maybe_path) = &opts.write_ratchet {
                let ratchet = compute_startup_ratchet(&report.startup);
                let ratchet_path = maybe_path
                    .clone()
                    .or_else(|| config.startup.ratchet_file.as_ref().map(PathBuf::from))
                    .unwrap_or_else(|| PathBuf::from("tauten-startup-ratchet.toml"));
                let full = if ratchet_path.is_absolute() {
                    ratchet_path
                } else {
                    root.join(ratchet_path)
                };
                if let Err(code) = guard_shrink_only_ratchet(
                    "startup",
                    &full,
                    opts.allow_increase,
                    StartupRatchet::load_file,
                    |prev| ratchet.check_shrink_from(prev),
                ) {
                    return code;
                }
                if let Err(e) = ratchet.write_file(&full) {
                    eprintln!("tauten-v2 startup: failed to write {}: {e}", full.display());
                    return ExitCode::FAILURE;
                }
                let total_sites: u32 = ratchet.ambient.values().sum();
                println!(
                    "tauten-v2 startup: wrote {} item(s) ({total_sites} ambient site(s)) to {}",
                    ratchet.ambient.len(),
                    full.display()
                );
                return ExitCode::SUCCESS;
            }
            let startup_diags: Vec<&Diagnostic> = report
                .diagnostics
                .iter()
                .filter(|d| d.rule == "TAU-S050" || d.rule == "TAU-S051")
                .collect();
            let startup_errors = startup_diags
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .count();
            if opts.json {
                let payload = serde_json::json!({
                    "startup": report.startup,
                    "diagnostics": startup_diags,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                println!(
                    "tauten-v2 startup: {} startup entrypoint(s), {} ambient call site(s) outside startup ({} enforced items)",
                    report.startup.startup_entries.len(),
                    report.startup.ambient_sites.len(),
                    report.startup.enforced_ambient_by_item.len(),
                );
                for d in &startup_diags {
                    print_diagnostic(d);
                }
            }
            if startup_errors == 0 {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }

        "persisted" => {
            let (root, crates, config) = match load_facts_and_config(&opts) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let report = match analyze_resolved(&crates, &config, &root) {
                Ok(r) => r,
                Err(code) => return code,
            };
            if let Some(maybe_path) = &opts.write_ratchet {
                let ratchet = compute_persisted_ratchet(&report.persisted);
                let ratchet_path = maybe_path
                    .clone()
                    .or_else(|| config.persisted.ratchet_file.as_ref().map(PathBuf::from))
                    .unwrap_or_else(|| PathBuf::from("tauten-persisted-ratchet.toml"));
                let full = if ratchet_path.is_absolute() {
                    ratchet_path
                } else {
                    root.join(ratchet_path)
                };
                if let Err(code) = guard_shrink_only_ratchet(
                    "persisted",
                    &full,
                    opts.allow_increase,
                    PersistedRatchet::load_file,
                    |prev| ratchet.check_shrink_from(prev),
                ) {
                    return code;
                }
                if let Err(e) = ratchet.write_file(&full) {
                    eprintln!(
                        "tauten-v2 persisted: failed to write {}: {e}",
                        full.display()
                    );
                    return ExitCode::FAILURE;
                }
                println!(
                    "tauten-v2 persisted: wrote {} uncovered boundary ADT(s) to {}",
                    ratchet.unmarked_boundaries.len(),
                    full.display()
                );
                return ExitCode::SUCCESS;
            }
            if opts.record {
                let lock_path = root.join(&config.persisted.lock_file);
                if let Err(e) = write_persisted_lock(&lock_path, &report.persisted.lock) {
                    eprintln!(
                        "tauten-v2 persisted: failed to write {}: {e}",
                        lock_path.display()
                    );
                    return ExitCode::FAILURE;
                }
                println!(
                    "tauten-v2 persisted: recorded {} root(s) covering {} local ADT(s) ({} unfollowed external) to {}",
                    report.persisted.root_count,
                    report.persisted.total_covered_adts,
                    report.persisted.total_unfollowed_external,
                    lock_path.display()
                );
                return ExitCode::SUCCESS;
            }
            let pers_diags: Vec<&Diagnostic> = report
                .diagnostics
                .iter()
                .filter(|d| d.rule == "TAU-P001" || d.rule == "TAU-P002")
                .collect();
            let pers_errors = pers_diags
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .count();
            if opts.json {
                let payload = serde_json::json!({
                    "persisted": report.persisted,
                    "diagnostics": pers_diags,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                println!(
                    "tauten-v2 persisted: {} root(s), {} covered local ADT(s), {} unfollowed external type(s), {} uncovered serialization boundary ADT(s)",
                    report.persisted.root_count,
                    report.persisted.total_covered_adts,
                    report.persisted.total_unfollowed_external,
                    report.persisted.uncovered_boundaries.len(),
                );
                for d in &pers_diags {
                    print_diagnostic(d);
                }
            }
            if pers_errors == 0 {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }

        "modules" => {
            let (root, crates, config) = match load_facts_and_config(&opts) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let report = match analyze_resolved(&crates, &config, &root) {
                Ok(r) => r,
                Err(code) => return code,
            };
            if let Some(maybe_path) = &opts.write_ratchet {
                let mut ratchet = ModuleRatchet::default();
                for v in &report.modules.boundary_violations {
                    ratchet
                        .violations
                        .insert(format!("{} -> {}", v.from_module, v.to_module), v.count);
                }
                let ratchet_path = maybe_path
                    .clone()
                    .or_else(|| config.modules.ratchet_file.as_ref().map(PathBuf::from))
                    .unwrap_or_else(|| PathBuf::from("tauten-modules-ratchet.toml"));
                let full = if ratchet_path.is_absolute() {
                    ratchet_path
                } else {
                    root.join(ratchet_path)
                };
                if let Err(code) = guard_shrink_only_ratchet(
                    "modules",
                    &full,
                    opts.allow_increase,
                    ModuleRatchet::load_file,
                    |prev| ratchet.check_shrink_from(prev),
                ) {
                    return code;
                }
                if let Err(e) = ratchet.write_file(&full) {
                    eprintln!("tauten-v2 modules: failed to write {}: {e}", full.display());
                    return ExitCode::FAILURE;
                }
                println!(
                    "tauten-v2 modules: wrote {} baseline violation(s) to {}",
                    ratchet.violations.len(),
                    full.display()
                );
                return ExitCode::SUCCESS;
            }

            let mod_errors: Vec<&Diagnostic> = report
                .diagnostics
                .iter()
                .filter(|d| d.rule.starts_with("TAU-M") && d.severity == Severity::Error)
                .collect();
            if opts.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report.modules).unwrap_or_default()
                );
            } else {
                for cr in &report.modules.crates {
                    println!(
                        "crate {}: {} module(s), ~{} lines, {} in cycle(s) ({:.0}%)",
                        cr.crate_name,
                        cr.total_modules,
                        cr.estimated_lines,
                        cr.modules_in_cycles,
                        cr.cycle_line_share * 100.0
                    );
                    for cyc in &cr.cycles {
                        let breaks: Vec<String> = cyc
                            .breaking_edges
                            .iter()
                            .take(3)
                            .map(|e| format!("{} -> {} ({})", e.from, e.to, e.count))
                            .collect();
                        println!(
                            "  cycle ({} modules, {:.0}% lines): {} | smallest edges: {}",
                            cyc.modules.len(),
                            cyc.line_share * 100.0,
                            cyc.modules
                                .iter()
                                .take(6)
                                .cloned()
                                .collect::<Vec<_>>()
                                .join(", "),
                            breaks.join("; ")
                        );
                    }
                }
                for d in report
                    .diagnostics
                    .iter()
                    .filter(|d| d.rule.starts_with("TAU-M"))
                {
                    print_diagnostic(d);
                }
            }
            if mod_errors.is_empty() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }

        "structure" => {
            let (root, crates, config) = match load_facts_and_config(&opts) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let report = match analyze_resolved(&crates, &config, &root) {
                Ok(r) => r,
                Err(code) => return code,
            };
            if let Some(maybe_path) = &opts.write_ratchet {
                let ratchet = report.structure.build_ratchet(&config.structure);
                let ratchet_path = maybe_path
                    .clone()
                    .or_else(|| config.structure.ratchet_file.as_ref().map(PathBuf::from))
                    .unwrap_or_else(|| PathBuf::from("tauten-structure-ratchet.toml"));
                let full = if ratchet_path.is_absolute() {
                    ratchet_path
                } else {
                    root.join(ratchet_path)
                };
                if let Err(code) = guard_shrink_only_ratchet(
                    "structure",
                    &full,
                    opts.allow_increase,
                    StructureRatchet::load_file,
                    |prev| ratchet.check_shrink_from(prev),
                ) {
                    return code;
                }
                if let Err(e) = ratchet.write_file(&full) {
                    eprintln!(
                        "tauten-v2 structure: failed to write {}: {e}",
                        full.display()
                    );
                    return ExitCode::FAILURE;
                }
                println!(
                    "tauten-v2 structure: wrote shrink-only ratchet to {} (cog={}, nesting={}, files={}, adts={}, panics={})",
                    full.display(),
                    ratchet.cognitive_complexity.len(),
                    ratchet.nesting_depth.len(),
                    ratchet.file_prod_sloc.len(),
                    ratchet.adts.len(),
                    ratchet.panics.len(),
                );
                return ExitCode::SUCCESS;
            }

            let struct_diags: Vec<&Diagnostic> = report
                .diagnostics
                .iter()
                .filter(|d| d.rule.starts_with("TAU-C") || d.rule == "TAU-U004")
                .collect();
            let struct_errors = struct_diags
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .count();

            if opts.json {
                let payload = serde_json::json!({
                    "structure": report.structure,
                    "diagnostics": struct_diags,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                let s = &report.structure.summary;
                let top = opts.top;
                println!(
                    "tauten-v2 structure: {} file(s), {} prod SLOC ({} test SLOC), peak cog={}, peak nesting={}, peak struct fields={}, peak enum variants={}, peak inherent methods={}, {} prod panic site(s)",
                    s.total_files,
                    s.total_prod_sloc,
                    s.total_test_sloc,
                    s.max_cognitive_complexity,
                    s.max_nesting_depth,
                    s.max_struct_fields,
                    s.max_enum_variants,
                    s.max_inherent_methods,
                    s.total_panic_sites,
                );

                if !report.structure.files.is_empty() && top > 0 {
                    println!(
                        "\nHotspot files (top {}):",
                        top.min(report.structure.files.len())
                    );
                    println!(
                        "  {:>6} {:>6} {:>5} {:>6} {:>7}  file",
                        "prod", "test", "items", "cog", "cog/100"
                    );
                    for f in report.structure.files.iter().take(top) {
                        println!(
                            "  {:>6} {:>6} {:>5} {:>6} {:>7.1}  {}",
                            f.prod_sloc,
                            f.test_sloc,
                            f.prod_items,
                            f.total_cognitive,
                            f.cognitive_per_100_sloc,
                            f.file
                        );
                    }
                }

                if !report.structure.functions.is_empty() && top > 0 {
                    println!(
                        "\nHotspot functions (top {}):",
                        top.min(report.structure.functions.len())
                    );
                    println!(
                        "  {:>5} {:>5} {:>5} {:>5}  function [location]",
                        "cog", "cyc", "nest", "sloc"
                    );
                    for f in report.structure.functions.iter().take(top) {
                        let loc = if f.span.file.is_empty() {
                            String::new()
                        } else {
                            format!(" [{}:{}]", f.span.file, f.span.line)
                        };
                        println!(
                            "  {:>5} {:>5} {:>5} {:>5}  {}{}",
                            f.cognitive_complexity,
                            f.cyclomatic_complexity,
                            f.max_nesting,
                            f.sloc,
                            f.def_path,
                            loc
                        );
                    }
                }

                if !report.structure.adts.is_empty() && top > 0 {
                    println!(
                        "\nHigh-surface ADTs (top {}):",
                        top.min(report.structure.adts.len())
                    );
                    println!(
                        "  {:>7} {:>6} {:>8} {:>7}  adt [location]",
                        "kind", "fields", "variants", "methods"
                    );
                    for a in report.structure.adts.iter().take(top) {
                        let loc = if a.span.file.is_empty() {
                            String::new()
                        } else {
                            format!(" [{}:{}]", a.span.file, a.span.line)
                        };
                        println!(
                            "  {:>7} {:>6} {:>8} {:>7}  {}{}",
                            a.kind, a.fields, a.variants, a.inherent_methods, a.def_path, loc
                        );
                    }
                }

                if !struct_diags.is_empty() {
                    println!();
                    for d in &struct_diags {
                        print_diagnostic(d);
                    }
                }
            }
            if struct_errors == 0 {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }

        "advise" => {
            let (root, crates, config) = match load_facts_and_config(&opts) {
                Ok(v) => v,
                Err(code) => return code,
            };
            let analysis = match analyze_resolved(&crates, &config, &root) {
                Ok(r) => r,
                Err(code) => return code,
            };
            let advise = analyze_advise(&crates, &config, &analysis, Some(&root));
            if opts.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&advise).unwrap_or_default()
                );
            } else if opts.markdown {
                print!("{}", advise.render_markdown(opts.top));
            } else {
                println!(
                    "tauten-v2 advise: {} open opportunity(ies) across {} crate(s) (phase1={}, phase2={}, phase3={}, accepted={}, stale_accepted={}, active_ratchets={})",
                    advise.total_opportunities,
                    advise.crates,
                    advise.phase1_count,
                    advise.phase2_count,
                    advise.phase3_count,
                    advise.accepted_count,
                    advise.stale_accepted.len(),
                    advise.ratchet_debt.total_entries(),
                );
                for phase in [
                    AdvisePhase::Phase1BoundaryLocks,
                    AdvisePhase::Phase2RatchetBurndown,
                    AdvisePhase::Phase3DomainPrimitives,
                ] {
                    let phase_items: Vec<_> =
                        advise.items.iter().filter(|i| i.phase == phase).collect();
                    println!("\n{} ({}):", phase.title(), phase_items.len());
                    if phase_items.is_empty() {
                        println!("  [clean]");
                        continue;
                    }
                    for item in phase_items.iter().take(opts.top) {
                        let loc = item
                            .span
                            .as_ref()
                            .filter(|s| !s.file.is_empty())
                            .map(|s| format!(" [{}:{}]", s.file, s.line))
                            .unwrap_or_default();
                        println!(
                            "  [{}] ({}) {}{loc}: {}",
                            item.id,
                            basis_tag(item.claim_basis),
                            item.target,
                            item.summary
                        );
                        println!("    action: {}", item.action);
                    }
                    if phase_items.len() > opts.top {
                        println!(
                            "  ...and {} more (pass --top {})",
                            phase_items.len() - opts.top,
                            phase_items.len()
                        );
                    }
                }
                if !advise.accepted_items.is_empty() {
                    println!(
                        "\nAudited Accepted Waivers ({}):",
                        advise.accepted_items.len()
                    );
                    for acc in &advise.accepted_items {
                        println!("  [{}] {}: {}", acc.id, acc.target, acc.reason);
                    }
                }
                if !advise.stale_accepted.is_empty() {
                    println!(
                        "\nStale [advise.accepted] Entries ({}):",
                        advise.stale_accepted.len()
                    );
                    for stale in &advise.stale_accepted {
                        println!("  - {stale}");
                    }
                }
            }
            // `advise` is strictly non-blocking and always exits 0 (#246).
            ExitCode::SUCCESS
        }

        "emit-lean" => {
            let root = opts.repo_root();
            let out_dir = opts
                .out_dir
                .clone()
                .unwrap_or_else(|| root.join("target/tauten-v2/lean"));
            let driver = match find_driver_bin() {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("tauten-v2: {e}");
                    return ExitCode::from(2);
                }
            };
            // Use a dedicated target directory for `emit-lean` so warm `extract`/`check`
            // Cargo fingerprints never skip emission (#228).
            let lean_target_dir = match &opts.target_dir {
                Some(td) => td.join("emit-lean"),
                None => root.join("target/tauten-v2-lean"),
            };
            if let Err(e) = fs::create_dir_all(&out_dir) {
                eprintln!(
                    "tauten-v2 emit-lean: failed to create {}: {e}",
                    out_dir.display()
                );
                return ExitCode::FAILURE;
            }
            // If specific `-p <pkg>` package(s) were passed and the target dir is
            // already warm, clean only those workspace packages (leaving external
            // dependencies cached) so `tauten-driver` always emits fresh `.lean` files.
            if lean_target_dir.exists() {
                let mut clean_pkgs: Vec<&str> = Vec::new();
                let mut idx = 0;
                while idx < opts.extra_cargo.len() {
                    if (opts.extra_cargo[idx] == "-p" || opts.extra_cargo[idx] == "--package")
                        && let Some(pkg) = opts.extra_cargo.get(idx + 1)
                    {
                        clean_pkgs.push(pkg.as_str());
                        idx += 2;
                        continue;
                    }
                    idx += 1;
                }
                if !clean_pkgs.is_empty() {
                    let mut clean_cmd = Command::new("cargo");
                    clean_cmd.arg("clean");
                    if let Some(mp) = &opts.manifest_path {
                        clean_cmd.arg("--manifest-path").arg(mp);
                    }
                    for pkg in clean_pkgs {
                        clean_cmd.arg("-p").arg(pkg);
                    }
                    clean_cmd.env("CARGO_TARGET_DIR", &lean_target_dir);
                    if let Some(toolchain) = driver_toolchain() {
                        clean_cmd.env("RUSTUP_TOOLCHAIN", toolchain);
                    }
                    let _ = clean_cmd.status();
                }
            }
            let mut cmd = Command::new("cargo");
            cmd.arg("check");
            if let Some(mp) = &opts.manifest_path {
                cmd.arg("--manifest-path").arg(mp);
            }
            if opts.extra_cargo.is_empty() {
                cmd.arg("--workspace");
            } else {
                cmd.args(&opts.extra_cargo);
            }
            cmd.env("RUSTC_WORKSPACE_WRAPPER", &driver);
            cmd.env("TAUTEN_EMIT_LEAN_DIR", &out_dir);
            if opts.predicates_only {
                cmd.env("TAUTEN_EMIT_LEAN_PREDICATES_ONLY", "1");
            }
            cmd.env("CARGO_TARGET_DIR", &lean_target_dir);
            if let Some(toolchain) = driver_toolchain() {
                cmd.env("RUSTUP_TOOLCHAIN", toolchain);
            }
            let started = Instant::now();
            let status = match cmd.status() {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("tauten-v2 emit-lean: failed to run cargo: {e}");
                    return ExitCode::FAILURE;
                }
            };
            if !status.success() {
                return ExitCode::from(status.code().unwrap_or(1) as u8);
            }
            let lean_files: usize = fs::read_dir(&out_dir)
                .map(|rd| {
                    rd.filter_map(Result::ok)
                        .filter(|e| e.path().extension().and_then(|s| s.to_str()) == Some("lean"))
                        .count()
                })
                .unwrap_or(0);
            if lean_files == 0 {
                eprintln!(
                    "tauten-v2 emit-lean: error: zero .lean files emitted into {} (pass `-p <crate>` or clean {})",
                    out_dir.display(),
                    lean_target_dir.display()
                );
                return ExitCode::FAILURE;
            }
            let elapsed_ms = started.elapsed().as_millis();
            println!(
                "tauten-v2 emit-lean: emitted {} pure Lean 4 file(s) to {} in {:.2}s",
                lean_files,
                out_dir.display(),
                elapsed_ms as f64 / 1000.0
            );
            ExitCode::SUCCESS
        }

        "init" => {
            if opts.agent_guide {
                print!("{}", agent_guide_markdown());
                return ExitCode::SUCCESS;
            }
            let Extracted { root, crates, .. } =
                match find_workspace(&opts).and_then(|ws| load_facts(&opts, &ws)) {
                    Ok(v) => v,
                    Err(code) => return code,
                };
            let report = match analyze_resolved(&crates, &V2Config::default(), &root) {
                Ok(r) => r,
                Err(code) => return code,
            };
            let join_handle_drops = report
                .diagnostics
                .iter()
                .filter(|d| d.rule == "TAU-A020")
                .count();

            let mut out = String::new();
            out.push_str("# Generated by `cargo tauten init` (tauten 2.0).\n");
            out.push_str(
                "# Currently-pure crates are locked to `effects = []`; edit budgets as you refactor.\n\n",
            );
            for (crate_name, effs) in &report.effects.by_crate {
                let comp_key = crate_name.replace('-', "_");
                out.push_str(&format!("[components.{comp_key}]\n"));
                out.push_str(&format!("match = [\"{crate_name}\"]\n"));
                if effs.is_empty() {
                    out.push_str("effects = []\n\n");
                } else {
                    let quoted: Vec<String> = effs.iter().map(|e| format!("\"{e}\"")).collect();
                    out.push_str(&format!("effects = [{}]\n\n", quoted.join(", ")));
                }
            }
            out.push_str("[protocol]\n");
            if join_handle_drops > 0 {
                out.push_str(&format!(
                    "# {join_handle_drops} pre-existing detached JoinHandle drop(s) detected (TAU-A020).\n"
                ));
                out.push_str("# Flip to `true` once handles are joined or supervised.\n");
                out.push_str("deny_join_handle_drop = false\n");
            } else {
                out.push_str("deny_join_handle_drop = true\n");
            }
            out.push_str("deny_extern_c_unwind = true\n\n");
            out.push_str("[modules]\n");
            out.push_str("cycle_warn_lines = 10000\n");
            out.push_str("cycle_warn_share = 0.50\n\n");
            let ss = &report.structure.summary;
            out.push_str(&format!(
                "# Optional structural health budgets (observed peaks: file_prod_sloc={}, cog={}, nesting={}, struct_fields={}, enum_variants={}, inherent_methods={}, prod_panics={}).\n",
                ss.max_file_prod_sloc,
                ss.max_cognitive_complexity,
                ss.max_nesting_depth,
                ss.max_struct_fields,
                ss.max_enum_variants,
                ss.max_inherent_methods,
                ss.total_panic_sites,
            ));
            out.push_str("# [structure]\n");
            out.push_str("# max_cognitive_complexity = 25\n");
            out.push_str("# max_nesting_depth = 4\n");
            out.push_str("# max_file_prod_sloc = 500\n");
            out.push_str("# max_inherent_methods = 30\n");
            out.push_str("# deny_panics = true\n");
            out.push_str("# ratchet_file = \"tauten-structure-ratchet.toml\"\n");

            if opts.write {
                let dest = opts
                    .config_path
                    .clone()
                    .unwrap_or_else(|| root.join("tauten.v2.toml"));
                if dest.exists() && !opts.force {
                    eprintln!(
                        "tauten init: {} already exists (pass --force to overwrite)",
                        dest.display()
                    );
                    return ExitCode::from(2);
                }
                if let Err(e) = fs::write(&dest, &out) {
                    eprintln!("tauten init: failed to write {}: {e}", dest.display());
                    return ExitCode::FAILURE;
                }
                let pure_count = report
                    .effects
                    .by_crate
                    .values()
                    .filter(|v| v.is_empty())
                    .count();
                println!(
                    "tauten init: wrote {} ({} crate(s), {} locked pure, {} pre-existing TAU-A020)",
                    dest.display(),
                    report.effects.by_crate.len(),
                    pure_count,
                    join_handle_drops
                );
            } else {
                print!("{out}");
            }
            ExitCode::SUCCESS
        }

        "proofs" => {
            let root = opts.repo_root();
            let script = if let Some(explicit) = &opts.script_path {
                if explicit.is_absolute() {
                    explicit.clone()
                } else {
                    root.join(explicit)
                }
            } else {
                let gate = root.join("proofs/gate.sh");
                let run = root.join("proofs/run.sh");
                if gate.is_file() {
                    gate
                } else if run.is_file() {
                    run
                } else {
                    eprintln!(
                        "tauten proofs: neither proofs/gate.sh nor proofs/run.sh found under {} (pass --script PATH)",
                        root.display()
                    );
                    return ExitCode::from(2);
                }
            };

            if opts.check_record && !script.is_file() {
                eprintln!("tauten proofs: {} not found", script.display());
                return ExitCode::FAILURE;
            }

            let started = Instant::now();
            let mut cmd = Command::new("bash");
            cmd.arg(&script)
                .current_dir(&root)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            if opts.update {
                cmd.arg("--update");
            }
            cmd.args(&opts.extra_cargo);

            // Stream stdout/stderr live in non-JSON mode while scanning for
            // `CALIBRATE_SUMMARY` so long Lean builds never appear hung (#233).
            let mut child = match cmd.spawn() {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("tauten proofs: failed to run {}: {e}", script.display());
                    return ExitCode::FAILURE;
                }
            };
            let stream_live = !opts.json;
            let stdout_pipe = child.stdout.take();
            let stderr_pipe = child.stderr.take();

            let out_handle = thread::spawn(move || -> Option<String> {
                let mut cal_line = None;
                if let Some(pipe) = stdout_pipe {
                    let reader = BufReader::new(pipe);
                    for line in reader.lines().map_while(Result::ok) {
                        if line.contains("CALIBRATE_SUMMARY") {
                            cal_line = Some(line.trim().to_owned());
                        }
                        if stream_live {
                            let mut out = std::io::stdout().lock();
                            let _ = writeln!(out, "{line}");
                            let _ = out.flush();
                        }
                    }
                }
                cal_line
            });

            let err_handle = thread::spawn(move || -> Option<String> {
                let mut cal_line = None;
                if let Some(pipe) = stderr_pipe {
                    let reader = BufReader::new(pipe);
                    for line in reader.lines().map_while(Result::ok) {
                        if line.contains("CALIBRATE_SUMMARY") {
                            cal_line = Some(line.trim().to_owned());
                        }
                        if stream_live {
                            let mut err = std::io::stderr().lock();
                            let _ = writeln!(err, "{line}");
                            let _ = err.flush();
                        }
                    }
                }
                cal_line
            });

            let status = match child.wait() {
                Ok(s) => s,
                Err(e) => {
                    eprintln!(
                        "tauten proofs: failed waiting for {}: {e}",
                        script.display()
                    );
                    return ExitCode::FAILURE;
                }
            };
            let out_cal = out_handle.join().ok().flatten();
            let err_cal = err_handle.join().ok().flatten();
            let elapsed_ms = started.elapsed().as_millis();

            let cal_line = out_cal.or(err_cal);
            let cal_failed = cal_line
                .as_deref()
                .is_some_and(|l| !l.contains("failures=0"));

            let ok = status.success() && !cal_failed;
            if opts.json {
                let payload = serde_json::json!({
                    "ok": ok,
                    "script": script,
                    "elapsed_ms": elapsed_ms,
                    "exit_code": status.code(),
                    "calibrate_summary": cal_line,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                println!(
                    "tauten proofs: {} in {:.2}s ({})",
                    if ok { "PASSED" } else { "FAILED" },
                    elapsed_ms as f64 / 1000.0,
                    script.display()
                );
            }
            if ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }

        other => unreachable!("`{other}` is in SUBCOMMANDS and has no implementation"),
    }
}
