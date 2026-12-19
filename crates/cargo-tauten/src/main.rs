//! `cargo tauten`: run the tauten strictness profile over a Cargo workspace.

mod baseline_file;
mod clippy;
mod draft;
mod generated;
mod init;
mod mutants;
mod obligations;
mod output;
mod persisted;
mod proofs;
mod scaffold;
mod tools;
mod workspace;
mod wrapper;

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use clap::{Parser, Subcommand, ValueEnum};
use tauten_check::baseline::{self, Baseline};
use tauten_check::diag::STRUCTURAL_SOURCE;
use tauten_check::persisted as persisted_lock;
use tauten_check::{Diagnostic, Profile, Tier};

/// Cargo packages the symlink as a regular file, so installs from crates.io
/// use the same lock as a build from the workspace.
pub const TOOLS_LOCK: &str = include_str!("../tools.lock.toml");

#[derive(Parser)]
#[command(name = "cargo", bin_name = "cargo")]
enum Cargo {
    /// Strictness profile for agent-written Rust.
    Tauten(Cli),
}

/// What `--version` prints: the crate version, or, for a binary the release
/// workflow built, the version and commit it was built from (#102).
const VERSION: &str = match option_env!("TAUTEN_BUILD_VERSION") {
    Some(version) => version,
    None => env!("CARGO_PKG_VERSION"),
};

#[derive(clap::Args)]
#[command(version = VERSION, about)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

/// Which workspace to check and how.
#[derive(clap::Args)]
struct Target {
    /// Path to Cargo.toml (default: discover from the current directory).
    #[arg(long)]
    manifest_path: Option<PathBuf>,
    /// Skip clippy and run only the structural checks.
    #[arg(long)]
    structure_only: bool,
    /// Assume a tier for a crate without editing its manifest
    /// (`name=tier`, or `*=tier` for every crate without one). For trial runs.
    #[arg(long = "assume-tier", value_name = "CRATE=TIER")]
    assume_tier: Vec<String>,
}

/// Which crates to check (`--package`).
#[derive(clap::Args, Default)]
struct Select {
    /// Check only this crate (repeatable). Rules that need the whole
    /// workspace are reported as not run, never as clean; other crates are
    /// neither scanned nor linted. A tier is needed only for the named
    /// crates (manifest or `--assume-tier`).
    #[arg(long = "package", value_name = "CRATE")]
    package: Vec<String>,
}

#[derive(Subcommand)]
enum Command {
    /// Inspect the pinned toolchain or run a command in its image.
    Tools(tools::Args),
    /// Test the Rust package suites against their committed survivor allowances.
    Mutants(mutants::Args),
    /// Run structural checks and clippy with the profile for each crate's tier.
    Check {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        select: Select,
        /// Output format.
        #[arg(long, value_enum, default_value_t = Format::Human)]
        format: Format,
        /// Baseline file (default: `tauten-baseline.json` in the workspace root, if present).
        #[arg(long)]
        baseline: Option<PathBuf>,
        /// Ignore any baseline file.
        #[arg(long, conflicts_with = "baseline")]
        no_baseline: bool,
        /// List every warning instead of a per-rule summary (human format).
        #[arg(long)]
        warnings: bool,
        /// Also translate the proved kernel crates (TAU-K004; needs Docker
        /// and the proofs image, about 30s; tool-missing is an error).
        #[arg(long)]
        extract: bool,
    },
    /// Before pushing: `check`, then the proof gate at ship level (only the
    /// mutants of claims whose inputs changed). Same as `verify --level ship`.
    Ship {
        #[command(flatten)]
        target: Target,
        /// Gate the working tree instead of a snapshot of `HEAD`.
        #[arg(long)]
        live: bool,
    },
    /// Run the cadence level: `fast` is `check`; `ship` adds the proof gate
    /// at ship level; `full` adds the whole proof gate (nightly, release).
    Verify {
        #[command(flatten)]
        target: Target,
        /// fast, ship or full.
        #[arg(long, value_enum)]
        level: VerifyLevel,
        /// Gate the working tree instead of a snapshot of `HEAD`.
        #[arg(long)]
        live: bool,
    },
    /// Record current error-level findings as the baseline (the ratchet).
    Baseline {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        select: Select,
        /// Baseline file (default: `tauten-baseline.json` in the workspace root).
        #[arg(long)]
        output: Option<PathBuf>,
        /// Allow the baseline to accept more findings than before.
        #[arg(long)]
        allow_increase: bool,
    },
    /// Propose a tier for every crate without one and write the agent profile;
    /// with `--proofs <crate>`, set up the proof tier for a kernel crate instead.
    Init {
        /// Path to Cargo.toml (default: discover from the current directory).
        #[arg(long)]
        manifest_path: Option<PathBuf>,
        /// Apply the plan (default: print it only).
        #[arg(long)]
        write: bool,
        /// Set up `proofs/` (Charon/Aeneas/Lean template) for this kernel crate.
        #[arg(long, value_name = "CRATE")]
        proofs: Option<String>,
        /// Rewrite `AGENTS.tauten.md` with this CLI's agent profile and
        /// change nothing else.
        #[arg(long, conflicts_with_all = ["write", "proofs"])]
        refresh_profile: bool,
    },
    /// Write a fresh workspace laid out as the agent profile describes: a
    /// kernel crate with one proved claim, a core crate with a capability,
    /// `#[effects]` and one `Evidence` check, and a thin edge binary.
    New {
        /// Directory to create; its name is the edge binary's package name.
        path: PathBuf,
        /// Depend on the `tauten` crate at this path instead of the
        /// crates.io release matching this cargo-tauten.
        #[arg(long, value_name = "DIR")]
        tauten_path: Option<PathBuf>,
    },
    /// Run the project's proof gate (`proofs/claims.toml`) and print one JSON
    /// outcome per claim: proved, drift, build-failed, audit-failed,
    /// mutant-survived or tool-missing. Records them in `proofs/claims.json`.
    Proofs {
        /// Path to Cargo.toml (default: discover from the current directory).
        #[arg(long, global = true)]
        manifest_path: Option<PathBuf>,
        /// Print the outcomes without updating `proofs/claims.json`.
        #[arg(long)]
        no_write: bool,
        /// Gate the working tree instead of a snapshot of `HEAD` (then any
        /// edit during the run is reported as drift).
        #[arg(long)]
        live: bool,
        /// `full` runs every mutant; `ship` re-runs only the mutants of
        /// claims whose recorded inputs changed and reuses the others.
        #[arg(long, value_enum, default_value_t = proofs::Level::Full)]
        level: proofs::Level,
        /// With `--level ship`: print what a ship run would re-run and why,
        /// and what it would be refused for, then stop. Starts no gate and
        /// writes nothing. Exit 0 a plan was computed, 1 a real run would be
        /// refused, 2 tauten could not run.
        #[arg(long)]
        plan: bool,
        /// Whether the committed `proofs/claims.json` is present, conserved
        /// (TAU-R002), fresh (TAU-R003), proved and, with `--require-level`,
        /// of that level. Read-only: no gate, no Docker, the record is not
        /// touched. Exit 0 every control passed, 1 one did not, 2 tauten
        /// could not run.
        #[arg(long, conflicts_with_all = ["plan", "no_write", "live"])]
        check_record: bool,
        /// With `--check-record`: the level the record must meet. `full`: a
        /// full-level record whose mutant results were all observed by it;
        /// `ship`: a record whose results all have a known origin. A record
        /// written before format version 3 meets neither.
        #[arg(long, value_enum, requires = "check_record")]
        require_level: Option<proofs::Required>,
        /// Only translate (`extract`): tools and extract stages, the first
        /// located translation error per crate.
        #[command(subcommand)]
        action: Option<ProofsAction>,
    },
    /// In kernel crates, list arithmetic and indexing findings (TAU-N001,
    /// TAU-N002, TAU-P003) as obligations: proved (subsumed by a recorded
    /// proof), open and baselined, or open. A lossy cast (TAU-N002) is
    /// never proved: only a lossless or checked conversion discharges it.
    Obligations {
        #[command(flatten)]
        target: Target,
        #[command(flatten)]
        select: Select,
        /// List every obligation, not only the counts.
        #[arg(long)]
        list: bool,
    },
    /// Regenerate every `[[workspace.metadata.tauten.generated]]` file and
    /// compare it byte for byte with the committed one: `ok`, `drift` or
    /// `failed` per entry (a missing output is never `ok`).
    Generated {
        /// Path to Cargo.toml (default: discover from the current directory).
        #[arg(long)]
        manifest_path: Option<PathBuf>,
        /// Only these entries (by name).
        #[arg(long, num_args = 1..)]
        only: Vec<String>,
    },
    /// The lock on the shape of persisted types (`tauten-persisted.lock`):
    /// status (exit 1 unless every declared shape is current), `--record`
    /// for new entries, `--accept` to record what happens to stored bytes
    /// when a shape changed.
    Persisted {
        /// Path to Cargo.toml (default: discover from the current directory).
        #[arg(long)]
        manifest_path: Option<PathBuf>,
        /// Lock the declared entries that are not locked yet; refused while
        /// a locked entry changed or disappeared.
        #[arg(long, conflicts_with = "accept")]
        record: bool,
        /// Record a disposition for this entry, which changed.
        #[arg(long, requires_all = ["disposition", "reason"])]
        accept: Option<String>,
        /// What happens to the stored bytes: identical, rewritten, migrated
        /// or retired.
        #[arg(long, value_parser = parse_disposition, requires = "accept")]
        disposition: Option<persisted_lock::Disposition>,
        /// Why; required.
        #[arg(long, requires = "accept")]
        reason: Option<String>,
        /// A pointer that supports the reason (repeatable).
        #[arg(long, requires = "accept")]
        evidence: Vec<String>,
    },
    /// Explain a rule, e.g. `cargo tauten explain TAU-P001`; without an ID, list all rules.
    Explain {
        /// Rule ID.
        id: Option<String>,
        /// Print the whole rule reference as Markdown (docs/RULES.md).
        #[arg(long, conflicts_with = "id")]
        markdown: bool,
    },
    /// Print the generated clippy flags and clippy.toml for a tier.
    Profile {
        /// Tier to print.
        #[arg(value_parser = parse_tier)]
        tier: Tier,
    },
}

/// A cadence level (D2).
#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
enum VerifyLevel {
    /// `cargo tauten check`.
    Fast,
    /// `check`, then the proof gate at ship level.
    Ship,
    /// `check`, then the whole proof gate.
    Full,
}

#[derive(Clone, Copy, ValueEnum)]
enum Format {
    Human,
    Json,
}

fn parse_disposition(text: &str) -> Result<persisted_lock::Disposition, String> {
    persisted_lock::Disposition::parse(text).ok_or_else(|| {
        format!("unknown disposition `{text}` (identical, rewritten, migrated, retired)")
    })
}

fn parse_tier(text: &str) -> Result<Tier, String> {
    Tier::parse(text).ok_or_else(|| format!("unknown tier `{text}` (kernel, core, edge)"))
}

fn main() -> ExitCode {
    if wrapper::active() {
        return wrapper::run().unwrap_or_else(|error| {
            eprintln!("cargo-tauten (wrapper): {error:#}");
            ExitCode::from(2)
        });
    }
    let Cargo::Tauten(cli) = Cargo::parse();
    match run(cli) {
        Ok(code) => code,
        Err(error) => {
            eprintln!("cargo-tauten: {error:#}");
            ExitCode::from(2)
        }
    }
}

/// `cargo tauten proofs <action>`.
#[derive(Debug, clap::Subcommand)]
enum ProofsAction {
    /// Print the recorded claims of one crate as the `claims.json` it ships
    /// next to its `Cargo.toml`, for projects that `inherit` them.
    Export {
        /// The crate whose claims to export.
        #[arg(long = "crate")]
        krate: String,
    },
    /// In a two-parent merge whose human-authored conflicts are resolved:
    /// check the resolved claims against both parents' records, regenerate
    /// the declared extraction, and write a pending (not proved) record.
    /// Never stages or commits; the merge commit's gate replaces the record.
    Reconcile {
        /// The `[[workspace.metadata.tauten.generated]]` entry to
        /// regenerate (default: the one producing proofs/Extracted).
        #[arg(long)]
        generated: Option<String>,
    },
    /// Translate the kernel crates (Charon, Aeneas) without building the
    /// proofs: the authoritative check that kernel code stays inside the
    /// translatable subset. Needs `[gate] extract` in proofs/claims.toml.
    Extract {
        /// Translate only this crate directory (one of `[gate] crates`).
        #[arg(long = "crate")]
        krate: Option<String>,
    },
    /// The developer loop: extract, drift check, build and audit, then only
    /// the mutants of the claims stating the given theorems (and any named
    /// mutants), in parallel. A partial run: its result is never recorded
    /// and is no substitute for `cargo tauten proofs`. Needs `[gate] try`.
    Try {
        /// Run the mutants of every claim that states one of these theorems
        /// (separated by spaces or commas).
        #[arg(long, num_args = 1.., value_delimiter = ',')]
        theorems: Vec<String>,
        /// Run these mutants (separated by spaces or commas). A name that no
        /// claim lists and no `[[mutant]]` declares is refused.
        #[arg(long, num_args = 1.., value_delimiter = ',')]
        mutants: Vec<String>,
    },
    /// Print a reviewable patch to proofs/claims.toml for new or changed
    /// functions, from the translation, a gate run up to the audit (no
    /// mutants; `[gate] try` with none selected) and the declared mutants.
    /// Writes nothing and grants no proof credit: apply the patch, commit,
    /// and run `cargo tauten proofs`. Exit 0 means the draft succeeded,
    /// never that a gate passed.
    Draft {
        /// Draft only this Cargo package (one of the packages of
        /// `[gate] crates`); default: all of them.
        #[arg(long = "crate")]
        krate: Option<String>,
        /// For custom gates: a JSON inventory (`version: 1`, `functions`,
        /// `theorems`, `mutants`) instead of the template's audit subjects
        /// and `[[mutant]]` sites. Every reference is checked.
        #[arg(long, value_name = "PATH")]
        inventory: Option<PathBuf>,
    },
}

fn run(cli: Cli) -> Result<ExitCode> {
    let profile = Profile::embedded().context("loading the embedded profile")?;
    match cli.command {
        Command::Tools(args) => tools::run(args),
        Command::Mutants(args) => mutants::run(&args),
        Command::Check {
            target,
            select,
            format,
            baseline,
            no_baseline,
            warnings,
            extract,
        } => check(
            &profile,
            &target,
            &select,
            CheckFlags {
                json: matches!(format, Format::Json),
                baseline,
                no_baseline,
                warnings,
                extract,
            },
        ),
        Command::Ship { target, live } => verify(&profile, &target, VerifyLevel::Ship, live),
        Command::Verify {
            target,
            level,
            live,
        } => verify(&profile, &target, level, live),
        Command::Baseline {
            target,
            select,
            output,
            allow_increase,
        } => {
            let collected = collect(&profile, &target, &select)?;
            // Owed sites are errors only because the proof record is stale;
            // recording them would create slots that go stale (TAU-R001) at
            // the next recording run.
            let owed = collected
                .diags
                .iter()
                .filter(|d| d.owed_to.is_some())
                .count();
            if owed > 0 {
                let why = collected.stale.as_ref().map_or_else(
                    || "proofs/claims.json is stale".to_owned(),
                    |d| d.message.clone(),
                );
                bail!(
                    "TAU-R003: {owed} finding(s) are owed to a stale proof record and are not recorded in the baseline: {why}; run `cargo tauten proofs` on a clean commit, commit proofs/claims.json, then run `cargo tauten baseline` again"
                );
            }
            let path = output.unwrap_or_else(|| collected.root.join(baseline_file::DEFAULT_NAME));
            let found = Baseline::from_findings(&collected.diags);
            let previous = if path.is_file() {
                Some(baseline_file::read(&path)?)
            } else {
                None
            };
            // A run that visited only some crates (`--package`) or ran only
            // some rules (`--structure-only`) rewrites, and compares, only
            // the entries it judged; every other entry stays as it is.
            let names = collected.selection.as_ref().map(|s| s.names.as_slice());
            let scope = Scope::of(names, target.structure_only);
            let (next, old) = match &previous {
                Some(old) if scope.is_partial() => (
                    old.replacing(|k| scope.judges(k), found),
                    Some(old.restricted(|k| scope.judges(k))),
                ),
                old => (found, old.clone()),
            };
            let new = if scope.is_partial() {
                next.restricted(|k| scope.judges(k))
            } else {
                next.clone()
            };
            if let Some(old) = old.filter(|_| !allow_increase) {
                let increases = old.increases(&new);
                if !increases.is_empty() {
                    for entry in &increases {
                        eprintln!(
                            "  {} in {}: {}",
                            entry.key.id,
                            entry.key.file.as_deref().unwrap_or(&entry.key.krate),
                            entry.key.message
                        );
                    }
                    bail!(
                        "{} baseline entr(ies) would grow; fix the new findings, or pass --allow-increase",
                        increases.len()
                    );
                }
            }
            baseline_file::write(&path, &next)?;
            println!(
                "tauten: baseline {} accepts {} finding(s)",
                path.display(),
                next.total()
            );
            Ok(ExitCode::SUCCESS)
        }
        Command::Init {
            manifest_path,
            write,
            proofs: Some(krate),
            refresh_profile: _,
        } => {
            let ws = workspace::load(manifest_path.as_deref(), &[])?;
            init::proofs(&ws, &krate, write)?;
            Ok(ExitCode::SUCCESS)
        }
        Command::Init {
            manifest_path,
            write,
            proofs: None,
            refresh_profile,
        } => {
            let ws = workspace::load(manifest_path.as_deref(), &[])?;
            if refresh_profile {
                init::refresh_profile(&ws)?;
                return Ok(ExitCode::SUCCESS);
            }
            init::run(&ws, write)?;
            Ok(ExitCode::SUCCESS)
        }
        Command::New { path, tauten_path } => {
            scaffold::run(&path, tauten_path.as_deref())?;
            Ok(ExitCode::SUCCESS)
        }
        Command::Proofs {
            manifest_path,
            no_write,
            live,
            level,
            plan,
            check_record,
            require_level,
            action,
        } => {
            let ws = workspace::load(manifest_path.as_deref(), &[])?;
            if check_record {
                anyhow::ensure!(
                    action.is_none(),
                    "--check-record is `cargo tauten proofs --check-record`"
                );
                return proofs::check_record(&ws, require_level);
            }
            if plan {
                anyhow::ensure!(
                    action.is_none() && level == proofs::Level::Ship,
                    "--plan is `cargo tauten proofs --level ship --plan`"
                );
                return proofs::plan(&ws);
            }
            match action {
                Some(ProofsAction::Extract { krate }) => proofs::extract(&ws, krate.as_deref()),
                Some(ProofsAction::Export { krate }) => proofs::export(&ws, &krate),
                Some(ProofsAction::Reconcile { generated }) => {
                    proofs::reconcile(&ws, generated.as_deref())
                }
                Some(ProofsAction::Try { theorems, mutants }) => {
                    proofs::try_run(&ws, &theorems, &mutants)
                }
                Some(ProofsAction::Draft { krate, inventory }) => {
                    draft::run(&ws, krate.as_deref(), inventory.as_deref())
                }
                None => proofs::run(&ws, !no_write, live, level),
            }
        }
        Command::Obligations {
            target,
            select,
            list,
        } => {
            let collected = collect(&profile, &target, &select)?;
            let accepted = collected.selection.as_ref().map(|s| s.names.as_slice());
            obligations::run(&profile, &collected.root, collected.diags, list, accepted)
        }
        Command::Generated {
            manifest_path,
            only,
        } => {
            let ws = workspace::load(manifest_path.as_deref(), &[])?;
            generated::run(ws.root(), &only)
        }
        Command::Persisted {
            manifest_path,
            record,
            accept,
            disposition,
            reason,
            evidence,
        } => {
            let ws = workspace::load(manifest_path.as_deref(), &[])?;
            let action = match (accept, disposition, reason) {
                (Some(name), Some(disposition), Some(reason)) => persisted::Action::Accept {
                    name,
                    disposition,
                    reason,
                    evidence,
                },
                (_, _, _) if record => persisted::Action::Record,
                (_, _, _) => persisted::Action::Status,
            };
            persisted::run(ws.root(), action)
        }
        Command::Explain { id, markdown } => {
            if markdown {
                print!("{}", output::rules_markdown(&profile));
                return Ok(ExitCode::SUCCESS);
            }
            // Inside a workspace, its own bans are listed after the
            // profile's; `--markdown` (docs/RULES.md) never includes them.
            let declared = id.as_ref().and_then(|_| {
                let meta = cargo_metadata::MetadataCommand::new()
                    .no_deps()
                    .exec()
                    .ok()?;
                let mut with = profile.clone();
                with.declare(workspace::bans(&meta.workspace_metadata).ok()?)
                    .ok()?;
                Some(with)
            });
            output::explain(declared.as_ref().unwrap_or(&profile), id.as_deref())?;
            Ok(ExitCode::SUCCESS)
        }
        Command::Profile { tier } => {
            output::profile(&profile, tier)?;
            Ok(ExitCode::SUCCESS)
        }
    }
}

/// What `--package` left out of a run.
struct Selection {
    /// The crates that were checked.
    names: Vec<String>,
    /// The rules that did not run (workspace scope), by id.
    not_run: Vec<String>,
    /// Workspace crates that were not visited.
    crates_not_run: usize,
}

/// Which baseline entries a run judges: those of the crates it visited
/// (all, or the `--package` selection) and of the checks it ran (all, or
/// under `--structure-only` only tauten's structural pass: a rule such as
/// TAU-X001 has findings from both, told apart by their `source`).
struct Scope<'a> {
    crates: Option<&'a [String]>,
    structure_only: bool,
}

impl<'a> Scope<'a> {
    const fn of(crates: Option<&'a [String]>, structure_only: bool) -> Self {
        Self {
            crates,
            structure_only,
        }
    }

    /// Whether some entry may be out of this run's sight.
    const fn is_partial(&self) -> bool {
        self.crates.is_some() || self.structure_only
    }

    fn judges(&self, key: &baseline::Key) -> bool {
        let visited = self.crates.is_none_or(|names| names.contains(&key.krate));
        let ran = !self.structure_only || key.source == STRUCTURAL_SOURCE;
        visited && ran
    }
}

/// The findings of a run, with what it needs afterwards: the workspace root,
/// the sorted, de-duplicated findings, each member's declared tier (so
/// diagnostics created after the scan, like the ratchet's TAU-R001, can name
/// the crate's tier) and, under `--package`, what was not run.
struct Collected {
    root: PathBuf,
    diags: Vec<Diagnostic>,
    tiers: BTreeMap<String, Tier>,
    selection: Option<Selection>,
    /// The TAU-R003 finding when the proof record is stale for some claim.
    stale: Option<Diagnostic>,
}

/// The `--package` names, checked against the workspace: each must be a
/// member with a tier (a manifest declaration or `--assume-tier`).
fn selected(ws: &workspace::Loaded, select: &Select) -> Result<Option<Vec<String>>> {
    if select.package.is_empty() {
        return Ok(None);
    }
    let mut names = Vec::new();
    for name in &select.package {
        let Some(member) = ws.model.members.iter().find(|m| &m.name == name) else {
            let known: Vec<&str> = ws.model.members.iter().map(|m| m.name.as_str()).collect();
            bail!(
                "`--package {name}` is not a workspace member (members: {})",
                known.join(", ")
            );
        };
        if member.tier().is_none() {
            bail!(
                "crate `{name}` declares no tier: add `[package.metadata.tauten] tier = \"kernel\"` (or core, edge) to its Cargo.toml, or pass `--assume-tier {name}=<tier>`"
            );
        }
        if !names.contains(name) {
            names.push(name.clone());
        }
    }
    Ok(Some(names))
}

fn collect(profile: &Profile, target: &Target, select: &Select) -> Result<Collected> {
    let ws = workspace::load(target.manifest_path.as_deref(), &target.assume_tier)?;
    // The workspace's own bans (TAU-A000): a declaration tauten cannot use
    // stops the run (exit 2) rather than looking declared.
    let mut declared = profile.clone();
    declared
        .declare(workspace::bans(&ws.metadata.workspace_metadata)?)
        .map_err(|why| anyhow::anyhow!("[[workspace.metadata.tauten.ban]]: {why}"))?;
    let profile = &declared;
    let names = selected(&ws, select)?;
    let tiers = ws
        .model
        .members
        .iter()
        .filter_map(|m| m.tier().map(|t| (m.name.clone(), t)))
        .collect();
    let mut diags = tauten_check::structure::check_selected(profile, &ws.model, names.as_deref());
    if !target.structure_only {
        diags.extend(clippy::run(profile, &ws, names.as_deref())?);
    }
    // A finding inside a function whose proof is recorded for the current
    // source (proofs/claims.json) is marked as subsumed by that proof.
    let recorded = proofs::load(&ws)?;
    let mut diags = proofs::subsume(diags, recorded.as_ref());
    // A record that is stale for some claim says so once (TAU-R003); a
    // baseline never absorbs it (it is added after `collect`'s callers
    // apply theirs, and `baseline` refuses owed sites).
    let stale = recorded.as_ref().and_then(|r| r.stale(profile));
    diags.sort_by(|a, b| {
        (&a.file, a.line, a.column, &a.id, &a.message)
            .cmp(&(&b.file, b.line, b.column, &b.id, &b.message))
    });
    diags.dedup();
    let selection = names.map(|names| Selection {
        not_run: tauten_check::structure::coverage(profile).not_run,
        crates_not_run: ws.model.members.len().saturating_sub(names.len()),
        names,
    });
    Ok(Collected {
        root: ws.root().to_path_buf(),
        diags,
        tiers,
        selection,
        stale,
    })
}

/// The flags of `cargo tauten check` that shape its output.
struct CheckFlags {
    json: bool,
    baseline: Option<PathBuf>,
    no_baseline: bool,
    warnings: bool,
    extract: bool,
}

fn check(
    profile: &Profile,
    target: &Target,
    select: &Select,
    flags: CheckFlags,
) -> Result<ExitCode> {
    let CheckFlags {
        json,
        baseline,
        no_baseline,
        warnings,
        extract,
    } = flags;
    let Collected {
        root,
        diags,
        tiers,
        selection,
        stale,
    } = collect(profile, target, select)?;
    let baseline_path = baseline.unwrap_or_else(|| root.join(baseline_file::DEFAULT_NAME));
    let (diags, baselined) = if no_baseline || !baseline_path.is_file() {
        (diags, 0)
    } else {
        let accepted = baseline_file::read(&baseline_path)?;
        // Only the entries of the crates visited and the rules run are
        // matched; the others are neither used nor reported stale.
        let names = selection.as_ref().map(|s| s.names.as_slice());
        let scope = Scope::of(names, target.structure_only);
        let accepted = accepted.restricted(|k| scope.judges(k));
        let mut applied = baseline::apply(profile, &accepted, diags);
        for d in applied.diagnostics.iter_mut().filter(|d| d.tier.is_none()) {
            d.tier = tiers.get(&d.krate).copied();
        }
        (applied.diagnostics, applied.baselined)
    };
    let mut diags = diags;
    diags.extend(proofs::conservation(&root, profile)?);
    diags.extend(init::stale_profile_at(&root, profile)?);
    // The persisted-shape lock is a workspace-scope rule: a `--package` run
    // does not run it (it is listed as not run).
    if selection.is_none() {
        diags.extend(persisted::check(&root, profile)?);
    }
    // After the baseline, so it can never absorb it.
    diags.extend(stale);
    if extract {
        diags.extend(proofs::extract_diagnostics(&root, profile)?);
    }
    let options = output::Options {
        json,
        all_warnings: warnings,
        baselined,
        not_run: selection.as_ref().map(|s| output::NotRun {
            rules: &s.not_run,
            crates: s.crates_not_run,
        }),
    };
    output::print(&diags, &options)?;
    Ok(exit_code(&diags))
}

/// `verify --level` and `ship`: `check`, then the proof gate at the level.
fn verify(profile: &Profile, target: &Target, level: VerifyLevel, live: bool) -> Result<ExitCode> {
    let checked = check(
        profile,
        target,
        &Select::default(),
        CheckFlags {
            json: false,
            baseline: None,
            no_baseline: false,
            warnings: false,
            extract: false,
        },
    )?;
    let gate = match level {
        VerifyLevel::Fast => return Ok(checked),
        VerifyLevel::Ship => proofs::Level::Ship,
        VerifyLevel::Full => proofs::Level::Full,
    };
    let ws = workspace::load(target.manifest_path.as_deref(), &target.assume_tier)?;
    if !ws.root().join(proofs::CLAIMS_TOML).is_file() {
        eprintln!("tauten: no {}; nothing to prove", proofs::CLAIMS_TOML);
        return Ok(checked);
    }
    let proved = proofs::run(&ws, true, live, gate)?;
    Ok(
        if checked == ExitCode::SUCCESS && proved == ExitCode::SUCCESS {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        },
    )
}

fn exit_code(diags: &[Diagnostic]) -> ExitCode {
    if tauten_check::diag::passes(diags) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
