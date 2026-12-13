//! `cargo tauten mutants`: Cargo package tests, not proof-source mutants.
mod tool;
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::{
    collections::BTreeSet,
    fs, io,
    num::{NonZeroU64, NonZeroUsize},
    path::{Path, PathBuf},
    process::ExitCode,
};
use tauten_check::mutants::{Entry, Policy, admitted, judge};

#[derive(clap::Args)]
pub struct Args {
    /// Select whole packages (repeatable).
    #[arg(short = 'p', long)]
    package: Vec<String>,
    /// Path to workspace or package manifest.
    #[arg(long)]
    manifest_path: Option<PathBuf>,
    /// Worker limit, clamped to available CPUs.
    #[arg(long, default_value = "4")]
    jobs: NonZeroUsize,
    /// Explicit test timeout in seconds (default: cargo-mutants' baseline-derived deadline).
    #[arg(long)]
    timeout: Option<NonZeroU64>,
    /// Print survivor entries as JSON Lines on stdout; summaries go to stderr.
    #[arg(long)]
    print_entries: bool,
}
#[derive(Deserialize, Default)]
#[serde(default, rename_all = "kebab-case")]
struct Config {
    tier: Option<String>,
    mutants: Option<Policy>,
    mutant_paths: Vec<String>,
    mutant_test_args: Vec<String>,
    mutant_timeout: Option<NonZeroU64>,
    mutant_test_gib: u64,
}
impl Config {
    fn policy(&self) -> Result<Option<Policy>> {
        let default = match self.tier.as_deref() {
            Some("kernel") => Some(Policy::Strict),
            Some("core") => Some(Policy::Ratchet),
            Some("edge") if !self.mutant_paths.is_empty() => Some(Policy::Ratchet),
            Some("edge") | None => None,
            Some(t) => bail!("unknown tier {t}"),
        };
        Ok(self.mutants.or(default))
    }
}
#[derive(Deserialize, Serialize)]
struct List {
    version: u32,
    entries: Vec<Entry>,
}
fn json<T: DeserializeOwned>(path: &Path) -> Result<T> {
    serde_json::from_reader(io::BufReader::new(
        fs::File::open(path).with_context(|| format!("opening {}", path.display()))?,
    ))
    .with_context(|| format!("reading {}", path.display()))
}
fn list(path: &Path) -> Result<Vec<Entry>> {
    if !path.try_exists()? {
        return Ok(Vec::new());
    }
    let data: List = json(path)?;
    ensure!(
        data.version == 1,
        "unsupported list version {}",
        data.version
    );
    let mut seen = BTreeSet::new();
    for e in &data.entries {
        ensure!(seen.insert(&e.key), "duplicate survivor entry: {:?}", e.key);
    }
    Ok(data.entries)
}

pub fn run(args: &Args) -> Result<ExitCode> {
    let mut cmd = cargo_metadata::MetadataCommand::new();
    if let Some(p) = &args.manifest_path {
        cmd.manifest_path(p);
    }
    let meta = cmd
        .no_deps()
        .other_options(vec!["--locked".into()])
        .exec()?;
    let root = meta.workspace_root.as_std_path();
    let mut packages = meta.workspace_packages();
    packages.sort_by_key(|p| &p.name);
    for n in &args.package {
        ensure!(
            packages.iter().any(|p| p.name.as_str() == n),
            "unknown workspace package {n}"
        );
    }
    let listed = list(&root.join("tauten-mutants.json"))?;
    let base = meta.target_directory.join("tauten-mutants");
    fs::create_dir_all(&base)?;
    let out = base.join(format!(
        "{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos()
    ));
    fs::create_dir(&out)?;
    let mut code = 0;
    let mut ran = false;
    for pkg in packages {
        let name = pkg.name.as_str();
        let config = pkg
            .metadata
            .get("tauten")
            .cloned()
            .map(serde_json::from_value::<Config>)
            .transpose()
            .with_context(|| format!("{name}: invalid tauten metadata"))?
            .unwrap_or_default();
        let policy = config.policy()?;
        if !args.package.is_empty() && !args.package.iter().any(|n| n == name) || policy.is_none() {
            eprintln!("{name}: not run (off or not selected)");
            if policy.is_none() && args.package.iter().any(|n| n == name) {
                code = 2;
            }
            continue;
        }
        let policy = policy.context("missing policy")?;
        let mine: Vec<_> = listed
            .iter()
            .filter(|e| e.key.package == name)
            .cloned()
            .collect();
        match tool::execute(root, name, &config, args, out.join(name).as_std_path()) {
            Ok(sites) if sites.is_empty() => {
                eprintln!("{name}: not run (selected 0)");
                code = 2;
            }
            Err(e) => {
                eprintln!("{name}: could not run: {e:#}");
                code = 2;
            }
            Ok(sites) => {
                ran = true;
                let report = judge(policy, &mine, &sites, true);
                let pass = admitted(&[report.problems.is_empty()]);
                let status = if pass { "ok" } else { "FAIL" };
                eprintln!(
                    "{name}: {status} ({policy:?}, tested) selected {}, caught {}, missed {}, timeout {}, unviable {}, accepted {}",
                    sites.len(),
                    report.caught,
                    report.missed,
                    report.timeout,
                    report.unviable,
                    report.accepted
                );
                for p in &report.problems {
                    eprintln!("  {p}");
                }
                if args.print_entries {
                    for e in report.entries.values() {
                        println!("{}", serde_json::to_string(e)?);
                    }
                }
                if !pass {
                    code = code.max(1);
                }
            }
        }
    }
    if !ran {
        code = 2;
    }
    if code == 0 {
        fs::remove_dir_all(out)?;
    } else {
        eprintln!("mutation artifacts: {out}");
    }
    Ok(ExitCode::from(code))
}
