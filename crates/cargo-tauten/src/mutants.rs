//! `cargo tauten mutants`: Cargo package tests, not proof-source mutants.
mod select;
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
    /// Block on the whole configured scope of crates changed since BASE's merge base.
    #[arg(long, conflicts_with = "in_diff")]
    changed: Option<String>,
    /// Advisory only: mutants touching changed lines in this unified diff.
    #[arg(long)]
    in_diff: Option<PathBuf>,
    /// Zero-based k/n. Partition whole selected crates so counts never straddle shards.
    #[arg(long)]
    shard: Option<select::Shard>,
    /// Restrict to files matching these cargo-mutants globs (repeatable).
    #[arg(long)]
    file: Vec<String>,
    /// Restrict by cargo-mutants name regex (e.g. for scanner qualification).
    #[arg(long)]
    re: Option<String>,
    /// Replace allowances in fully judged packages, by default only shrinking them.
    #[arg(long, conflicts_with_all=["file","re","shard","in_diff"])]
    record: bool,
    /// With --record, allow growth for local review. Cannot record invalid strict entries.
    #[arg(long, requires = "record")]
    allow_increase: bool,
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

fn write_list(path: &Path, mut entries: Vec<Entry>) -> Result<()> {
    use std::io::Write;
    entries.sort_by(|a, b| a.key.cmp(&b.key));
    let mut text = String::from("{\"version\": 1, \"entries\": [\n");
    for (i, e) in entries.iter().enumerate() {
        if i != 0 {
            text.push_str(",\n");
        }
        text.push(' ');
        text.push_str(&serde_json::to_string(e)?);
    }
    text.push_str("\n]}\n");
    let tmp = path.with_extension(format!("json.tmp-{}", std::process::id()));
    let mut f = fs::File::create_new(&tmp)?;
    let result = f.write_all(text.as_bytes()).and_then(|()| {
        drop(f);
        fs::rename(&tmp, path)
    });
    if result.is_err() {
        fs::remove_file(tmp)?;
    }
    result.context("publishing survivor list")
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
    let list_path = root.join("tauten-mutants.json");
    let listed = list(&list_path)?;
    let mut next = listed.clone();
    let changed = args
        .changed
        .as_deref()
        .map(|base| select::changed(root, &packages, base))
        .transpose()?;
    let mut ordinal = 0usize;
    let full = args.in_diff.is_none() && args.file.is_empty() && args.re.is_none();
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
        // Assign first, then narrow. Bisecting a shard with -p must not
        // silently move the requested package to a different shard.
        let belongs = args.shard.is_none_or(|s| s.contains(ordinal));
        if policy.is_some() {
            ordinal = ordinal.saturating_add(1);
        }
        if !args.package.is_empty() && !args.package.iter().any(|n| n == name) || policy.is_none() {
            eprintln!("{name}: not run (off or not selected)");
            if policy.is_none() && args.package.iter().any(|n| n == name) {
                code = 2;
            }
            continue;
        }
        if changed.as_ref().is_some_and(|set| !set.contains(name)) {
            eprintln!("{name}: not run (unchanged)");
            continue;
        }
        if !belongs {
            eprintln!("{name}: not run (other shard)");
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
                if args.in_diff.is_none() {
                    code = 2;
                }
            }
            Err(e) => {
                eprintln!("{name}: could not run: {e:#}");
                code = 2;
            }
            Ok(sites) => {
                ran = true;
                let report = judge(policy, &mine, &sites, full);
                let pass = admitted(&[report.problems.is_empty()]);
                let status = match (pass, args.in_diff.is_some()) {
                    (true, false) => "ok",
                    (false, false) => "FAIL",
                    (true, true) => "advisory ok",
                    (false, true) => "advisory findings",
                };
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
                if args.record {
                    let updated: Vec<_> = report.entries.into_values().collect();
                    let fits = judge(policy, &mine, &sites, false).problems.is_empty();
                    if (fits || args.allow_increase)
                        && judge(policy, &updated, &sites, true).problems.is_empty()
                    {
                        next.retain(|e| e.key.package != name);
                        next.extend(updated);
                    } else {
                        eprintln!("{name}: record refused (growth or invalid allowance)");
                        code = code.max(1);
                    }
                } else if !pass && args.in_diff.is_none() {
                    code = code.max(1);
                }
            }
        }
    }
    if !ran && args.in_diff.is_none() && args.shard.is_none() && args.changed.is_none() {
        code = 2;
    }
    if args.record && code == 0 && ran {
        write_list(&list_path, next)?;
    }
    if code == 0 {
        fs::remove_dir_all(out)?;
    } else {
        eprintln!("mutation artifacts: {out}");
    }
    Ok(ExitCode::from(code))
}
