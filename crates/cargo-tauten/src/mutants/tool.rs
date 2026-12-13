//! Read only artifacts of this invocation. A tool exit of 2 or 3 says
//! something survived; neither is the policy verdict.
use super::{Args, Config, json};
use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};
use tauten_check::mutants::{Key, Outcome, admitted};

#[derive(Deserialize)]
struct Function {
    function_name: String,
}
#[derive(Deserialize)]
struct Mutant {
    package: String,
    file: String,
    function: Option<Function>,
    name: String,
}

impl Mutant {
    fn key(&self, package: &str) -> Result<Key> {
        ensure!(
            self.package == package,
            "unexpected mutant from {} in {package}",
            self.package
        );
        let (span, mutation) = self
            .name
            .strip_prefix(&self.file)
            .and_then(|s| s.strip_prefix(':'))
            .and_then(|s| s.split_once(": "))
            .context("missing location in mutant name")?;
        let (line, col) = span.split_once(':').context("invalid mutant span")?;
        ensure!(
            line.parse::<u32>().is_ok() && col.parse::<u32>().is_ok(),
            "invalid mutant location in {}",
            self.name
        );
        Ok(Key {
            package: self.package.clone(),
            file: self.file.clone(),
            function: self
                .function
                .as_ref()
                .map(|f| f.function_name.clone())
                .unwrap_or_default(),
            mutation: mutation.into(),
        })
    }
}

#[derive(Deserialize)]
enum Scenario {
    Baseline,
    Mutant(Mutant),
}
#[derive(Deserialize)]
struct Row {
    scenario: Scenario,
    summary: String,
    phase_results: Vec<Phase>,
}
#[derive(Deserialize)]
struct Phase {
    phase: String,
    process_status: serde_json::Value,
}
#[derive(Deserialize)]
struct Results {
    end_time: String,
    outcomes: Vec<Row>,
}

pub(super) type Site = (Key, String, Outcome);
fn results(out: &Path, package: &str) -> Result<Vec<Site>> {
    let inventory: Vec<Mutant> = json(&out.join("mutants.json"))?;
    if inventory.is_empty() {
        return Ok(Vec::new());
    }
    let results: Results = json(&out.join("outcomes.json"))?;
    let mut expected: Vec<_> = inventory
        .iter()
        .map(|m| Ok((m.key(package)?, m.name.clone())))
        .collect::<Result<_>>()?;
    let mut observed = Vec::new();
    let mut sites = Vec::new();
    let mut baselines = Vec::new();
    for row in results.outcomes {
        match row.scenario {
            Scenario::Baseline => baselines.push(
                row.summary == "Success"
                    && row
                        .phase_results
                        .iter()
                        .any(|p| p.phase == "Test" && p.process_status == "Success"),
            ),
            Scenario::Mutant(m) => {
                let key = m.key(package)?;
                observed.push((key.clone(), m.name.clone()));
                sites.push((
                    key,
                    m.name,
                    Outcome::deserialize(serde_json::Value::String(row.summary))?,
                ));
            }
        }
    }
    expected.sort_unstable();
    observed.sort_unstable();
    ensure!(
        admitted(&[
            baselines == [true],
            !results.end_time.is_empty(),
            expected == observed
        ]),
        "{package}: incomplete inventory or unmutated tests did not pass"
    );
    Ok(sites)
}

fn cap(cmd: &mut Command, config: &Config, root: &Path) -> Result<()> {
    let gib = match std::env::var("TAUTEN_MUTANTS_TEST_GIB") {
        Ok(value) => value
            .parse()
            .context("TAUTEN_MUTANTS_TEST_GIB must be a nonnegative GiB count")?,
        Err(std::env::VarError::NotPresent) => config.mutant_test_gib,
        Err(e) => return Err(e.into()),
    };
    if gib == 0 {
        return Ok(());
    }
    let bytes = gib
        .checked_mul(1 << 30)
        .context("address-space cap too large")?;
    // A requested but unavailable cap is not optional. Also pin the target
    // to the triple whose runner we set, even if Cargo has a default target.
    let host = Command::new("rustc")
        .arg("-vV")
        .current_dir(root)
        .output()?;
    ensure!(host.status.success(), "rustc -vV failed");
    let text = std::str::from_utf8(&host.stdout)?;
    let host = text
        .lines()
        .find_map(|s| s.strip_prefix("host: "))
        .context("rustc host triple")?;
    cmd.env(
        format!(
            "CARGO_TARGET_{}_RUNNER",
            host.to_uppercase().replace('-', "_")
        ),
        format!("prlimit --as={bytes} --"),
    );
    cmd.arg(format!("--cargo-arg=--target={host}"));
    Ok(())
}

pub(super) fn execute(
    root: &Path,
    name: &str,
    config: &Config,
    args: &Args,
    out: &Path,
) -> Result<Vec<Site>> {
    fs::create_dir(out)?;
    let cpus = std::thread::available_parallelism()?.get();
    let jobs = cpus.min(args.jobs.get());
    let mut cmd = Command::new("cargo");
    cmd.current_dir(root)
        .args([
            "mutants",
            "--package",
            name,
            "--test-package",
            name,
            "--baseline",
            "run",
            "--no-shuffle",
            "--cargo-arg=--locked",
            "--cargo-arg=--target-dir=target",
            "--output",
        ])
        .arg(out)
        .args([
            "--jobs",
            &jobs.to_string(),
            "--jobserver-tasks",
            &cpus.to_string(),
        ])
        .env_remove("CARGO_TARGET_DIR");
    let Some(paths) = super::select::restrict(root, name, &config.mutant_paths, &args.file)? else {
        return Ok(Vec::new());
    };
    if let Some(ref patch) = args.in_diff {
        cmd.arg("--in-diff").arg(patch.canonicalize()?);
    }
    if let Some(ref re) = args.re {
        cmd.args(["--re", re]);
    }
    for p in &paths {
        cmd.args(["--file", p]);
    }
    for arg in &config.mutant_test_args {
        cmd.arg(format!("--cargo-arg={arg}"));
    }
    if let Some(t) = args.timeout.or(config.mutant_timeout) {
        cmd.args(["--timeout", &t.to_string()]);
    }
    cap(&mut cmd, config, root)?;
    // Keep stdout usable as JSON Lines in --print-entries mode.
    cmd.stdout(Stdio::from(std::io::stderr()));
    let status = cmd.status().context("starting cargo-mutants")?;
    if !matches!(status.code(), Some(0 | 2 | 3)) {
        bail!("cargo-mutants exited {status} (logs: {})", out.display());
    }
    let artifacts = out.join("mutants.out");
    // 27.1.0 exits before opening OutputDir for an empty diff selection.
    // This is advisory non-evidence, never a passing whole-crate result.
    if args.in_diff.is_some() && status.success() && !artifacts.try_exists()? {
        return Ok(Vec::new());
    }
    results(&artifacts, name)
}
