//! Inventory is a tested comparison of tool reports, not proof evidence.
use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, ExitCode};

use anyhow::{Result, bail};
use clap::{Subcommand, ValueEnum};
use serde::Deserialize;

use crate::{Format, TOOLS_LOCK};

#[derive(clap::Args)]
#[command(args_conflicts_with_subcommands = true)]
pub struct Args {
    #[arg(long, value_enum, default_value_t = Format::Human)]
    format: Format,
    /// Only inspect tools used by this lane.
    #[arg(long, value_enum)]
    require: Option<Lane>,
    #[command(subcommand)]
    action: Option<Action>,
}

#[derive(Clone, Copy, ValueEnum, PartialEq)]
enum Lane {
    Proofs,
    Bounded,
    Mutants,
}

#[derive(Subcommand)]
enum Action {
    /// Run one command as the checkout owner, with a read-only checkout.
    Run(Run),
}

#[derive(clap::Args)]
struct Run {
    /// Use the variant without the proof toolchain.
    #[arg(long)]
    lite: bool,
    /// Lower the quarter-host ceiling (default: TAUTEN_CPUS or the ceiling).
    #[arg(long)]
    cpus: Option<std::num::NonZeroUsize>,
    /// Docker memory limit, with swap disabled.
    #[arg(long, default_value = "8g")]
    memory: String,
    /// Never pull; disable networking in the container.
    #[arg(long)]
    offline: bool,
    /// Fail instead of waiting for the lock or the load to drop.
    #[arg(long)]
    no_wait: bool,
    #[arg(last = true, required = true, num_args = 1..)]
    command: Vec<OsString>,
}

pub fn run(args: Args) -> Result<ExitCode> {
    match args.action {
        Some(Action::Run(run)) => launch(run),
        None => inventory(args.require, args.format),
    }
}

#[derive(Deserialize)]
struct Lock {
    tool: Vec<Pin>,
}

#[derive(Deserialize)]
struct Pin {
    name: String,
    version: String,
    sha256: String,
    cbmc: Option<String>,
    kissat: Option<String>,
}

fn output(cmd: &mut Command) -> Option<String> {
    let result = cmd
        .env("LC_ALL", "C")
        .env("RUSTUP_AUTO_INSTALL", "0")
        .output()
        .ok()?;
    if !result.status.success() {
        return None;
    }
    let bytes = if result.stdout.is_empty() {
        result.stderr
    } else {
        result.stdout
    };
    let text = String::from_utf8_lossy(&bytes).trim().to_owned();
    (!text.is_empty()).then_some(text)
}

fn probe(name: &str, args: &[&str]) -> Option<String> {
    output(Command::new(name).args(args))
}

fn selected(name: &str, lane: Option<Lane>) -> bool {
    match name {
        // A builder for the legacy dev target, not installed in either tag.
        "rust-image" => false,
        "ubuntu" | "cargo-deny" => lane.is_none(),
        "rust" | "rustup" => true,
        "cargo-mutants" => lane.is_none_or(|l| l == Lane::Mutants),
        "java" | "tlc" | "kani" | "kani-nightly" | "kani-verifier" => {
            lane.is_none_or(|l| l == Lane::Bounded)
        }
        _ => lane.is_none_or(|l| l == Lane::Proofs),
    }
}

fn installed(pin: &Pin, kani: &std::path::Path) -> Option<String> {
    match pin.name.as_str() {
        "ubuntu" => {
            let os = fs::read_to_string("/etc/os-release").ok()?;
            if !os.lines().any(|s| s == "ID=ubuntu") {
                return None;
            }
            os.lines()
                .find_map(|s| s.strip_prefix("VERSION_ID="))
                .map(|s| s.trim_matches('"').to_owned())
        }
        "proofs-toolchain" => env::var("TAUTEN_PROOFS_TOOLCHAIN_ID").ok(),
        "charon-nightly" => probe("charon", &["toolchain-version"]),
        "charon" => probe("charon", &["version"]),
        "aeneas" => probe("aeneas", &["-version"]),
        "mathlib" => probe(
            "git",
            &[
                "-c",
                "safe.directory=/work/proofs/.lake/packages/mathlib",
                "-C",
                "/work/proofs/.lake/packages/mathlib",
                "rev-parse",
                "HEAD",
            ],
        ),
        "rust" => probe("rustc", &["--version"]),
        "cargo-deny" => probe("cargo", &["deny", "--version"]),
        "cargo-mutants" => probe("cargo", &["mutants", "--version"]),
        "kani" => probe("cargo", &["kani", "--version"]),
        "kani-verifier" => probe("kani", &["--version"]),
        "kani-nightly" => fs::read_to_string(kani.join("rust-toolchain-version"))
            .ok()
            .map(|s| {
                s.trim()
                    .trim_end_matches("-x86_64-unknown-linux-gnu")
                    .to_owned()
            }),
        "java" => probe("java", &["-version"]),
        "tlc" => {
            let jar =
                env::var_os("TLA2TOOLS_JAR").unwrap_or_else(|| "/opt/tla/tla2tools.jar".into());
            let report = output(Command::new("sha256sum").arg("--").arg(jar))?;
            let hash = report.split_whitespace().next()?;
            Some(if hash == pin.sha256 {
                pin.version.clone()
            } else {
                format!("sha256:{hash}")
            })
        }
        name => probe(name, &["--version"]),
    }
}

fn row(format: Format, tool: &str, pinned: &str, report: Option<String>) -> &'static str {
    let found = report.as_deref().map(|text| {
        if text
            .split(|c: char| c.is_whitespace() || "()\"[],".contains(c))
            .any(|s| s == pinned || s.strip_suffix("-LTS") == Some(pinned))
        {
            pinned
        } else {
            text.lines().next().unwrap_or_default()
        }
    });
    let status = match found {
        None => "missing",
        Some(v) if v == pinned => "ok",
        Some(_) => "differs",
    };
    match format {
        Format::Json => println!(
            "{}",
            serde_json::json!({"tool":tool,"pinned":pinned,"found":found,"status":status})
        ),
        Format::Human => println!(
            "{tool:<18} {status:<8} pinned {pinned}; found {}",
            found.unwrap_or("-")
        ),
    }
    status
}

fn inventory(lane: Option<Lane>, format: Format) -> Result<ExitCode> {
    let lock: Lock = toml::from_str(TOOLS_LOCK)?;
    let home = env::var_os("KANI_HOME").map_or_else(|| PathBuf::from("/opt/kani"), PathBuf::from);
    let Some(kani) = lock.tool.iter().find(|p| p.name == "kani") else {
        bail!("missing Kani pin")
    };
    let dir = home.join(format!("kani-{}", kani.version));
    let version = env!("CARGO_PKG_VERSION");
    let mut rows = Vec::new();
    for pin in lock.tool.iter().filter(|p| selected(&p.name, lane)) {
        let expected = if pin.name == "proofs-toolchain" {
            format!("sha256:{}", pin.sha256)
        } else {
            pin.version.clone()
        };
        let status = row(format, &pin.name, &expected, installed(pin, &dir));
        if pin.name != "ubuntu" || status != "ok" {
            rows.push(status);
        }
        if pin.name == "kani" {
            for (name, v) in [("cbmc", &pin.cbmc), ("kissat", &pin.kissat)] {
                if let Some(v) = v {
                    rows.push(row(
                        format,
                        name,
                        v,
                        output(Command::new(dir.join("bin").join(name)).arg("--version")),
                    ));
                }
            }
        }
    }
    rows.push(row(
        format,
        "cargo-tauten",
        version,
        probe("cargo-tauten", &["tauten", "--version"]),
    ));
    Ok(if rows.iter().all(|s| *s == "missing") {
        ExitCode::from(2)
    } else if rows.iter().all(|s| *s == "ok") {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

#[cfg(unix)]
mod runner;
#[cfg(unix)]
use runner::launch;

#[cfg(not(unix))]
fn launch(_: Run) -> Result<ExitCode> {
    bail!("tools run requires a Linux host with Docker")
}
