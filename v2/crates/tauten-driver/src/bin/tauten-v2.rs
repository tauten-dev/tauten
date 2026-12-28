//! `tauten-v2`: isolated driver runner for tauten v2 Fact Graph extraction (#211).
//!
//! Invokes `cargo check --workspace` using `RUSTC_WORKSPACE_WRAPPER=tauten-driver`
//! with an isolated target directory (`target/tauten-v2`) so production stable
//! builds are never disturbed.

use std::env;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use tauten_facts::{load_dir, summarize};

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

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        eprintln!(
            "usage: tauten-v2 extract [--manifest-path PATH] [--facts-dir DIR] [--target-dir DIR] [--all-targets] [--json] [-- <cargo args>]"
        );
        return ExitCode::SUCCESS;
    }
    if args[0] != "extract" {
        eprintln!(
            "tauten-v2: unknown subcommand `{}` (expected `extract`)",
            args[0]
        );
        return ExitCode::from(2);
    }

    let mut manifest_path: Option<PathBuf> = None;
    let mut facts_dir: Option<PathBuf> = None;
    let mut target_dir: Option<PathBuf> = None;
    let mut all_targets = false;
    let mut json = false;
    let mut extra_cargo: Vec<String> = Vec::new();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest-path" => {
                i += 1;
                manifest_path = args.get(i).map(PathBuf::from);
            }
            "--facts-dir" => {
                i += 1;
                facts_dir = args.get(i).map(PathBuf::from);
            }
            "--target-dir" => {
                i += 1;
                target_dir = args.get(i).map(PathBuf::from);
            }
            "--all-targets" => all_targets = true,
            "--json" => json = true,
            "--" => {
                extra_cargo.extend_from_slice(&args[i + 1..]);
                break;
            }
            other => {
                eprintln!("tauten-v2: unknown flag `{other}`");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let driver = match find_driver_bin() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("tauten-v2: {e}");
            return ExitCode::from(2);
        }
    };

    let root = manifest_path
        .as_deref()
        .and_then(Path::parent)
        .filter(|p| !p.as_os_str().is_empty())
        .map(Path::to_path_buf)
        .unwrap_or_else(|| env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));

    let target_dir = target_dir.unwrap_or_else(|| root.join("target/tauten-v2"));
    let facts_dir = facts_dir.unwrap_or_else(|| target_dir.join("facts"));

    let mut cmd = Command::new("cargo");
    cmd.arg("check").arg("--workspace");
    if let Some(mp) = &manifest_path {
        cmd.arg("--manifest-path").arg(mp);
    }
    if all_targets {
        cmd.arg("--all-targets");
    }
    cmd.args(&extra_cargo);
    cmd.env("RUSTC_WORKSPACE_WRAPPER", &driver);
    cmd.env("TAUTEN_FACTS_DIR", &facts_dir);
    cmd.env("CARGO_TARGET_DIR", &target_dir);

    let started = Instant::now();
    let status = match cmd.status() {
        Ok(s) => s,
        Err(e) => {
            eprintln!("tauten-v2: failed to run cargo: {e}");
            return ExitCode::FAILURE;
        }
    };
    let elapsed_ms = started.elapsed().as_millis();

    if !status.success() {
        return ExitCode::from(status.code().unwrap_or(1) as u8);
    }

    let crates = match load_dir(&facts_dir) {
        Ok(c) => c,
        Err(e) => {
            eprintln!(
                "tauten-v2: failed to read facts from {}: {e}",
                facts_dir.display()
            );
            return ExitCode::FAILURE;
        }
    };
    let summary = summarize(&crates);

    if json {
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
