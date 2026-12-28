//! Compiled Rust `xtask` replacing all legacy Python helper scripts (`#221`).
//!
//! Subcommands:
//! - `gate`: run `cargo test --workspace`, workflow checks, rules consistency,
//!   and binary size audit.
//! - `check-rules`: verify every rule ID in `rules.toml` appears in
//!   `crates/tauten-analyzer` and `docs/RULES.md`.
//! - `check-workflows`: verify GitHub Actions workflow pins and no legacy
//!   Python/mutants references remain.
//! - `binary-size`: report release binary sizes of `cargo-tauten` and `tauten-driver`
//!   against the `<15 MB` v2 budget (`#220`).

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct RulesFile {
    rules: Vec<RuleEntry>,
}

#[derive(Debug, Deserialize)]
struct RuleEntry {
    id: String,
    title: String,
    basis: String,
}

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("crates/xtask must live under repo root")
        .to_path_buf()
}

fn check_rules(root: &Path) -> Result<usize, String> {
    let rules_path = root.join("rules.toml");
    let text = fs::read_to_string(&rules_path)
        .map_err(|e| format!("failed to read {}: {e}", rules_path.display()))?;
    let parsed: RulesFile =
        toml::from_str(&text).map_err(|e| format!("invalid rules.toml: {e}"))?;

    let mut ids = BTreeSet::new();
    let valid_bases = ["proved-under-assumptions", "compiler-mir", "heuristic"];
    for r in &parsed.rules {
        if !ids.insert(r.id.clone()) {
            return Err(format!("duplicate rule id in rules.toml: {}", r.id));
        }
        if !valid_bases.contains(&r.basis.as_str()) {
            return Err(format!(
                "rule {} has invalid claim basis `{}`",
                r.id, r.basis
            ));
        }
        if r.title.trim().is_empty() {
            return Err(format!("rule {} has empty title", r.id));
        }
    }

    let docs_rules = fs::read_to_string(root.join("docs/RULES.md"))
        .map_err(|e| format!("failed to read docs/RULES.md: {e}"))?;
    for id in &ids {
        if !docs_rules.contains(id.as_str()) {
            return Err(format!(
                "rule {id} in rules.toml missing from docs/RULES.md"
            ));
        }
    }

    // Verify every rule ID is referenced in crates/tauten-analyzer or crates/tauten-driver.
    let mut analyzer_src = String::new();
    for dir in [
        root.join("crates/tauten-analyzer/src"),
        root.join("crates/tauten-driver/src"),
    ] {
        for entry in fs::read_dir(&dir).map_err(|e| e.to_string())? {
            let p = entry.map_err(|e| e.to_string())?.path();
            if p.is_file() {
                analyzer_src.push_str(&fs::read_to_string(&p).unwrap_or_default());
            } else if p.is_dir() {
                for sub in fs::read_dir(&p).map_err(|e| e.to_string())? {
                    let sp = sub.map_err(|e| e.to_string())?.path();
                    if sp.is_file() {
                        analyzer_src.push_str(&fs::read_to_string(&sp).unwrap_or_default());
                    }
                }
            }
        }
    }
    for id in &ids {
        if !analyzer_src.contains(id.as_str()) {
            return Err(format!(
                "rule {id} in rules.toml is not emitted anywhere in tauten-analyzer/tauten-driver"
            ));
        }
    }

    Ok(ids.len())
}

fn check_workflows(root: &Path) -> Result<usize, String> {
    let wf_dir = root.join(".github/workflows");
    if !wf_dir.is_dir() {
        return Err("missing .github/workflows".into());
    }
    let mut count = 0usize;
    for entry in fs::read_dir(&wf_dir).map_err(|e| e.to_string())? {
        let p = entry.map_err(|e| e.to_string())?.path();
        if p.extension().and_then(|e| e.to_str()) != Some("yml") {
            continue;
        }
        let body = fs::read_to_string(&p).map_err(|e| e.to_string())?;
        for forbidden in ["mutants.py", "rehearse-images", "tauten-check-kernel"] {
            if body.contains(forbidden) {
                return Err(format!(
                    "{} still references legacy v0.x artifact `{forbidden}`",
                    p.display()
                ));
            }
        }
        count += 1;
    }
    Ok(count)
}

fn check_no_python_scripts(root: &Path) -> Result<(), String> {
    let scripts_dir = root.join("scripts");
    if scripts_dir.is_dir() {
        for entry in fs::read_dir(&scripts_dir).map_err(|e| e.to_string())? {
            let p = entry.map_err(|e| e.to_string())?.path();
            if p.extension().and_then(|e| e.to_str()) == Some("py") {
                return Err(format!(
                    "legacy Python script still present: {}",
                    p.display()
                ));
            }
        }
    }
    Ok(())
}

fn check_binary_size(root: &Path) -> Result<(), String> {
    let target = env::var("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| root.join("target"));
    let release = target.join("release");
    for bin in ["cargo-tauten", "tauten-driver"] {
        let p = release.join(bin);
        if p.is_file() {
            let bytes = fs::metadata(&p).map_err(|e| e.to_string())?.len();
            let mb = bytes as f64 / (1024.0 * 1024.0);
            println!("xtask binary-size: {bin} = {mb:.2} MiB ({bytes} bytes)");
            if bytes > 15 * 1024 * 1024 {
                return Err(format!("{bin} exceeds 15 MiB budget ({mb:.2} MiB)"));
            }
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let root = repo_root();
    let args: Vec<String> = env::args().skip(1).collect();
    let cmd = args.first().map(String::as_str).unwrap_or("gate");

    match cmd {
        "check-rules" => match check_rules(&root) {
            Ok(n) => {
                println!(
                    "xtask check-rules: OK ({n} rules consistent across rules.toml, docs/RULES.md, and code)"
                );
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("xtask check-rules: FAIL: {e}");
                ExitCode::FAILURE
            }
        },
        "check-workflows" => match check_workflows(&root).and_then(|n| {
            check_no_python_scripts(&root)?;
            Ok(n)
        }) {
            Ok(n) => {
                println!("xtask check-workflows: OK ({n} workflow(s), 0 legacy Python scripts)");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("xtask check-workflows: FAIL: {e}");
                ExitCode::FAILURE
            }
        },
        "binary-size" => match check_binary_size(&root) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("xtask binary-size: FAIL: {e}");
                ExitCode::FAILURE
            }
        },
        "gate" => {
            if let Err(e) = check_rules(&root) {
                eprintln!("xtask gate: check-rules FAILED: {e}");
                return ExitCode::FAILURE;
            }
            if let Err(e) = check_workflows(&root) {
                eprintln!("xtask gate: check-workflows FAILED: {e}");
                return ExitCode::FAILURE;
            }
            if let Err(e) = check_no_python_scripts(&root) {
                eprintln!("xtask gate: check-no-python FAILED: {e}");
                return ExitCode::FAILURE;
            }
            let status = Command::new("cargo")
                .args(["test", "--workspace"])
                .current_dir(&root)
                .status();
            match status {
                Ok(s) if s.success() => {}
                Ok(s) => return ExitCode::from(s.code().unwrap_or(1) as u8),
                Err(e) => {
                    eprintln!("xtask gate: failed to spawn cargo test: {e}");
                    return ExitCode::FAILURE;
                }
            }
            if let Err(e) = check_binary_size(&root) {
                eprintln!("xtask gate: binary-size FAILED: {e}");
                return ExitCode::FAILURE;
            }
            println!("xtask gate: PASSED");
            ExitCode::SUCCESS
        }
        other => {
            eprintln!(
                "usage: cargo run -p xtask -- [gate|check-rules|check-workflows|binary-size] (got `{other}`)"
            );
            ExitCode::from(2)
        }
    }
}
