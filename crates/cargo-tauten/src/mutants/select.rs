//! Selection operates on Cargo's manifest paths, not `crates/<package>`.
use anyhow::{Context, Result, ensure};
use cargo_metadata::Package;
use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Clone, Copy)]
pub(super) struct Shard {
    part: usize,
    total: usize,
}
impl std::str::FromStr for Shard {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, String> {
        let (k, n) = s.split_once('/').ok_or("expected zero-based k/n")?;
        let part = k
            .parse()
            .map_err(|e| format!("invalid shard index {k}: {e}"))?;
        let total = n
            .parse()
            .map_err(|e| format!("invalid shard count {n}: {e}"))?;
        if part >= total {
            return Err("expected 0 <= k < n".into());
        }
        Ok(Self { part, total })
    }
}
impl Shard {
    pub fn contains(self, index: usize) -> bool {
        index.checked_rem(self.total) == Some(self.part)
    }
}

pub(super) fn changed(root: &Path, packages: &[&Package], base: &str) -> Result<BTreeSet<String>> {
    let diff = Command::new("git")
        .current_dir(root)
        .args([
            "diff",
            "--name-only",
            "--no-renames",
            "--relative",
            "-z",
            "--end-of-options",
            &format!("{base}...HEAD"),
            "--",
            ".",
        ])
        .output()?;
    ensure!(
        diff.status.success(),
        "git diff: {}",
        String::from_utf8_lossy(&diff.stderr)
    );
    let dirs: Vec<_> = packages
        .iter()
        .map(|p| {
            Ok((
                p.manifest_path
                    .parent()
                    .context("manifest directory")?
                    .as_std_path(),
                p.name.as_str(),
            ))
        })
        .collect::<Result<_>>()?;
    let mut touched = BTreeSet::new();
    for path in diff.stdout.split(|b| *b == 0).filter(|b| !b.is_empty()) {
        let relative = Path::new(std::str::from_utf8(path).context("non-UTF-8 changed path")?);
        if relative.starts_with(".cargo")
            || matches!(
                relative.to_str(),
                Some(
                    "Cargo.toml"
                        | "Cargo.lock"
                        | "tauten-mutants.json"
                        | "rust-toolchain"
                        | "rust-toolchain.toml"
                )
            )
        {
            touched.extend(packages.iter().map(|p| p.name.to_string()));
            break;
        }
        let path: PathBuf = root.join(relative);
        if let Some((_, name)) = dirs
            .iter()
            .filter(|(d, _)| path.starts_with(d))
            .max_by_key(|(d, _)| d.components().count())
        {
            touched.insert((*name).to_owned());
        } else {
            // Shared inputs (including the lockfile or list) cannot be
            // attributed to just one package. Conservatively select all.
            touched.extend(packages.iter().map(|p| p.name.to_string()));
        }
    }
    Ok(touched)
}

/// Ask the pinned tool to expand globs: `src/**` isn't Rust's `Path::starts_with`.
fn files(root: &Path, name: &str, patterns: &[String]) -> Result<BTreeSet<String>> {
    let mut cmd = Command::new("cargo");
    cmd.current_dir(root)
        .args(["mutants", "--list", "--json", "--package", name]);
    for p in patterns {
        cmd.args(["--file", p]);
    }
    let result = cmd.output()?;
    ensure!(
        result.status.success(),
        "listing files: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    // --list returns mutant objects (their file field), not just Rust paths
    // that contain no opted-in mutable sites.
    #[derive(serde::Deserialize)]
    struct Listed {
        file: String,
    }
    let found: Vec<Listed> = serde_json::from_slice(&result.stdout)?;
    Ok(found.into_iter().map(|m| m.file).collect())
}

pub(super) fn restrict(
    root: &Path,
    name: &str,
    configured: &[String],
    cli: &[String],
) -> Result<Option<Vec<String>>> {
    if cli.is_empty() {
        return Ok(Some(configured.to_owned()));
    }
    if configured.is_empty() {
        return Ok(Some(cli.to_owned()));
    }
    let configured = files(root, name, configured)?;
    let requested = files(root, name, cli)?;
    let common: Vec<_> = configured.intersection(&requested).cloned().collect();
    for path in &common {
        ensure!(
            !path.contains(['*', '?', '[', ']', '{', '}', '\\']),
            "cannot pass literal path as a glob: {path}"
        );
    }
    Ok((!common.is_empty()).then_some(common))
}
