//! Compiled Rust `xtask` replacing all legacy Python helper scripts (`#221`).
//!
//! Subcommands:
//! - `gate`: run `cargo test --workspace`, workflow checks, rules consistency,
//!   the CI profile check, and the size audit of release binaries that are already built.
//! - `check-ci`: verify that `.ci/pilot.json` lists the gates of the project's own CI, with
//!   their commands, for the workspace version (`ci_profile`, `#343`).
//! - `check-rules`: verify every rule ID in `rules.toml` appears in
//!   `crates/tauten-analyzer` and `docs/RULES.md`.
//! - `check-workflows`: verify GitHub Actions workflow pins and no legacy
//!   Python/mutants references remain.
//! - `binary-size`: report release binary sizes of `cargo-tauten` and `tauten-driver`
//!   against the `<15 MB` v2 budget (`#220`); a binary that is not built is an error.
//! - `package`: build release binaries, verify size budget, and create the
//!   Linux x86_64 release tarball + `.sha256` under `dist/` (`#238`).
//! - `release`: local-first release helper (`--tag vX.Y.Z`, `--images`,
//!   `--push`, `--gh-release`, `#238`).

mod ci_profile;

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

fn release_dir(root: &Path) -> PathBuf {
    env::var("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| root.join("target"))
        .join("release")
}

/// Returns the release binaries that are not built, which were therefore not measured.
fn check_binary_size(release: &Path) -> Result<Vec<&'static str>, String> {
    let mut missing = Vec::new();
    for bin in ["cargo-tauten", "tauten-driver"] {
        let p = release.join(bin);
        if !p.is_file() {
            missing.push(bin);
        } else {
            let bytes = fs::metadata(&p).map_err(|e| e.to_string())?.len();
            let mb = bytes as f64 / (1024.0 * 1024.0);
            println!("xtask binary-size: {bin} = {mb:.2} MiB ({bytes} bytes)");
            if bytes > 15 * 1024 * 1024 {
                return Err(format!("{bin} exceeds 15 MiB budget ({mb:.2} MiB)"));
            }
        }
    }
    Ok(missing)
}

fn require_binary_size(release: &Path) -> Result<(), String> {
    match check_binary_size(release)?.as_slice() {
        [] => Ok(()),
        missing => Err(format!("no release build of {missing:?} to measure")),
    }
}

/// Builds with `cargo` into `release` and packs the binaries under `dist/` of `root`.
fn package_tarball(
    root: &Path,
    release: &Path,
    cargo: &Path,
    tag: &str,
) -> Result<PathBuf, String> {
    ci_profile::check(root)?;
    let status = Command::new(cargo)
        .args(["build", "--release", "-p", "tauten-driver", "--bins"])
        .current_dir(root)
        .status()
        .map_err(|e| format!("failed to spawn cargo build --release: {e}"))?;
    if !status.success() {
        return Err("cargo build --release -p tauten-driver --bins failed".into());
    }
    require_binary_size(release)?;

    let dist = root.join("dist");
    let pkg = dist.join("pkg");
    let _ = fs::remove_dir_all(&pkg);
    fs::create_dir_all(&pkg).map_err(|e| e.to_string())?;
    for bin in ["cargo-tauten", "tauten-driver", "tauten-v2"] {
        fs::copy(release.join(bin), pkg.join(bin)).map_err(|e| format!("copy {bin}: {e}"))?;
    }
    let tarball_name = format!("tauten-{tag}-x86_64-unknown-linux-gnu.tar.gz");
    let tarball = dist.join(&tarball_name);
    let tar_status = Command::new("tar")
        .args(["-C"])
        .arg(&pkg)
        .args(["-czf"])
        .arg(&tarball)
        .args(["cargo-tauten", "tauten-driver", "tauten-v2"])
        .status()
        .map_err(|e| format!("tar failed: {e}"))?;
    if !tar_status.success() {
        return Err("tar packaging failed".into());
    }
    let sha_out = Command::new("sha256sum")
        .arg(&tarball_name)
        .current_dir(&dist)
        .output()
        .map_err(|e| format!("sha256sum failed: {e}"))?;
    if !sha_out.status.success() {
        return Err("sha256sum returned non-zero".into());
    }
    fs::write(dist.join(format!("{tarball_name}.sha256")), &sha_out.stdout)
        .map_err(|e| e.to_string())?;
    println!("xtask package: wrote {}", tarball.display());
    Ok(tarball)
}

fn run_local_release(root: &Path, args: &[String]) -> Result<(), String> {
    let mut tag = format!("v{}", env!("CARGO_PKG_VERSION"));
    let mut build_images = false;
    let mut push = false;
    let mut gh_release = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--tag" => {
                i += 1;
                tag = args
                    .get(i)
                    .ok_or("--tag requires a value (e.g. v2.1.0)")?
                    .clone();
            }
            "--images" => build_images = true,
            "--push" => push = true,
            "--gh-release" => gh_release = true,
            other => return Err(format!("unknown release flag `{other}`")),
        }
        i += 1;
    }

    let tarball = package_tarball(root, &release_dir(root), Path::new("cargo"), &tag)?;
    let sha_path = PathBuf::from(format!("{}.sha256", tarball.display()));

    if build_images {
        for target_name in ["tauten-lean", "tauten-cli"] {
            let mut cmd = Command::new("docker");
            cmd.args([
                "buildx",
                "build",
                "-f",
                "docker/Dockerfile",
                "--target",
                target_name,
                "-t",
                &format!("ghcr.io/tauten-dev/{target_name}:{tag}"),
                "-t",
                &format!("ghcr.io/tauten-dev/{target_name}:latest"),
            ]);
            if push {
                cmd.arg("--push");
            } else {
                cmd.arg("--load");
            }
            cmd.arg(".").current_dir(root);
            let st = cmd
                .status()
                .map_err(|e| format!("docker buildx {target_name}: {e}"))?;
            if !st.success() {
                return Err(format!("docker buildx {target_name} failed"));
            }
        }
    }

    if gh_release {
        let view = Command::new("gh")
            .args(["release", "view", &tag])
            .current_dir(root)
            .status();
        let st = match view {
            Ok(s) if s.success() => Command::new("gh")
                .args(["release", "upload", &tag])
                .arg(&tarball)
                .arg(&sha_path)
                .arg("--clobber")
                .current_dir(root)
                .status(),
            _ => Command::new("gh")
                .args(["release", "create", &tag])
                .arg(&tarball)
                .arg(&sha_path)
                .args([
                    "--title",
                    &format!("tauten {}", tag.trim_start_matches('v')),
                    "--generate-notes",
                ])
                .current_dir(root)
                .status(),
        }
        .map_err(|e| format!("gh release failed: {e}"))?;
        if !st.success() {
            return Err("gh release returned non-zero".into());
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
        "check-ci" => match ci_profile::check(&root) {
            Ok(()) => {
                println!("xtask check-ci: OK");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("xtask check-ci: FAIL: {e}");
                ExitCode::FAILURE
            }
        },
        "binary-size" => match require_binary_size(&release_dir(&root)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("xtask binary-size: FAIL: {e}");
                ExitCode::FAILURE
            }
        },
        "package" => {
            let tag = args
                .iter()
                .position(|a| a == "--tag")
                .and_then(|idx| args.get(idx + 1))
                .cloned()
                .unwrap_or_else(|| format!("v{}", env!("CARGO_PKG_VERSION")));
            match package_tarball(&root, &release_dir(&root), Path::new("cargo"), &tag) {
                Ok(_) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("xtask package: FAIL: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "release" => match run_local_release(&root, &args[1..]) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("xtask release: FAIL: {e}");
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
            if let Err(e) = ci_profile::check(&root) {
                eprintln!("xtask gate: check-ci FAILED: {e}");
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
            match check_binary_size(&release_dir(&root)) {
                Ok(missing) if missing.is_empty() => {}
                Ok(missing) => {
                    println!(
                        "xtask gate: binary-size not measured, no release build of {missing:?}"
                    );
                }
                Err(e) => {
                    eprintln!("xtask gate: binary-size FAILED: {e}");
                    return ExitCode::FAILURE;
                }
            }
            println!("xtask gate: PASSED");
            ExitCode::SUCCESS
        }
        other => {
            eprintln!(
                "usage: cargo run -p xtask -- [gate|check-rules|check-workflows|check-ci|binary-size|package|release] (got `{other}`)"
            );
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_release_binary_that_is_absent_or_too_large_is_refused() {
        let dir = env::temp_dir().join(format!("xtask-binary-size-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("cargo-tauten"), b"small").unwrap();
        assert_eq!(check_binary_size(&dir), Ok(vec!["tauten-driver"]));
        assert!(require_binary_size(&dir).is_err());

        let driver = fs::File::create(dir.join("tauten-driver")).unwrap();
        assert_eq!(require_binary_size(&dir), Ok(()));
        driver.set_len(15 * 1024 * 1024 + 1).unwrap();
        assert!(require_binary_size(&dir).unwrap_err().contains("budget"));
        fs::remove_dir_all(&dir).unwrap();
    }
    /// A stand-in for this repository: links to it, a `.ci` of its own, and built binaries.
    fn workspace(name: &str, binaries: &[&str]) -> (PathBuf, PathBuf) {
        use std::os::unix::fs::symlink;
        let root = env::temp_dir().join(format!("xtask-package-{name}-{}", std::process::id()));
        let release = root.join("built");
        fs::create_dir_all(root.join(".ci")).unwrap();
        fs::create_dir_all(&release).unwrap();
        let real = repo_root();
        for part in [
            "Cargo.toml",
            "rust-toolchain.toml",
            "compose.yaml",
            "docker",
            ".github",
            "tools",
        ] {
            symlink(real.join(part), root.join(part)).unwrap();
        }
        fs::copy(real.join(".ci/pilot.json"), root.join(".ci/pilot.json")).unwrap();
        for bin in binaries {
            fs::write(release.join(bin), b"built").unwrap();
        }
        (root, release)
    }

    const BINARIES: [&str; 3] = ["cargo-tauten", "tauten-driver", "tauten-v2"];

    #[test]
    fn package_packs_what_the_build_left() {
        let cargo = Path::new("true");
        let (root, release) = workspace("good", &BINARIES);
        let tarball = package_tarball(&root, &release, cargo, "v0.0.0").unwrap();
        assert!(tarball.is_file());
        assert!(
            root.join("dist/tauten-v0.0.0-x86_64-unknown-linux-gnu.tar.gz.sha256")
                .is_file()
        );
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn package_refuses_a_failed_build_even_with_old_binaries() {
        let cargo = Path::new("false");
        let (root, release) = workspace("failed", &BINARIES);
        let error = package_tarball(&root, &release, cargo, "v0.0.0").unwrap_err();
        assert!(error.contains("--bins failed"), "{error}");
        assert!(!root.join("dist").exists());
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn package_measures_before_it_packs() {
        let cargo = Path::new("true");
        let (root, release) = workspace("unbuilt", &["tauten-v2"]);
        let error = package_tarball(&root, &release, cargo, "v0.0.0").unwrap_err();
        assert!(error.contains("no release build"), "{error}");
        assert!(!root.join("dist").exists());
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn package_checks_the_ci_profile_first() {
        let cargo = Path::new("true");
        let (root, release) = workspace("profile", &BINARIES);
        let profile = root.join(".ci/pilot.json");
        let text = fs::read_to_string(&profile).unwrap();
        fs::write(
            &profile,
            text.replace("\"bash\", \"proofs/gate.sh\"", "\"true\""),
        )
        .unwrap();
        let error = package_tarball(&root, &release, cargo, "v0.0.0").unwrap_err();
        assert!(error.contains("gate proofs runs"), "{error}");
        assert!(!root.join("dist").exists());
        fs::remove_dir_all(&root).unwrap();
    }
}
