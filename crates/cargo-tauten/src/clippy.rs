//! Run clippy over the whole workspace in one `cargo check`, with
//! `cargo-tauten` itself as the workspace rustc wrapper (see `wrapper`), so
//! each crate is linted exactly once, with its own tier's flags.

use std::collections::BTreeMap;
use std::collections::hash_map::DefaultHasher;
use std::fs;
use std::hash::{Hash, Hasher};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};
use cargo_metadata::Message;
use tauten_check::diag::{CompilerMessage, from_compiler};
use tauten_check::{Diagnostic, Profile, Tier};

use crate::workspace::Loaded;
use crate::wrapper;

// Only names, never arbitrary rustc syntax or flags. Declaring the names
// suppresses unexpected_cfgs for the harness, without enabling any branch.
fn check_cfg(metadata: &serde_json::Value) -> Result<String> {
    let mut names = vec!["kani"];
    if let Some(list) = metadata.get("tauten").and_then(|t| t.get("check-cfg")) {
        for item in list
            .as_array()
            .context("tauten.check-cfg must be an array of cfg names")?
        {
            let name = item.as_str().context("check-cfg expects a cfg name")?;
            if name == "_"
                || !name.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
                || !name.chars().all(|c| c == '_' || c.is_ascii_alphanumeric())
            {
                bail!("invalid check-cfg name: {name:?}");
            }
            names.push(name);
        }
    }
    names.sort_unstable();
    names.dedup();
    Ok(names.join(","))
}

pub fn run(
    profile: &Profile,
    ws: &Loaded,
    selection: Option<&[String]>,
) -> Result<Vec<Diagnostic>> {
    let chosen = |name: &str| selection.is_none_or(|names| names.iter().any(|n| n == name));
    let tiers: BTreeMap<String, Tier> = ws
        .model
        .members
        .iter()
        .filter(|m| chosen(&m.name))
        .filter_map(|m| m.tier().map(|t| (m.name.clone(), t)))
        .collect();
    let tier_spec = tiers
        .iter()
        .map(|(name, tier)| format!("{name}={tier}"))
        .collect::<Vec<_>>()
        .join(",");

    // Cargo does not fingerprint what a wrapper adds, so key the build
    // directory by everything the wrapper reads.
    let cfg_names = check_cfg(&ws.metadata.workspace_metadata)?;
    let mut hasher = DefaultHasher::new();
    (
        env!("CARGO_PKG_VERSION"),
        tauten_check::profile::EMBEDDED_RULES,
        &tier_spec,
        &cfg_names,
        profile.declared().collect::<Vec<_>>(),
    )
        .hash(&mut hasher);
    let base = ws
        .metadata
        .target_directory
        .as_std_path()
        .join("tauten")
        .join(format!("{:016x}", hasher.finish()));
    let conf_root = base.join("conf");
    for tier in Tier::ALL {
        for test in [false, true] {
            let dir = conf_root.join(wrapper::conf_dir_name(tier, test));
            fs::create_dir_all(&dir).with_context(|| format!("creating {}", dir.display()))?;
            fs::write(dir.join("clippy.toml"), profile.clippy_toml(tier, test)?)
                .context("writing generated clippy.toml")?;
        }
    }

    let cargo = std::env::var_os("CARGO").map_or_else(|| PathBuf::from("cargo"), PathBuf::from);
    let exe = std::env::current_exe().context("locating cargo-tauten")?;
    let mut cmd = Command::new(cargo);
    cmd.current_dir(ws.root())
        .arg("check")
        .arg("--manifest-path")
        .arg(ws.root().join("Cargo.toml"))
        .args(match selection {
            None => vec!["--workspace".to_owned()],
            Some(names) => names
                .iter()
                .flat_map(|name| ["-p".to_owned(), name.clone()])
                .collect(),
        })
        .args([
            "--all-targets",
            "--keep-going",
            "--message-format=json",
            "--quiet",
        ])
        .arg("--target-dir")
        .arg(base.join("build"))
        .env("RUSTC_WORKSPACE_WRAPPER", exe)
        .env(wrapper::ENV_ACTIVE, "1")
        .env(wrapper::ENV_TIERS, &tier_spec)
        .env(wrapper::ENV_CHECK_CFG, cfg_names)
        .env(wrapper::ENV_CONF_ROOT, &conf_root)
        .env(wrapper::ENV_DRIVER, clippy_driver(ws.root())?);

    // Drain both pipes together: a failed build script can fill stderr
    // before the last JSON line is written on stdout.
    let output = cmd.output().context("running `cargo check`")?;
    let mut failures = String::new();
    let mut diags = Vec::new();
    // `TAUTEN_RECORD_COMPILER_JSON=<file>` keeps the raw messages, to record
    // the golden output in `tests/golden/` for a new toolchain.
    let mut record = match std::env::var_os("TAUTEN_RECORD_COMPILER_JSON") {
        Some(path) => Some(fs::File::create(&path).context("creating the compiler record")?),
        None => None,
    };
    for line in output.stdout.as_slice().lines() {
        let line = line.context("reading compiler output")?;
        if let Some(file) = record.as_mut() {
            writeln!(file, "{line}").context("writing the compiler record")?;
        }
        let Ok(Message::CompilerMessage(m)) = serde_json::from_str::<Message>(&line) else {
            continue;
        };
        if !output.status.success()
            && m.message.level == cargo_metadata::diagnostic::DiagnosticLevel::Error
        {
            failures.push_str(m.message.rendered.as_deref().unwrap_or(&m.message.message));
            failures.push('\n');
        }
        let Some(krate) = ws.package_name(&m.package_id) else {
            continue;
        };
        if !chosen(krate) {
            continue;
        }
        let tier = tiers.get(krate).copied();
        let msg = convert(&m.message);
        if let Some(d) = unresolved_ban(profile, krate, tier, &msg, &conf_root) {
            diags.push(d);
            continue;
        }
        diags.extend(from_compiler(profile, krate, tier, &msg));
    }
    // Profile lints compile at warn level. A nonzero Cargo status means
    // incomplete coverage, even when another crate supplied findings.
    // Never let that partial set reach the baseline ratchet or writer.
    if !output.status.success() {
        bail!(
            "`cargo check` failed; not all crates were checked. Baseline unchanged.\n{failures}{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    Ok(diags)
}

/// `clippy-driver` of the toolchain that applies in the workspace root.
fn clippy_driver(root: &Path) -> Result<PathBuf> {
    let output = Command::new("rustc")
        .current_dir(root)
        .args(["--print", "sysroot"])
        .output()
        .context("running `rustc --print sysroot`")?;
    let sysroot = String::from_utf8(output.stdout).context("sysroot is not UTF-8")?;
    let driver = Path::new(sysroot.trim()).join("bin").join("clippy-driver");
    if !driver.is_file() {
        bail!(
            "{} not found; install it with `rustup component add clippy`",
            driver.display()
        );
    }
    note_toolchain(&driver);
    Ok(driver)
}

/// The Rust release this build's Clippy profile was qualified with: the
/// workspace `rust-version` (#102).
const QUALIFIED_RUST: &str = env!("CARGO_PKG_RUST_VERSION");

/// A note on stderr when the active `clippy-driver` is from another Rust
/// release than the one tauten was qualified with: another toolchain can
/// change which findings appear. Informational only; it is not a finding
/// and changes no verdict.
fn note_toolchain(driver: &Path) {
    let Ok(output) = Command::new(driver).arg("--version").output() else {
        return;
    };
    let found = String::from_utf8_lossy(&output.stdout);
    if let Some(note) = toolchain_note(found.trim(), QUALIFIED_RUST) {
        eprintln!("tauten: note: {note}");
    }
}

/// `clippy-driver --version` prints `clippy 0.1.N (...)` for Rust `1.N`.
/// None when the minor releases agree or either version is unreadable.
fn toolchain_note(found: &str, qualified: &str) -> Option<String> {
    let clippy_minor = found
        .split_whitespace()
        .nth(1)?
        .strip_prefix("0.1.")?
        .split(['.', '-'])
        .next()?
        .parse::<u32>()
        .ok()?;
    let rust_minor = qualified
        .strip_prefix("1.")?
        .split('.')
        .next()?
        .parse::<u32>()
        .ok()?;
    (clippy_minor != rust_minor).then(|| {
        format!(
            "the active clippy-driver is `{found}` (Rust 1.{clippy_minor}); this cargo-tauten \
             was qualified with Rust {qualified}, and another toolchain can change which \
             findings appear"
        )
    })
}

fn convert(d: &cargo_metadata::diagnostic::Diagnostic) -> CompilerMessage {
    let primary = d.spans.iter().find(|s| s.is_primary);
    CompilerMessage {
        level: level(d.level).to_owned(),
        code: d.code.as_ref().map(|c| c.code.clone()),
        message: d.message.clone(),
        notes: d.children.iter().map(|c| c.message.clone()).collect(),
        file: primary.map(|s| s.file_name.clone()),
        line: primary.and_then(|s| u32::try_from(s.line_start).ok()),
        column: primary.and_then(|s| u32::try_from(s.column_start).ok()),
    }
}

/// A compiler message with no code whose primary span is in the generated
/// Clippy configuration is about an entry there. Built-in entries carry
/// `allow-invalid`, so it is about a ban the workspace declared whose path
/// does not resolve in this crate: a `TAU-A000` error at the workspace
/// manifest, never silently an inert ban. No message text is matched.
fn unresolved_ban(
    profile: &Profile,
    krate: &str,
    tier: Option<Tier>,
    msg: &CompilerMessage,
    conf_root: &Path,
) -> Option<Diagnostic> {
    let in_conf = msg
        .file
        .as_deref()
        .is_some_and(|file| Path::new(file).starts_with(conf_root));
    if msg.code.is_some() || !in_conf {
        return None;
    }
    let rule = profile.rule("TAU-A000")?;
    let mut d = Diagnostic::for_rule(
        rule,
        tauten_check::Severity::Error,
        krate,
        tier,
        format!(
            "a ban declared in [[workspace.metadata.tauten.ban]] does not resolve in crate `{krate}`: {}",
            msg.message
        ),
    );
    d.source = "clippy.toml".to_owned();
    d.why = Some("A declared ban whose path does not exist where its crate is visible bans nothing; it must not look declared.".to_owned());
    d.fix = Some("Correct the `path` of the entry, or remove it.".to_owned());
    d.ban = Some("project".to_owned());
    Some(d.at(Some("Cargo.toml".to_owned()), None, None))
}

fn level(level: cargo_metadata::diagnostic::DiagnosticLevel) -> &'static str {
    use cargo_metadata::diagnostic::DiagnosticLevel as L;
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "DiagnosticLevel is non_exhaustive"
    )]
    match level {
        L::Error | L::Ice => "error",
        L::Warning => "warning",
        _ => "note",
    }
}

/// The compiler output of the pinned toolchain on `fixtures/cases`,
/// recorded by `scripts/record-golden`, replayed through the conversion and
/// the proved `kept` decision: a toolchain update that changes message
/// shapes (codes, levels, spans, notes naming a TAU rule) fails here.
#[cfg(test)]
mod golden {
    use super::*;

    const TOOLCHAIN: &str = "1.98.0";

    fn tier_of(cases: &Path, name: &str) -> Option<Tier> {
        let text = fs::read_to_string(cases.join(name).join("Cargo.toml")).ok()?;
        let table: toml::Table = text.parse().ok()?;
        let raw = table
            .get("package")?
            .get("metadata")?
            .get("tauten")?
            .get("tier")?
            .as_str()?;
        Tier::parse(raw)
    }

    #[test]
    fn golden_compiler_output_maps_to_the_recorded_findings() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
        let golden = manifest.join("tests").join("golden");
        let cases = manifest.join("../../fixtures/cases");
        let profile = Profile::embedded().expect("profile");
        let text = fs::read_to_string(golden.join(format!("rustc-{TOOLCHAIN}.jsonl")))
            .expect("recorded compiler output");
        let mut lines = Vec::new();
        for line in text.lines() {
            let Ok(Message::CompilerMessage(m)) = serde_json::from_str::<Message>(line) else {
                panic!("not a compiler message: {line}");
            };
            let name = m
                .package_id
                .repr
                .split('#')
                .next()
                .and_then(|p| p.rsplit('/').next())
                .expect("package name")
                .to_owned();
            let tier = tier_of(&cases, &name);
            if let Some(d) = from_compiler(&profile, &name, tier, &convert(&m.message)) {
                lines.push(format!(
                    "{name} {} {:?} {}:{}",
                    d.id,
                    d.severity,
                    d.line.unwrap_or(0),
                    d.column.unwrap_or(0)
                ));
            }
        }
        lines.sort();
        let got = lines.join("\n") + "\n";
        let expected_path = golden.join(format!("rustc-{TOOLCHAIN}.expected"));
        if std::env::var_os("TAUTEN_BLESS").is_some() {
            fs::write(&expected_path, &got).expect("bless");
        }
        let expected = fs::read_to_string(&expected_path).expect("expected findings");
        assert_eq!(got, expected, "re-record with scripts/record-golden");
    }
}

#[cfg(test)]
mod toolchain_tests {
    use super::toolchain_note;

    #[test]
    fn same_minor_release_is_silent() {
        assert_eq!(
            toolchain_note("clippy 0.1.98 (abc1234 2026-10-30)", "1.98"),
            None
        );
        assert_eq!(toolchain_note("clippy 0.1.98", "1.98.0"), None);
    }

    #[test]
    fn another_release_is_named() {
        let note =
            toolchain_note("clippy 0.1.99-nightly (abc 2026-11-01)", "1.98").expect("a note");
        assert!(note.contains("Rust 1.99") && note.contains("qualified with Rust 1.98"));
    }

    #[test]
    fn unreadable_versions_are_silent() {
        assert_eq!(toolchain_note("", "1.98"), None);
        assert_eq!(toolchain_note("clippy 2.0.0", "1.98"), None);
        assert_eq!(toolchain_note("clippy 0.1.98", "unknown"), None);
    }
}
