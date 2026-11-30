//! `cargo tauten persisted` and the check of TAU-R005: a lock on the shape
//! of persisted types, with recorded dispositions (RFC
//! `2026-11-30-persisted-shape-lock`, #113).
//!
//! Declarations live in the root manifest:
//!
//! ```toml
//! [[workspace.metadata.tauten.persisted]]
//! name  = "package-receipt"
//! items = ["crates/store/src/receipt.rs::PackageReceipt"]
//! codec = ["serde", "serde_json"]
//! ```
//!
//! This module reads the files and writes the lock; every decision is in
//! [`tauten_check::persisted`] and the proved kernel functions it calls.

use std::fs;
use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use tauten_check::persisted::{
    self, Acceptance, Current, Declared, LOCK_FILE, Lock, State, Status,
};

/// What the command line asks for.
pub enum Action {
    /// Print the status; exit 1 unless current.
    Status,
    /// Lock the entries that are declared and not locked.
    Record,
    /// Record a disposition for one entry.
    Accept {
        /// The entry.
        name: String,
        /// What happens to the stored bytes.
        disposition: persisted::Disposition,
        /// Why.
        reason: String,
        /// Optional pointers supporting the reason.
        evidence: Vec<String>,
    },
}

/// The declarations in the root manifest.
fn declarations(root: &Path) -> Result<Vec<Declared>> {
    let path = root.join("Cargo.toml");
    let text = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let table: toml::Table = text
        .parse()
        .with_context(|| format!("parsing {}", path.display()))?;
    let Some(list) = table
        .get("workspace")
        .and_then(|w| w.get("metadata"))
        .and_then(|m| m.get("tauten"))
        .and_then(|t| t.get("persisted"))
    else {
        return Ok(Vec::new());
    };
    let declared: Vec<Declared> = list
        .clone()
        .try_into()
        .context("reading [[workspace.metadata.tauten.persisted]]")?;
    let mut seen = std::collections::BTreeSet::new();
    for d in &declared {
        if d.items.is_empty() {
            bail!("persisted entry `{}` declares no items", d.name);
        }
        if !seen.insert(d.name.as_str()) {
            bail!("persisted entry `{}` is declared twice", d.name);
        }
    }
    Ok(declared)
}

fn read_lock(root: &Path) -> Result<Option<Lock>> {
    let path = root.join(LOCK_FILE);
    if !path.is_file() {
        return Ok(None);
    }
    let text = fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    persisted::parse_lock(&text)
        .map(Some)
        .map_err(anyhow::Error::msg)
}

/// The current shapes of every declared entry.
fn current(root: &Path, declared: &[Declared]) -> Result<Vec<Current>> {
    let versions = if declared.iter().any(|d| !d.codec.is_empty()) {
        let text = fs::read_to_string(root.join("Cargo.lock")).unwrap_or_default();
        persisted::lock_versions(&text).map_err(anyhow::Error::msg)?
    } else {
        std::collections::BTreeMap::new()
    };
    let read = |rel: &str| fs::read_to_string(root.join(rel)).ok();
    Ok(declared
        .iter()
        .map(|d| persisted::compute(d, &read, &versions))
        .collect())
}

/// The status of the declarations against the lock, or `None` when the
/// project declares nothing and has no lock.
fn load(root: &Path) -> Result<Option<(Vec<Current>, Lock, Status)>> {
    let declared = declarations(root)?;
    let lock = read_lock(root)?;
    if declared.is_empty() && lock.is_none() {
        return Ok(None);
    }
    let lock = lock.unwrap_or_default();
    let now = current(root, &declared)?;
    let status = persisted::status(&now, &lock);
    Ok(Some((now, lock, status)))
}

/// TAU-R005 for `cargo tauten check`: nothing for a project that declares
/// no entry and has no lock.
pub fn check(
    root: &Path,
    profile: &tauten_check::Profile,
) -> Result<Vec<tauten_check::Diagnostic>> {
    Ok(load(root)?
        .map(|(_, _, status)| persisted::diagnostics(profile, &status))
        .unwrap_or_default())
}

fn write_lock(root: &Path, lock: &Lock) -> Result<()> {
    let text = persisted::render_lock(lock).map_err(anyhow::Error::msg)?;
    let target = root.join(LOCK_FILE);
    let temporary = root.join(format!("{LOCK_FILE}.tmp"));
    fs::write(&temporary, text).with_context(|| format!("writing {}", temporary.display()))?;
    fs::rename(&temporary, &target).with_context(|| format!("writing {}", target.display()))
}

fn print_status(status: &Status) {
    for (name, state) in &status.entries {
        match state {
            State::Current => println!("{name}: current"),
            State::NotLocked => println!("{name}: declared, not locked"),
            State::Changed(moved) => println!("{name}: changed ({})", moved.join(", ")),
            State::Inconsistent => println!("{name}: inconsistent with its recorded history"),
            State::Unreadable(why) => println!("{name}: cannot be read ({})", why.join("; ")),
        }
    }
    for name in &status.undeclared {
        println!("{name}: locked, no longer declared");
    }
}

/// Run `cargo tauten persisted`.
pub fn run(root: &Path, action: Action) -> Result<ExitCode> {
    let Some((now, lock, status)) = load(root)? else {
        println!("no [[workspace.metadata.tauten.persisted]] entries and no {LOCK_FILE}");
        return Ok(ExitCode::SUCCESS);
    };
    match action {
        Action::Status => {
            print_status(&status);
            Ok(if status.is_current() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            })
        }
        Action::Record => {
            let new = persisted::record(&lock, &now).map_err(anyhow::Error::msg)?;
            if new == lock {
                println!("{LOCK_FILE}: nothing new to lock");
            } else {
                write_lock(root, &new)?;
                println!("{LOCK_FILE}: locked the new entries");
            }
            Ok(ExitCode::SUCCESS)
        }
        Action::Accept {
            name,
            disposition,
            reason,
            evidence,
        } => {
            let how = Acceptance {
                name: &name,
                disposition,
                reason: &reason,
                evidence: &evidence,
            };
            let new = persisted::accept(&lock, &now, &how).map_err(anyhow::Error::msg)?;
            write_lock(root, &new)?;
            println!("{LOCK_FILE}: `{name}` recorded as {}", disposition.name());
            Ok(ExitCode::SUCCESS)
        }
    }
}
