//! The reproducer record and replay.
//!
//! A record is a directory: the concrete case (`case.txt`), the property it
//! fails (`property.txt`), the bindings (`bindings.txt`, one `key hex` per
//! line) and the command trace (`trace.txt`). Replay asks
//! `binding::fresh`: against a changed target it is refused unless asked for
//! explicitly, and is then a new observation under both identities that
//! never marks the record reproduced.

use crate::engine::{Adapter, KEY_TARGET, Reproducer, Settings, Target, bindings, run_one};
use crate::{hex, unhex};
use std::fs;
use std::io;
use std::path::Path;
use tauten_check_kernel::binding::{self, Binding};
use tauten_check_kernel::campaign::{self, Case, Shrink};

/// A saved record, as read back.
#[derive(Debug, Clone)]
pub struct Record {
    /// The concrete case.
    pub text: String,
    /// The property it fails.
    pub property: usize,
    /// The bindings it was recorded with.
    pub bindings: Vec<Binding>,
}

/// Save `r` in `dir`.
///
/// # Errors
/// Any failure to write the files.
pub fn save<I>(dir: &Path, property_name: &str, r: &Reproducer<I>) -> io::Result<()> {
    fs::create_dir_all(dir)?;
    fs::write(dir.join("case.txt"), &r.text)?;
    fs::write(
        dir.join("property.txt"),
        format!("{} {property_name}\n", r.property),
    )?;
    let lines: Vec<String> = r
        .bindings
        .iter()
        .map(|b| format!("{} {}", b.key, hex(&b.bytes)))
        .collect();
    fs::write(dir.join("bindings.txt"), lines.join("\n") + "\n")?;
    fs::write(dir.join("trace.txt"), r.trace.join("\n") + "\n")
}

/// Read a record back.
///
/// # Errors
/// A message if a file is missing or malformed.
pub fn load(dir: &Path) -> Result<Record, String> {
    let read = |name: &str| fs::read_to_string(dir.join(name)).map_err(|e| format!("{name}: {e}"));
    let text = read("case.txt")?;
    let property = read("property.txt")?
        .split_whitespace()
        .next()
        .and_then(|p| p.parse().ok())
        .ok_or_else(|| "property.txt: no property".to_string())?;
    let mut list = Vec::new();
    for line in read("bindings.txt")?.lines() {
        let (key, bytes) = line
            .split_once(' ')
            .ok_or_else(|| format!("bindings.txt: {line}"))?;
        list.push(Binding {
            key: key
                .parse()
                .map_err(|e| format!("bindings.txt: {line}: {e}"))?,
            bytes: unhex(bytes).ok_or_else(|| format!("bindings.txt: {line}"))?,
        });
    }
    Ok(Record {
        text,
        property,
        bindings: list,
    })
}

/// What replaying a record showed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Replay {
    /// Refused: the target (or another binding) is not the recorded one.
    Refused {
        /// The recorded target identity.
        recorded: String,
        /// The current target identity.
        current: String,
    },
    /// Same bindings, and the case fails the recorded property again.
    Reproduced,
    /// Same bindings, but the case no longer fails the recorded property.
    NotReproduced,
    /// Same bindings, but the replay hit infrastructure.
    Infrastructure(Case),
    /// A changed-target run asked for explicitly: a new observation under
    /// both identities. The record is not marked reproduced.
    ChangedTarget {
        /// The recorded target identity.
        recorded: String,
        /// The current target identity.
        current: String,
        /// Whether the case still fails the recorded property on the new
        /// target; a fact about the new target, not about the record.
        fails_now: bool,
        /// What the new execution was.
        observed: Case,
    },
}

fn target_identity(list: &[Binding]) -> String {
    list.iter()
        .find(|b| b.key == KEY_TARGET)
        .map_or_else(String::new, |b| {
            String::from_utf8_lossy(&b.bytes).into_owned()
        })
}

/// Replay the record in `dir` against `t`.
///
/// # Errors
/// A message if the record cannot be read or decoded.
pub fn replay<A: Adapter>(
    dir: &Path,
    a: &A,
    t: &Target,
    s: &Settings,
    allow_changed: bool,
) -> Result<Replay, String> {
    let record = load(dir)?;
    let input = a.decode(&record.text)?;
    // The case is bound by its canonical text.
    let current = bindings(a, t, s, &a.encode(&input));
    let fresh = binding::fresh(&record.bindings, &current);
    let recorded_id = target_identity(&record.bindings);
    let current_id = target_identity(&current);
    if !fresh && !allow_changed {
        return Ok(Replay::Refused {
            recorded: recorded_id,
            current: current_id,
        });
    }
    let mut trace = Vec::new();
    let observed = run_one(a, t, s, &input, &mut trace);
    let same = matches!(campaign::keep(record.property, observed), Shrink::Keep);
    if !fresh {
        return Ok(Replay::ChangedTarget {
            recorded: recorded_id,
            current: current_id,
            fails_now: same,
            observed,
        });
    }
    Ok(match (same, observed) {
        (true, _) => Replay::Reproduced,
        (false, Case::Timeout | Case::ToolMissing | Case::Broken) => {
            Replay::Infrastructure(observed)
        }
        (false, _) => Replay::NotReproduced,
    })
}
