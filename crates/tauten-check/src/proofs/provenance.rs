//! How a proof record was made (format version 3; RFC
//! 2026-11-30-record-provenance-and-ship-bindings, #85).
//!
//! A record says which `cargo-tauten` wrote it ([`Tool`]), at which level,
//! and for every mutant result whether the run observed it or carried it
//! from an earlier one. This module reads those fields into the kernel's
//! terms and asks the proved [`provenance::meets`] and
//! [`control::admit`](kernel_control::admit); it decides nothing itself.
//! The writer (`cargo-tauten`) is tested, not proved.

use serde::{Deserialize, Serialize};
use tauten_check_kernel::control as kernel_control;
pub use tauten_check_kernel::provenance::Level;
use tauten_check_kernel::provenance::{self, Recorded, Source};

use super::{MutantResult, Record};

/// The `level` of a full run.
pub const FULL: &str = "full";
/// The `level` of a ship run.
pub const SHIP: &str = "ship";
/// A result the recording run observed.
pub const OBSERVED: &str = "observed";
/// A result carried from an earlier run.
pub const CARRIED: &str = "carried";

/// The tool that wrote a record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Tool {
    /// Always `cargo-tauten`.
    pub name: String,
    /// Its version.
    pub version: String,
    /// The commit it was built from, when built from a checkout.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub revision: Option<String>,
}

/// Whether a record carries any provenance field.
#[must_use]
pub fn carries(record: &Record) -> bool {
    record.tool.is_some()
        || record.level.is_some()
        || record.claims.iter().any(|c| {
            c.mutant_results
                .iter()
                .any(|m| m.source.is_some() || m.observed_at.is_some())
        })
}

/// The level a record says it was produced at; absent or unrecognised is
/// unknown, so a version 1 or 2 record never meets a level.
#[must_use]
pub fn recorded_level(record: &Record) -> Recorded {
    match record.level.as_deref() {
        Some(FULL) => Recorded::Full,
        Some(SHIP) => Recorded::Ship,
        _ => Recorded::Unknown,
    }
}

/// Where one result came from; absent or unrecognised is unknown.
#[must_use]
pub fn source_of(result: &MutantResult) -> Source {
    match result.source.as_deref() {
        Some(OBSERVED) => Source::Observed,
        Some(CARRIED) => Source::Carried,
        _ => Source::Unknown,
    }
}

/// Every mutant result of the record, as sources.
#[must_use]
pub fn sources(record: &Record) -> Vec<Source> {
    record
        .claims
        .iter()
        .flat_map(|c| c.mutant_results.iter().map(source_of))
        .collect()
}

/// Whether the record meets `required`, decided by the proved
/// [`provenance::meets`].
#[must_use]
pub fn meets(required: Level, record: &Record) -> bool {
    provenance::meets(required, recorded_level(record), &sources(record))
}

/// Why a record does not meet `required`, for the report: the first result
/// that disqualifies it, or the level.
#[must_use]
pub fn shortfall(required: Level, record: &Record) -> String {
    if meets(required, record) {
        return String::new();
    }
    let level = recorded_level(record);
    if level == Recorded::Unknown {
        return "the record does not say at which level it was made (written before format version 3)"
            .to_owned();
    }
    let bad = |s: Source| match required {
        Level::Full => s != Source::Observed,
        Level::Ship => s == Source::Unknown,
    };
    let offending: Vec<&MutantResult> = record
        .claims
        .iter()
        .flat_map(|c| c.mutant_results.iter())
        .filter(|m| bad(source_of(m)))
        .collect();
    if let Some(first) = offending.first() {
        let kind = match source_of(first) {
            Source::Carried => "carried",
            Source::Unknown | Source::Observed => "of unknown origin",
        };
        let at = first
            .observed_at
            .as_deref()
            .map_or(String::new(), |c| format!(", observed at {}", short(c)));
        return format!(
            "{} mutant result(s) {kind} (first: {}{at})",
            offending.len(),
            first.mutant
        );
    }
    "the record was made at ship level".to_owned()
}

/// The first eight characters of a commit.
#[must_use]
pub fn short(commit: &str) -> &str {
    commit.get(..8).unwrap_or(commit)
}

/// One control of the record check, observed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Control {
    /// What was checked, for the report.
    pub name: &'static str,
    /// Whether it passed.
    pub passed: bool,
}

/// Whether the record check passed: every observed control is a required
/// `Pass` control, decided by the proved [`kernel_control::admit`]. An
/// empty list never passes.
#[must_use]
pub fn admitted(controls: &[Control]) -> bool {
    use kernel_control::{Control as K, Expect, Observation, Seen};
    let required: Vec<K> = (0..controls.len())
        .map(|id| K {
            id,
            expect: Expect::Pass,
        })
        .collect();
    let observed: Vec<Observation> = controls
        .iter()
        .enumerate()
        .map(|(id, c)| Observation {
            id,
            seen: if c.passed {
                Seen::Pass
            } else {
                Seen::FailOther
            },
        })
        .collect();
    kernel_control::admit(&required, &observed)
}
