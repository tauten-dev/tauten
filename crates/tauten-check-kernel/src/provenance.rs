//! Whether a proof record meets the level a release step requires.
//!
//! A record says at which level it was produced ([`Recorded`]) and, for
//! every mutant result, whether the run observed it or carried it from an
//! earlier one ([`Source`]). [`meets`] decides whether that is enough for a
//! [`Level`]: full needs a full-level record whose every result was
//! observed; ship needs a record of either level with no result of unknown
//! origin. A record written before provenance existed reads as `Unknown`
//! and never meets anything.
//!
//! Proved: `meets Full` holds exactly when the record is `Full` and every
//! source is `Observed`; `meets Ship` holds exactly when the record is not
//! `Unknown` and no source is `Unknown`; an unknown level never meets a
//! level; a carried result never meets full; full implies ship.
//!
//! Not proved: that the recorded level and sources are true (the writer is
//! tested, not proved), or how a record is read from disk.

/// The level a release step requires.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Level {
    /// Every mutant result was observed by the recording run.
    Full,
    /// Results may have been carried from earlier runs.
    Ship,
}

/// The level a record says it was produced at.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Recorded {
    /// A full-level run.
    Full,
    /// A ship-level run.
    Ship,
    /// The record does not say.
    Unknown,
}

/// Where one mutant result in the record came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    /// The recording run observed it.
    Observed,
    /// It was carried from an earlier run.
    Carried,
    /// The record does not say.
    Unknown,
}

/// Whether every source is `Observed`.
#[must_use]
pub fn all_observed(sources: &[Source]) -> bool {
    let mut found = true;
    let mut i: usize = 0;
    while i < sources.len() {
        if let Some(s) = sources.get(i) {
            found = found
                && match s {
                    Source::Observed => true,
                    Source::Carried | Source::Unknown => false,
                };
        }
        i = i.saturating_add(1);
    }
    found
}

/// Whether no source is `Unknown`.
#[must_use]
pub fn none_unknown(sources: &[Source]) -> bool {
    let mut found = true;
    let mut i: usize = 0;
    while i < sources.len() {
        if let Some(s) = sources.get(i) {
            found = found
                && match s {
                    Source::Observed | Source::Carried => true,
                    Source::Unknown => false,
                };
        }
        i = i.saturating_add(1);
    }
    found
}

/// Whether a record produced at `recorded`, with results from `sources`,
/// meets the level `required`.
#[must_use]
pub fn meets(required: Level, recorded: Recorded, sources: &[Source]) -> bool {
    match required {
        Level::Full => match recorded {
            Recorded::Full => all_observed(sources),
            Recorded::Ship | Recorded::Unknown => false,
        },
        Level::Ship => match recorded {
            Recorded::Full | Recorded::Ship => none_unknown(sources),
            Recorded::Unknown => false,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_needs_full_and_observed() {
        assert!(meets(Level::Full, Recorded::Full, &[Source::Observed]));
        assert!(meets(Level::Full, Recorded::Full, &[]));
        assert!(!meets(
            Level::Full,
            Recorded::Full,
            &[Source::Observed, Source::Carried]
        ));
        assert!(!meets(Level::Full, Recorded::Ship, &[Source::Observed]));
        assert!(!meets(Level::Full, Recorded::Unknown, &[]));
    }

    #[test]
    fn ship_needs_known_origin() {
        assert!(meets(Level::Ship, Recorded::Ship, &[Source::Carried]));
        assert!(meets(Level::Ship, Recorded::Full, &[Source::Observed]));
        assert!(!meets(Level::Ship, Recorded::Ship, &[Source::Unknown]));
        assert!(!meets(Level::Ship, Recorded::Unknown, &[]));
    }
}
