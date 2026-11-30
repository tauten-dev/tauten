//! Whether a proof subsumes an arithmetic or indexing finding (P5).
//!
//! In a kernel crate, a function whose claim in `proofs/claims.toml` was
//! proved by the project's proof gate, for the current source, does not
//! need the lints that keep arithmetic and indexing from panicking: the
//! proof shows they never fail. `cargo tauten check` reports such findings
//! as subsumed by the proof instead of as errors. Everything else is
//! reported as before.

use crate::badge::Badge;
use crate::tiers::Tier;

/// What a finding is about, as far as a proof can subsume it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Finding {
    /// TAU-N001: unchecked arithmetic or integer division.
    Arithmetic,
    /// TAU-P003: indexing or slicing that can panic.
    Indexing,
    /// Any other rule.
    Other,
}

/// Whether the finding is subsumed by a proof.
///
/// `tier` is the crate's tier; `listed` whether the enclosing function's
/// claim names the finding's rule under `subsumes`; `proved` whether the
/// recorded gate result for that claim is `proved` with a total no-failure
/// theorem; `fresh` whether the result was recorded for the current source
/// (the fingerprint matches).
#[must_use]
pub const fn subsumes(
    tier: Tier,
    finding: Finding,
    listed: bool,
    proved: bool,
    fresh: bool,
) -> bool {
    let kind = match finding {
        Finding::Arithmetic | Finding::Indexing => true,
        Finding::Other => false,
    };
    let kernel = match tier {
        Tier::Kernel => true,
        Tier::Core | Tier::Edge => false,
    };
    kernel && kind && listed && proved && fresh
}

/// What `check` does with a finding that a proof could subsume.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Standing {
    /// Subsumed by a fresh, proved claim (as [`subsumes`]).
    Subsumed,
    /// Would be subsumed if the claim's record were fresh: the site is an
    /// error only because the proof record is stale (TAU-R003).
    Owed,
    /// Neither: reported as before.
    Open,
}

/// The standing of a finding: [`Standing::Subsumed`] exactly when
/// [`subsumes`] holds; [`Standing::Owed`] when it would hold with a fresh
/// record, and the record is not fresh; [`Standing::Open`] otherwise. A
/// site whose claim is unlisted, unproved or outside a kernel crate is never
/// owed: a stale record is not what keeps it an error.
#[must_use]
pub const fn standing(
    tier: Tier,
    finding: Finding,
    listed: bool,
    proved: bool,
    fresh: bool,
) -> Standing {
    if subsumes(tier, finding, listed, proved, fresh) {
        Standing::Subsumed
    } else if subsumes(tier, finding, listed, proved, true) {
        Standing::Owed
    } else {
        Standing::Open
    }
}

/// What a recorded claim may ground a subsumption on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ground {
    /// Proved with no assumption, with a `total` theorem.
    Unconditional,
    /// Proved under only the assumptions tauten admits for subsumption,
    /// with a `total` theorem over them.
    Assumed,
    /// Nothing.
    None,
}

/// What a recorded claim grounds: `Unconditional` for `(Proved, total)`,
/// `Assumed` for `(ProvedUnder, total, admitted)`, `None` otherwise.
/// `earned` is the claim's badge, judged as if the record were fresh;
/// `total`: the claim names a `total` theorem; `admitted`: every assumption
/// it declares is admitted.
#[must_use]
pub const fn ground(earned: Badge, total: bool, admitted: bool) -> Ground {
    match earned {
        Badge::Proved => {
            if total {
                Ground::Unconditional
            } else {
                Ground::None
            }
        }
        Badge::ProvedUnder => {
            if total && admitted {
                Ground::Assumed
            } else {
                Ground::None
            }
        }
        Badge::ModelProved
        | Badge::Bounded
        | Badge::Tested
        | Badge::Reviewed
        | Badge::Pending
        | Badge::NotEstablished => Ground::None,
    }
}

/// What `check` does with a finding, with the ground kept.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Credit {
    /// Subsumed unconditionally (as [`Standing::Subsumed`]).
    Subsumed,
    /// Subsumed under the admitted assumption: never reported as plain.
    SubsumedUnder,
    /// As [`Standing::Owed`].
    Owed,
    /// As [`Standing::Open`].
    Open,
}

/// The credit of a finding: [`standing`] with `proved` true exactly when
/// `ground` is not `None`, with `Subsumed` split by the ground.
#[must_use]
pub const fn credit(
    tier: Tier,
    finding: Finding,
    listed: bool,
    ground: Ground,
    fresh: bool,
) -> Credit {
    let proved = match ground {
        Ground::Unconditional | Ground::Assumed => true,
        Ground::None => false,
    };
    match standing(tier, finding, listed, proved, fresh) {
        Standing::Subsumed => match ground {
            Ground::Assumed => Credit::SubsumedUnder,
            Ground::Unconditional | Ground::None => Credit::Subsumed,
        },
        Standing::Owed => Credit::Owed,
        Standing::Open => Credit::Open,
    }
}

/// Whether some recorded claim is stale: `fresh` holds one verdict per
/// claim. False for no claims (no record, no finding).
#[must_use]
pub fn any_stale(fresh: &[bool]) -> bool {
    let mut stale = false;
    let mut i: usize = 0;
    while i < fresh.len() {
        if let Some(f) = fresh.get(i) {
            stale = stale || !*f;
        }
        i = i.saturating_add(1);
    }
    stale
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grounds() {
        assert_eq!(ground(Badge::Proved, true, false), Ground::Unconditional);
        assert_eq!(ground(Badge::Proved, false, true), Ground::None);
        assert_eq!(ground(Badge::ProvedUnder, true, true), Ground::Assumed);
        assert_eq!(ground(Badge::ProvedUnder, true, false), Ground::None);
        assert_eq!(ground(Badge::ProvedUnder, false, true), Ground::None);
        assert_eq!(ground(Badge::ModelProved, true, true), Ground::None);
    }

    #[test]
    fn credits_keep_the_ground() {
        let k = Tier::Kernel;
        let a = Finding::Arithmetic;
        assert_eq!(
            credit(k, a, true, Ground::Unconditional, true),
            Credit::Subsumed
        );
        assert_eq!(
            credit(k, a, true, Ground::Assumed, true),
            Credit::SubsumedUnder
        );
        assert_eq!(credit(k, a, true, Ground::Assumed, false), Credit::Owed);
        assert_eq!(credit(k, a, true, Ground::None, false), Credit::Open);
        assert_eq!(
            credit(Tier::Core, a, true, Ground::Assumed, true),
            Credit::Open
        );
    }
}
