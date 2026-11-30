//! What a stamped fact is bound to: its subject, its incarnation and its
//! revision.
//!
//! A stamp records a [`Mark`] when a fact is checked. It may be used on a
//! subject only when the subject's mark now is the same, in all three
//! fields: [`verify`] names the first difference, in field order, so the
//! caller can tell a subject it must discard from one it must re-check.
//! [`advance`] is the next revision; it never wraps.
//!
//! Proved: `verify` is `Current` exactly when the three fields are equal, a
//! different subject, incarnation or revision is never `Current`, and a
//! revision produced by `advance` is refused as `Stale` for the stamp that
//! was minted before it. Whether a project's `Marked` implementation gives
//! distinct subjects distinct identities is not proved (see
//! `tauten::origin::Marked`).

/// What a stamp is bound to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Mark {
    /// Which subject.
    pub subject: u64,
    /// Which incarnation of it (it changes when the subject is recreated or
    /// restored).
    pub incarnation: u64,
    /// Its revision within that incarnation.
    pub revision: u64,
}

/// Whether a stamp may be used, and if not, why.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// All three fields are equal.
    Current,
    /// The stamp is about another subject.
    OtherSubject,
    /// The same subject, recreated or restored since.
    OtherIncarnation,
    /// The same incarnation, changed since.
    Stale,
}

/// Whether a stamp minted at `minted` may be used on a subject that is now
/// at `now`. The first difference, in field order, is named.
#[must_use]
pub const fn verify(minted: Mark, now: Mark) -> Verdict {
    if minted.subject != now.subject {
        Verdict::OtherSubject
    } else if minted.incarnation != now.incarnation {
        Verdict::OtherIncarnation
    } else if minted.revision != now.revision {
        Verdict::Stale
    } else {
        Verdict::Current
    }
}

/// The next revision; `None` when the counter is exhausted (the subject
/// then begins a new incarnation). Never wraps.
#[must_use]
pub const fn advance(revision: u64) -> Option<u64> {
    revision.checked_add(1)
}
