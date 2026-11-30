//! What a campaign of generated cases showed. Experimental.
//!
//! The playground runner (`playground/scenarios`) executes generated cases
//! against a real program and reads each into a [`Case`]. [`seen`] folds a
//! campaign's cases into the [`Seen`] that one control
//! ([`crate::control`]) is judged by; [`keep`] decides whether a shrink
//! candidate replaces the current reproducer; [`calibrated`] says whether
//! the required set has a negative control at all.
//!
//! Proved: a campaign passes exactly when some case passed and every case
//! passed or was rejected, so an empty or all-rejected campaign never
//! passes; it names a failure exactly when some case failed the property
//! and every case passed, was rejected or failed that property; a timeout,
//! a missing tool or a broken case decides neither. A shrink candidate is
//! kept exactly when it fails the same property, and infrastructure aborts
//! the traversal. A required set is calibrated exactly when some control
//! expects a failure.
//!
//! Not proved: how a process result becomes a [`Case`], or whether the
//! oracle states the right law.

use crate::control::{Control, Expect, Seen};

/// What one executed case showed. `Fail` carries the interned property.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Case {
    /// The oracle accepted the case.
    Pass,
    /// The case was invalid and was not run to a verdict.
    Reject,
    /// The oracle named a failed property.
    Fail(usize),
    /// A deadline was hit.
    Timeout,
    /// A tool the case needs was not available.
    ToolMissing,
    /// Setup, cleanup, the record or the runner failed.
    Broken,
}

/// What to do with a shrink candidate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shrink {
    /// It replaces the current reproducer.
    Keep,
    /// It is dropped; the traversal goes on.
    Discard,
    /// The traversal stops: the infrastructure failed.
    Abort,
}

/// Whether some case timed out.
#[must_use]
pub fn has_timeout(cases: &[Case]) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < cases.len() {
        if let Some(c) = cases.get(i) {
            found = found
                || match c {
                    Case::Timeout => true,
                    Case::Pass
                    | Case::Reject
                    | Case::Fail(_)
                    | Case::ToolMissing
                    | Case::Broken => false,
                };
        }
        i = i.saturating_add(1);
    }
    found
}

/// Whether some case lacked a tool.
#[must_use]
pub fn has_missing(cases: &[Case]) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < cases.len() {
        if let Some(c) = cases.get(i) {
            found = found
                || match c {
                    Case::ToolMissing => true,
                    Case::Pass | Case::Reject | Case::Fail(_) | Case::Timeout | Case::Broken => {
                        false
                    }
                };
        }
        i = i.saturating_add(1);
    }
    found
}

/// Whether some case was broken or failed a property other than `property`.
#[must_use]
pub fn has_other(cases: &[Case], property: usize) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < cases.len() {
        if let Some(c) = cases.get(i) {
            found = found
                || match c {
                    Case::Broken => true,
                    Case::Fail(q) => *q != property,
                    Case::Pass | Case::Reject | Case::Timeout | Case::ToolMissing => false,
                };
        }
        i = i.saturating_add(1);
    }
    found
}

/// Whether some case failed `property`.
#[must_use]
pub fn has_named(cases: &[Case], property: usize) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < cases.len() {
        if let Some(c) = cases.get(i) {
            found = found
                || match c {
                    Case::Fail(q) => *q == property,
                    Case::Pass
                    | Case::Reject
                    | Case::Timeout
                    | Case::ToolMissing
                    | Case::Broken => false,
                };
        }
        i = i.saturating_add(1);
    }
    found
}

/// Whether some case passed.
#[must_use]
pub fn has_pass(cases: &[Case]) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < cases.len() {
        if let Some(c) = cases.get(i) {
            found = found
                || match c {
                    Case::Pass => true,
                    Case::Reject
                    | Case::Fail(_)
                    | Case::Timeout
                    | Case::ToolMissing
                    | Case::Broken => false,
                };
        }
        i = i.saturating_add(1);
    }
    found
}

/// One campaign's cases, folded into what its control saw. First match
/// wins: a timeout, a missing tool, a broken case or another property's
/// failure, a failure of `property`, no passing case, otherwise a pass.
#[must_use]
pub fn seen(cases: &[Case], property: usize) -> Seen {
    if has_timeout(cases) {
        Seen::Timeout
    } else if has_missing(cases) {
        Seen::ToolMissing
    } else if has_other(cases, property) {
        Seen::FailOther
    } else if has_named(cases, property) {
        Seen::FailNamed
    } else if has_pass(cases) {
        Seen::Pass
    } else {
        Seen::Empty
    }
}

/// Whether a shrink candidate replaces the current reproducer: only a
/// candidate that fails the same property does.
#[must_use]
pub const fn keep(property: usize, candidate: Case) -> Shrink {
    match candidate {
        Case::Fail(q) => {
            if q == property {
                Shrink::Keep
            } else {
                Shrink::Discard
            }
        }
        Case::Pass | Case::Reject => Shrink::Discard,
        Case::Timeout | Case::ToolMissing | Case::Broken => Shrink::Abort,
    }
}

/// Whether the required set has a negative control at all.
#[must_use]
pub fn calibrated(required: &[Control]) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < required.len() {
        if let Some(c) = required.get(i) {
            found = found
                || match c.expect {
                    Expect::Fail => true,
                    Expect::Pass => false,
                };
        }
        i = i.saturating_add(1);
    }
    found
}
