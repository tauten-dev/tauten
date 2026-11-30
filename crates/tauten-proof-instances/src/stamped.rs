//! A stamped kernel action (A5): `bump` acts on a [`Counter`] only when the
//! stamp it is given is bound to this counter, this incarnation of it and
//! its current revision. Proved in `proofs/Tauten/Stamped.lean`: a stamp
//! about another counter or incarnation, or a stale one, is refused and
//! leaves the counter unchanged; at the last revision the action returns an
//! error and changes nothing.

use tauten::evidence;
use tauten::origin::{Mark, Marked, Refused, Stamped, advance};

/// A bounded counter whose every change advances `revision`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Counter {
    /// The count.
    pub value: u64,
    /// The count may not reach this.
    pub limit: u64,
    /// Which counter this is.
    pub id: u64,
    /// Changes when the counter is recreated or restored.
    pub incarnation: u64,
    /// Advances with every update.
    pub revision: u64,
}

impl Marked for Counter {
    fn mark(&self) -> Mark {
        Mark {
            subject: self.id,
            incarnation: self.incarnation,
            revision: self.revision,
        }
    }
}

/// The counter is below its limit.
#[evidence(subject = Counter, stamped)]
pub struct BelowLimit {
    value: u64,
}

/// Check now; act later with the stamp.
#[must_use]
pub fn check(counter: &Counter) -> Option<Stamped<BelowLimit>> {
    if counter.value < counter.limit {
        Some(BelowLimit::mint_stamped(counter, counter.value))
    } else {
        None
    }
}

/// Why `bump` did nothing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BumpError {
    /// The stamp is not about this counter as it is now.
    Refused(Refused),
    /// The revision counter is exhausted; the counter needs a new
    /// incarnation.
    Exhausted,
}

/// Count one, if the stamp is bound to this counter, this incarnation and
/// its current revision.
///
/// # Errors
/// [`BumpError::Refused`] when the stamp is about another counter or
/// incarnation, or the counter changed since the check;
/// [`BumpError::Exhausted`] at the last revision. The counter is then left
/// as it was.
pub fn bump(counter: &mut Counter, stamp: Stamped<BelowLimit>) -> Result<(), BumpError> {
    let fact = match stamp.verify(counter) {
        Ok(evidence) => evidence.redeem(),
        Err(refused) => return Err(BumpError::Refused(refused)),
    };
    match advance(counter.revision) {
        Some(next) => {
            counter.value = fact.value().saturating_add(1);
            counter.revision = next;
            Ok(())
        }
        None => Err(BumpError::Exhausted),
    }
}
