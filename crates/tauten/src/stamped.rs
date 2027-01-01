//! Revision-stamped cross-`.await` workflow evidence (`#216`), replacing the
//! unsound `Evidence::redeem()` from v0.x.
//!
//! Instead of letting callers redeem arbitrary `Evidence` against a different
//! subject or stale state, [`StateCell<S>`] encapsulates every `&mut S`
//! transition and automatically advances `S`'s revision via [`Marked`]
//! (`#[derive(tauten::Marked)]`). Any [`Stamped<P>`] captured before an `.await`
//! point can only be committed to the cell that issued it, and only if that
//! cell's current revision still matches `stamped.revision()`. The comparison is
//! the Lean-proved `stamp_verify` of `tauten-pool-kernel` (`#273`).
//!
//! # Which cell is "the same"
//!
//! A cell is the value, wherever it is moved. A clone is another cell: the two
//! can change independently, so each refuses stamps of the other, including
//! stamps issued before the clone. For the same reason, every use of a
//! `const` cell is another cell.
//!
//! A cell takes its identity from a process-wide counter when it issues its
//! first stamp, which is why [`StateCell::new`] can be a `const fn`. The counter
//! would have to pass `u64::MAX` to repeat one.
//!
//! # What a stamp does not detect
//!
//! Within one cell, a stamp is as good as the revision. [`StateCell::mutate`]
//! and [`StateCell::commit`] lend out the whole state, so replacing it with an
//! older copy also brings back the older revision, and a stamp issued since may
//! be accepted again. To restore a state, build a new cell from it:
//! `cell = StateCell::new(saved)`. At revision `u64::MAX` the counter stays
//! there, and stamps no longer become stale.

use std::sync::atomic::{AtomicU64, Ordering};

use tauten_pool_kernel::stamp_verify;

/// Monotonic non-wrapping revision counter for a [`Marked`] state object.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Rev(u64);

impl Rev {
    pub const INITIAL: Self = Self(0);

    #[inline]
    pub const fn raw(self) -> u64 {
        self.0
    }

    /// Advance by `+1` saturating (never wraps back to an earlier revision).
    #[inline]
    pub const fn next(self) -> Self {
        Self(self.0.saturating_add(1))
    }
}

/// Trait implemented via `#[derive(tauten::Marked)]` on state structs carrying
/// a [`Rev`] field.
pub trait Marked {
    fn revision(&self) -> Rev;
    fn bump_revision(&mut self);
}

/// A payload `P` stamped with the issuing [`StateCell`] and its [`Rev`] at the
/// moment it was read or validated (for example, before yielding across
/// `.await`). Stamps are equal if cell, revision and payload are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stamped<P> {
    cell: u64,
    rev: Rev,
    payload: P,
}

impl<P> Stamped<P> {
    #[inline]
    pub const fn revision(&self) -> Rev {
        self.rev
    }

    #[inline]
    pub const fn payload(&self) -> &P {
        &self.payload
    }

    #[inline]
    pub fn into_payload(self) -> P {
        self.payload
    }
}

/// Error returned when a [`Stamped<P>`] is refused: the subject mutated while the
/// workflow was suspended (e.g., across `.await`), or another cell issued the
/// stamp. If the two revisions are equal, it was another cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StaleStamp {
    pub expected: Rev,
    pub actual: Rev,
}

impl std::fmt::Display for StaleStamp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.expected == self.actual {
            return write!(
                f,
                "stamp of another cell: both cells are at rev {}",
                self.actual.raw()
            );
        }
        write!(
            f,
            "stale stamp: captured at rev {}, but state is now at rev {}",
            self.expected.raw(),
            self.actual.raw()
        )
    }
}

impl std::error::Error for StaleStamp {}

/// Identities of cells. 0 is never given out: it stands for "none yet".
static NEXT_CELL: AtomicU64 = AtomicU64::new(1);

/// Owner wrapper that guarantees every `&mut` mutation advances `S::revision()`.
/// A clone is another cell: it refuses stamps of the original, and the original
/// refuses its stamps (see the [module documentation](self)).
#[derive(Debug)]
pub struct StateCell<S: Marked> {
    /// 0 until the cell needs an identity.
    id: AtomicU64,
    inner: S,
}

impl<S: Marked + Clone> Clone for StateCell<S> {
    fn clone(&self) -> Self {
        Self::new(self.inner.clone())
    }
}

impl<S: Marked> StateCell<S> {
    pub const fn new(inner: S) -> Self {
        Self {
            id: AtomicU64::new(0),
            inner,
        }
    }

    /// This cell's identity, taken on first use. `Relaxed` is enough: each value
    /// of `NEXT_CELL` is handed out once, and one exchange on `id` succeeds.
    fn identity(&self) -> u64 {
        let known = self.id.load(Ordering::Relaxed);
        if known != 0 {
            return known;
        }
        let fresh = NEXT_CELL.fetch_add(1, Ordering::Relaxed);
        match self
            .id
            .compare_exchange(0, fresh, Ordering::Relaxed, Ordering::Relaxed)
        {
            Ok(_) => fresh,
            Err(other) => other,
        }
    }

    pub fn read(&self) -> &S {
        &self.inner
    }

    pub fn revision(&self) -> Rev {
        self.inner.revision()
    }

    /// Capture a stamped snapshot/decision tied to the current revision.
    pub fn stamp<P>(&self, f: impl FnOnce(&S) -> P) -> Stamped<P> {
        Stamped {
            cell: self.identity(),
            rev: self.inner.revision(),
            payload: f(&self.inner),
        }
    }

    /// Mutate the inner state, unconditionally advancing its revision so any
    /// previously issued [`Stamped`] values become stale.
    pub fn mutate<R>(&mut self, f: impl FnOnce(&mut S) -> R) -> R {
        let out = f(&mut self.inner);
        self.inner.bump_revision();
        out
    }

    /// Commit a mutation guarded by a [`Stamped<P>`]. Succeeds iff this cell
    /// issued `stamped` and its revision is still the one it was issued at;
    /// advances the revision on success so the stamp cannot be replayed.
    pub fn commit<P, R>(
        &mut self,
        stamped: Stamped<P>,
        f: impl FnOnce(&mut S, P) -> R,
    ) -> Result<R, StaleStamp> {
        let actual = self.inner.revision();
        if !stamp_verify(
            self.identity(),
            actual.raw(),
            stamped.cell,
            stamped.rev.raw(),
        ) {
            return Err(StaleStamp {
                expected: stamped.rev,
                actual,
            });
        }
        let out = f(&mut self.inner, stamped.payload);
        self.inner.bump_revision();
        Ok(out)
    }
}
