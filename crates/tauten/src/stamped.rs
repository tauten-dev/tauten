//! Revision-stamped cross-`.await` workflow evidence (`#216`), replacing the
//! unsound `Evidence::redeem()` from v0.x.
//!
//! Instead of letting callers redeem arbitrary `Evidence` against a different
//! subject or stale state, [`StateCell<S>`] encapsulates every `&mut S`
//! transition and automatically advances `S`'s revision via [`Marked`]
//! (`#[derive(tauten::Marked)]`). Any [`Stamped<P>`] captured before an `.await`
//! point can only be committed if the subject's current revision still matches
//! `stamped.revision()`.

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

/// A payload `P` stamped with the subject's [`Rev`] at the moment it was read
/// or validated (for example, before yielding across `.await`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stamped<P> {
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

/// Error returned when a [`Stamped<P>`] is stale because the subject mutated
/// while the workflow was suspended (e.g., across `.await`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StaleStamp {
    pub expected: Rev,
    pub actual: Rev,
}

impl std::fmt::Display for StaleStamp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "stale stamp: captured at rev {}, but state is now at rev {}",
            self.expected.raw(),
            self.actual.raw()
        )
    }
}

impl std::error::Error for StaleStamp {}

/// Owner wrapper that guarantees every `&mut` mutation advances `S::revision()`.
#[derive(Debug, Clone)]
pub struct StateCell<S: Marked> {
    inner: S,
}

impl<S: Marked> StateCell<S> {
    pub const fn new(inner: S) -> Self {
        Self { inner }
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

    /// Commit a mutation guarded by a [`Stamped<P>`]. Succeeds iff the state's
    /// revision has not changed since `stamped` was created; advances the
    /// revision on success so the stamp cannot be replayed.
    pub fn commit<P, R>(
        &mut self,
        stamped: Stamped<P>,
        f: impl FnOnce(&mut S, P) -> R,
    ) -> Result<R, StaleStamp> {
        let actual = self.inner.revision();
        if stamped.rev != actual {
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
