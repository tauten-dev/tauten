//! Revision-stamped cross-`.await` workflow evidence (`#216`), replacing the
//! unsound `Evidence::redeem()` from v0.x.
//!
//! Instead of letting callers redeem arbitrary `Evidence` against a different
//! subject or stale state, [`StateCell<S>`] encapsulates every `&mut S`
//! transition and automatically advances `S`'s revision via [`Marked`]
//! (`#[derive(tauten::Marked)]`). Any [`Stamped<P>`] captured before an `.await`
//! point can only be committed to the cell that issued it, and only if nothing
//! had mutable access to that cell's state since. The comparison is the
//! Lean-proved `stamp_verify` of `tauten-pool-kernel` (`#273`).
//!
//! # Which cell is "the same"
//!
//! A cell is the value, wherever it is moved. A clone is another cell: the two
//! can change independently, so each refuses stamps of the other, including
//! stamps issued before the clone. For the same reason, every use of a
//! `const` cell is another cell.
//!
//! # What makes a stamp stale
//!
//! Every [`StateCell::mutate`] and every accepted [`StateCell::commit`], from the
//! moment the state is lent out. What the closure then does makes no difference
//! (`#335`): it may put back an older state, build one from [`Rev::INITIAL`], swap
//! in the state of another cell, or unwind half way. Nor does it matter whether
//! the revision can still grow. A refused `commit` changes nothing.
//!
//! This is because a cell has an identity of its own only from one change to the
//! next. It takes an unused one from a process-wide counter when it issues its
//! first stamp, and gives it up before the state is lent out. The counter would
//! have to pass `u64::MAX` to repeat one.
//!
//! Not noticed: a change through a shared reference, if the state contains a
//! `Cell`, a lock or an atomic.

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
/// `.await`). Stamps are equal if they are of the same cell, with no change in
/// between, and the payloads are equal.
#[derive(Clone, PartialEq, Eq)]
pub struct Stamped<P> {
    /// [`StateCell::identity`] when the stamp was issued.
    cell: u64,
    rev: Rev,
    payload: P,
}

/// Leaves the identity out: it depends on what else the process did before.
impl<P: std::fmt::Debug> std::fmt::Debug for Stamped<P> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Stamped")
            .field("rev", &self.rev)
            .field("payload", &self.payload)
            .finish_non_exhaustive()
    }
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
/// stamp. If the two revisions are equal, it was another cell, or this one before
/// its state was replaced or a change unwound.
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
                "stamp refused at the same rev {}: another cell issued it, or this one \
                 before its state was replaced or a change unwound",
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

/// Identities of cells. 0 is never given out: it stands for "none".
static NEXT_CELL: AtomicU64 = AtomicU64::new(1);

/// Owner wrapper that guarantees every `&mut` mutation advances `S::revision()`.
/// A clone is another cell: it refuses stamps of the original, and the original
/// refuses its stamps (see the [module documentation](self)).
pub struct StateCell<S: Marked> {
    /// 0 until the cell needs an identity, and again after every change.
    id: AtomicU64,
    inner: S,
}

/// Leaves the identity out: it depends on what else the process did before.
impl<S: Marked + std::fmt::Debug> std::fmt::Debug for StateCell<S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StateCell")
            .field("inner", &self.inner)
            .finish_non_exhaustive()
    }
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

    /// This cell's identity until its next change, taken on first use. `Relaxed`
    /// is enough: each value of `NEXT_CELL` is handed out once, and one exchange
    /// on `id` succeeds.
    fn identity(&self) -> u64 {
        let known = self.id.load(Ordering::Relaxed);
        if known != 0 {
            return known;
        }
        self.adopt(NEXT_CELL.fetch_add(1, Ordering::Relaxed))
    }

    /// Take the identity `fresh`, unless another thread was first: then its choice
    /// stands. Returns the cell's identity.
    fn adopt(&self, fresh: u64) -> u64 {
        match self
            .id
            .compare_exchange(0, fresh, Ordering::Relaxed, Ordering::Relaxed)
        {
            Ok(_) => fresh,
            Err(other) => other,
        }
    }

    /// Lend the state out for a change. Every stamp issued so far is refused from
    /// here on, also if `f` unwinds or leaves an older revision behind.
    fn change<R>(&mut self, f: impl FnOnce(&mut S) -> R) -> R {
        *self.id.get_mut() = 0;
        let out = f(&mut self.inner);
        self.inner.bump_revision();
        out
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

    /// Mutate the inner state and advance its revision. Any previously issued
    /// [`Stamped`] values are stale, whatever `f` does.
    pub fn mutate<R>(&mut self, f: impl FnOnce(&mut S) -> R) -> R {
        self.change(f)
    }

    /// Commit a mutation guarded by a [`Stamped<P>`]. Succeeds iff this cell
    /// issued `stamped` and has not changed since. An accepted stamp cannot be
    /// replayed, even if `f` unwinds.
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
        Ok(self.change(|s| f(s, stamped.payload)))
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;
    use std::sync::Barrier;

    use super::*;

    #[derive(Debug, Clone)]
    struct State(Rev);

    impl Marked for State {
        fn revision(&self) -> Rev {
            self.0
        }
        fn bump_revision(&mut self) {
            self.0 = self.0.next();
        }
    }

    const NEW: State = State(Rev::INITIAL);

    /// The hypothesis `distinct` of the theorem `stamp_only_issuer`, across threads.
    #[test]
    fn threads_that_make_cells_get_distinct_identities() {
        const THREADS: usize = 16;
        const CELLS: usize = 20_000;
        let barrier = Barrier::new(THREADS);
        let ids: Vec<u64> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..THREADS)
                .map(|_| {
                    s.spawn(|| {
                        barrier.wait();
                        (0..CELLS)
                            .map(|_| StateCell::new(NEW).stamp(|_| ()).cell)
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect()
        });
        assert!(!ids.contains(&0), "0 stands for no identity");
        assert_eq!(
            ids.iter().collect::<HashSet<_>>().len(),
            THREADS * CELLS,
            "two cells with one identity"
        );
    }

    /// Identities use all 64 bits. Moving the counter on is harmless to the other
    /// tests: it only skips values.
    #[test]
    fn an_identity_is_64_bits_wide() {
        NEXT_CELL.fetch_max(1 << 63, Ordering::Relaxed);
        let (a, b) = (StateCell::new(NEW), StateCell::new(NEW));
        let (a, b) = (a.stamp(|_| ()).cell, b.stamp(|_| ()).cell);
        assert!(a >= 1 << 63 && b >= 1 << 63, "{a:#x} {b:#x}");
        assert_ne!(a, b);
    }

    /// Two threads that both saw a cell without identity, in a fixed order.
    #[test]
    fn the_first_identity_a_cell_takes_stands() {
        let cell = StateCell::new(NEW);
        let (first, second) = (cell.adopt(5), cell.adopt(6));
        assert_eq!((first, second, cell.stamp(|_| ()).cell), (5, 5, 5));
    }

    #[test]
    fn threads_that_stamp_a_new_cell_agree_on_its_identity() {
        const THREADS: usize = 8;
        let cells: Vec<_> = (0..500).map(|_| StateCell::new(NEW)).collect();
        let barrier = Barrier::new(THREADS);
        let stamp_all = || {
            let stamp = |c: &StateCell<State>| {
                barrier.wait();
                c.stamp(|_| ()).cell
            };
            cells.iter().map(stamp).collect::<Vec<_>>()
        };
        let seen: Vec<_> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..THREADS).map(|_| s.spawn(stamp_all)).collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert!(seen.iter().all(|ids| *ids == seen[0]));
    }

    /// At the last revision the number stays, and stamps still become stale.
    #[test]
    fn a_change_at_the_last_revision_makes_stamps_stale() {
        let last = Rev(u64::MAX);
        let mut cell = StateCell::new(State(last));
        let (first, second) = (cell.stamp(|_| ()), cell.stamp(|_| ()));
        assert!(cell.commit(first, |_, ()| ()).is_ok());
        assert_eq!(cell.revision(), last);
        assert!(cell.commit(second, |_, ()| ()).is_err());

        let stamp = cell.stamp(|_| ());
        cell.mutate(|_| ());
        assert!(cell.commit(stamp, |_, ()| ()).is_err());
    }
}
