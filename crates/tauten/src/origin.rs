//! Evidence: the result of a check, tied to the state it checked.
//!
//! "Check, then act" goes wrong when the state changes between the check and
//! the action. Here a check returns [`Evidence`], which borrows the state it
//! examined. While the evidence is alive the state cannot be mutated, so the
//! action that consumes it acts on exactly what was checked.
//!
//! Declare the fact as an `#[evidence(subject = State)]` struct. Only the
//! module that declares it can create one (with the generated `mint`), so
//! code elsewhere cannot fake it:
//!
//! ```
//! use tauten::evidence;
//! use tauten::origin::Evidence;
//!
//! pub struct Table { slots: Vec<u64> }
//!
//! /// Slot `slot` exists and holds a value at or after `now`.
//! #[evidence(subject = Table)]
//! pub struct Unexpired { slot: usize, now: u64 }
//!
//! impl Table {
//!     pub fn check_unexpired(&self, slot: usize, now: u64) -> Option<Evidence<'_, Unexpired>> {
//!         let expires = *self.slots.get(slot)?;
//!         (expires >= now).then(|| Unexpired::mint(self, slot, now))
//!     }
//!
//!     pub fn renew(&mut self, fact: Unexpired, until: u64) {
//!         if let Some(s) = self.slots.get_mut(*fact.slot()) { *s = until; }
//!     }
//! }
//!
//! fn main() {
//!     let mut table = Table { slots: vec![10] };
//!     let ev = table.check_unexpired(0, 5).expect("unexpired");
//!     table.renew(ev.redeem(), 20); // pass the evidence straight in
//!     assert_eq!(table.slots[0], 20);
//! }
//! ```
//!
//! Changing the state while evidence about it is alive does not compile,
//! and neither does building the fact outside its module (both are
//! compile-fail tests in `tests/ui`).
//!
//! Declare evidence at module level: the generated module refers to the
//! subject type through `super::*`, so a fact declared inside a function
//! body cannot name types local to that body.
//!
//! The guarantee lasts until [`Evidence::redeem`]: the redeemed fact no
//! longer borrows the state. Redeem in argument position, directly into the
//! call that acts on it.
//!
//! # Three carriers, by how far the fact travels
//!
//! | Carrier | Declared with | Holds | Guarantee |
//! |---|---|---|---|
//! | [`Evidence`] | `#[evidence(subject = T)]` | `&T` | compiler-enforced until `redeem` |
//! | [`Permit`] | `#[evidence(subject = T, exclusive)]` | `&mut T` | compiler-enforced: check and act are one chained call ([`Permit::act`]) |
//! | [`Stamped`] | `#[evidence(subject = T, stamped)]`, `T: Marked` | the [`Mark`]: subject, incarnation, revision | runtime-checked: [`Stamped::verify`] returns [`Refused`] unless all three are equal; the comparison is proved for any marks (`stamp::verify`), and the example kernel action's claims in `proofs/Tauten/Stamped.lean`; only as good as the subject's [`Marked`] implementation |
//! | `#[derive(Bindings)]` | on a struct of recorded values | the values | generated comparison of every field (`diff`, `revalidate` into `Evidence<'_, Fresh<T>>`); tested, not proved |
//!
//! Hand-written tokens in the surveyed projects (docs/PATTERNS.md) take one
//! of three shapes, each a carrier here:
//! * an index or handle bound to the structure it was checked against
//!   (a bound output index): `Evidence` over the structure;
//! * a permission to mutate that must not outlive the check (a mutation
//!   permit on a published run): `Permit`;
//! * a check recorded now and acted on later or elsewhere (a capture, a
//!   ledger entry): `Stamped`, or `Bindings` when the recorded values
//!   themselves are compared.

use core::fmt;

/// A fact about some state, declared with `#[evidence(subject = State)]`.
pub trait Proposition {
    /// The type of state the fact is about.
    type Subject: ?Sized;
}

/// A checked fact `P`, borrowing the state it was checked against. No
/// `Clone`, no `Copy`: one check, one use.
#[must_use = "evidence is the result of a check; pass it to the action it guards"]
pub struct Evidence<'s, P: Proposition> {
    subject: &'s P::Subject,
    fact: P,
}

impl<'s, P: Proposition> Evidence<'s, P> {
    /// Used by the `mint` function that `#[evidence]` generates; call that
    /// instead.
    #[doc(hidden)]
    pub const fn __mint(fact: P, subject: &'s P::Subject) -> Self {
        Self { subject, fact }
    }

    /// The state the fact was checked against.
    #[must_use]
    pub const fn subject(&self) -> &'s P::Subject {
        self.subject
    }

    /// The fact, by reference.
    #[must_use]
    pub const fn fact(&self) -> &P {
        &self.fact
    }

    /// Give up the borrow and take the fact, to pass it to the action it
    /// guards. Do this in argument position.
    #[must_use]
    pub fn redeem(self) -> P {
        self.fact
    }
}

impl<P: Proposition + fmt::Debug> fmt::Debug for Evidence<'_, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Evidence").field(&self.fact).finish()
    }
}

/// An exclusive check: the fact together with the only mutable borrow of
/// its subject, so nothing can change the subject between the check and
/// the action, and the action is one chained call:
///
/// ```
/// use tauten::evidence;
/// use tauten::origin::Permit;
///
/// pub struct Table { slots: Vec<u64> }
///
/// /// Slot `slot` exists.
/// #[evidence(subject = Table, exclusive)]
/// pub struct Present { slot: usize }
///
/// impl Table {
///     pub fn check_mut(&mut self, slot: usize) -> Option<Permit<'_, Present>> {
///         (slot < self.slots.len()).then(|| Present::mint_exclusive(self, slot))
///     }
/// }
///
/// fn main() {
///     let mut table = Table { slots: vec![7] };
///     let cleared = table
///         .check_mut(0)
///         .map(|permit| permit.act(|t, fact| t.slots.get_mut(*fact.slot()).map(|s| *s = 0)));
///     assert_eq!(cleared, Some(Some(())));
///     assert_eq!(table.slots[0], 0);
/// }
/// ```
///
/// Compiler-enforced: a permit holds `&mut` to its subject, cannot be
/// cloned, and only the declaring module can mint one.
#[must_use = "a permit is the result of a check; act on it"]
pub struct Permit<'s, P: Proposition> {
    subject: &'s mut P::Subject,
    fact: P,
}

impl<'s, P: Proposition> Permit<'s, P> {
    /// Build a permit. Used by the code `#[evidence(.., exclusive)]`
    /// generates; the fact itself can only be built in its declaring
    /// module.
    #[doc(hidden)]
    pub const fn __mint(fact: P, subject: &'s mut P::Subject) -> Self {
        Self { subject, fact }
    }

    /// The fact.
    #[must_use]
    pub const fn fact(&self) -> &P {
        &self.fact
    }

    /// Read the subject.
    #[must_use]
    pub fn subject(&self) -> &P::Subject {
        self.subject
    }

    /// Act on the checked subject: the check and the action are one chain,
    /// with no window between them.
    pub fn act<R>(self, action: impl FnOnce(&mut P::Subject, P) -> R) -> R {
        action(self.subject, self.fact)
    }
}

impl<P: Proposition + fmt::Debug> fmt::Debug for Permit<'_, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Permit").field(&self.fact).finish()
    }
}

use tauten_check_kernel::stamp::{self, Verdict};
pub use tauten_check_kernel::stamp::{Mark, advance};

/// A subject that can say what a stamp about it is bound to: [`Mark`],
/// which subject, which incarnation of it and which revision.
///
/// The comparison is proved (`tauten_check_kernel::stamp::verify`); that an
/// implementation of this trait is right is not, and is the producer
/// contract:
///
/// 1. Two subjects that the same stamp could be presented to have different
///    `subject` values. Where the identity comes from is the project's
///    choice: a key the subject already has, a number handed out by
///    whatever owns the subjects, or a constant for a singleton.
/// 2. A subject that is recreated, restored from a snapshot, or cloned into
///    a copy that can change on its own, takes a new `incarnation` (or a
///    new `subject`). A `Clone` that keeps the mark is correct only while
///    the two copies cannot diverge.
/// 3. `revision` changes with every change to state a fact may depend on,
///    and never returns to an earlier value within one incarnation. Use
///    [`advance`]; when it returns `None`, begin a new incarnation.
///
/// Moving a subject does not change its mark. Nothing here says anything
/// about concurrent access from outside the process: a mark compares values
/// the program holds.
///
/// A subject that implements only the old `Versioned` trait (removed in
/// 0.4.0) does not compile against [`Stamped::verify`] (the trybuild case
/// `tests/ui/stamped_unmarked.rs`).
pub trait Marked {
    /// What a stamp minted now is bound to.
    fn mark(&self) -> Mark;
}

/// Why a stamped fact may not be used on a subject: the first difference
/// between its mark when the fact was checked and the subject's mark now.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refused {
    /// The stamp is about another subject: discard it.
    OtherSubject,
    /// The same subject, recreated or restored since: discard it.
    OtherIncarnation,
    /// The same incarnation, changed since: re-check.
    Stale,
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::OtherSubject => "the fact was checked about another subject",
            Self::OtherIncarnation => {
                "the subject was recreated or restored since the fact was checked"
            }
            Self::Stale => "the subject changed since the fact was checked",
        })
    }
}

impl core::error::Error for Refused {}

/// A fact recorded with the [`Mark`] of its subject, so it can travel
/// without borrowing (across an `await`, into a queue): before acting,
/// [`Stamped::verify`] compares the mark with the subject's now and returns
/// [`Refused`] unless the subject, its incarnation and its revision are all
/// the same.
///
/// Runtime-checked: the comparison (`tauten_check_kernel::stamp::verify`)
/// is proved for any marks; the label is only as good as the subject's
/// [`Marked`] implementation and its producer contract.
#[must_use = "a stamped fact must be verified before it is used"]
pub struct Stamped<P: Proposition> {
    fact: P,
    mark: Mark,
}

impl<P: Proposition> Stamped<P> {
    /// Build a stamped fact. Used by the code `#[evidence(.., stamped)]`
    /// generates.
    #[doc(hidden)]
    pub const fn __mint(fact: P, mark: Mark) -> Self {
        Self { fact, mark }
    }

    /// The mark the fact was checked at.
    #[must_use]
    pub const fn mark(&self) -> Mark {
        self.mark
    }
}

impl<P> Stamped<P>
where
    P: Proposition,
    P::Subject: Marked,
{
    /// The fact as [`Evidence`] about `subject` now, if `subject` has the
    /// subject, incarnation and revision the fact was checked at.
    ///
    /// # Errors
    /// [`Refused`], naming the first difference: the subject, the
    /// incarnation or the revision.
    pub fn verify(self, subject: &P::Subject) -> Result<Evidence<'_, P>, Refused> {
        match stamp::verify(self.mark, subject.mark()) {
            Verdict::Current => Ok(Evidence::__mint(self.fact, subject)),
            Verdict::OtherSubject => Err(Refused::OtherSubject),
            Verdict::OtherIncarnation => Err(Refused::OtherIncarnation),
            Verdict::Stale => Err(Refused::Stale),
        }
    }
}

impl<P: Proposition + fmt::Debug> fmt::Debug for Stamped<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Stamped")
            .field("fact", &self.fact)
            .field("mark", &self.mark)
            .finish()
    }
}

/// The fact that a value equals the current one in every field: what
/// `#[derive(Bindings)]`'s `revalidate` returns.
pub struct Fresh<T> {
    _value: core::marker::PhantomData<fn() -> T>,
}

impl<T> Fresh<T> {
    /// Used by the code `#[derive(Bindings)]` generates.
    #[doc(hidden)]
    #[must_use]
    pub const fn __new() -> Self {
        Self {
            _value: core::marker::PhantomData,
        }
    }
}

impl<T> Proposition for Fresh<T> {
    type Subject = T;
}

impl<T> fmt::Debug for Fresh<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Fresh")
    }
}
