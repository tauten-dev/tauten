//! What a manifest is made of: keys, each with one kind of entry. `Spec3.Ratchet.Key` and `Entry`.
use crate::bytes::{Text, compare};
use crate::order::strongest;
use tauten_verdict::hashes::{Hash256, Hashes, Name};
use tauten_verdict::verdict::{Base, ClaimId, Evidence, Minimum};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Tier { A, B, C, D }
/// What decides the default minimum of a claim. `Judge.Tiers.Kind`, without the waived one: a waiver is an entry of its own.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ClaimKind { Rule, Case, Law, Decision, Own, EveryAnswer, Adequate, World, Conforms }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Strength { Sampled, Explored, Verified, Proved }

/// What an entry is about. The kind is a part of it, so entries of two kinds are never compared.
#[derive(Clone, PartialEq, Eq)]
pub enum Key {
    Promise(ClaimId),
    /// What the jobs of the claim are made from.
    Tasks(ClaimId),
    /// What was shown for the claim by the run that was merged. Only a run has it, and no file.
    Shown(ClaimId),
    /// Less is owed for the promise of this claim than the floor of its kind, or nothing.
    Waiver(ClaimId),
    Floor(ClaimKind, Tier),
    Admits(Strength),
    Seconds(Tier),
    /// Of tauten, the toolchain, an engine, an image, a qualified dependency.
    Pin(Name),
    /// A job of the build server.
    Gate(Name),
    /// A sentence of the charter.
    Objective(Name),
    /// All that has no kind of its own.
    Rest,
    /// Of a crate: the effects that it may have.
    Budget(Name),
    /// Any other way in which less is owed for something.
    Relaxation(Name),
}

/// A set of engine classes, as a list that rises without a member twice. So equal sets are equal lists. Only [`Bases::of`] makes one.
#[derive(Clone, PartialEq, Eq)]
pub struct Bases(Vec<Base>);
impl Bases {
    /// The members of this list, in whatever order and however often they are in it.
    pub fn of(list: &[Base]) -> Bases {
        let mut sorted: Vec<Base> = list.iter().copied().collect();
        sorted.sort_by(|a: &Base, b: &Base| (*a as u8).cmp(&(*b as u8)));
        let mut out: Vec<Base> = Vec::new();
        for b in sorted {
            if !out.contains(&b) {
                out.push(b);
            }
        }
        Bases(out)
    }
    pub fn list(&self) -> &[Base] { &self.0 }
}
/// The minimum of a promise: the judge's own, with its bases as a set. The judge keeps them as a list in any order, and two lists of one
/// set are two minimums to its `==`. Only [`Least::of`] makes one.
#[derive(Clone, PartialEq, Eq)]
pub struct Least(Minimum);
impl Least {
    pub fn of(minimum: Minimum) -> Least {
        match minimum {
            Minimum::Need { cover, bases, assumes } => Least(Minimum::Need { cover, bases: Bases::of(&bases).0, assumes }),
            other => Least(other),
        }
    }
    pub fn minimum(&self) -> &Minimum { &self.0 }
}

/// What is owed for one claim. Each of the first three is the hash of a text with everything that it refers to. `Ratchet.Promise`.
#[derive(Clone, PartialEq, Eq)]
pub struct Promise {
    pub meaning: Hash256,
    pub domain: Hash256,
    pub generator: Hash256,
    pub minimum: Least,
    pub bounds: Bounds,
}
/// How large the explored world has to be.
#[derive(Clone, PartialEq, Eq)]
pub struct Bounds { pub names: u64, pub commands: u64, pub steps: u64 }
/// How many points a floor asks for. Which ones they are is a matter of each claim. `Ratchet.Amount`.
#[derive(Clone, PartialEq, Eq)]
pub enum Amount {
    /// The first draw of the claim, and this many more.
    Draws { more: u64 },
    /// One of the bounds that the claim states: 0 the smallest, 2 the full one.
    Bound(u64),
    All,
}
/// The default minimum of a kind of claim at a tier. `Ratchet.Floor`.
#[derive(Clone, PartialEq, Eq)]
pub enum Floor {
    Waived,
    Structural,
    Need { amount: Amount, bases: Bases },
}

/// What was shown for a claim: the strongest evidence, whole. There is some, each of it held, none is as strong as another, and it rises by
/// its text. So it does not matter in which order it was shown. Only [`Shown::of`] makes one. `Ratchet.Shown`.
#[derive(PartialEq, Eq)]
pub struct Shown(Vec<Evidence>);
impl Shown {
    /// What is left of this list without what something else in it is as strong as. Nothing for an empty list, and for one with a refutation.
    pub fn of(list: &[Evidence]) -> Option<Shown> {
        if list.is_empty() || !list.iter().all(|e| matches!(e, Evidence::Held { .. })) {
            return None;
        }
        let mut left = strongest(list);
        left.sort_by(|a: &Evidence, b: &Evidence| compare(&Text::empty().evidence(a).done(), &Text::empty().evidence(b).done()));
        Some(Shown(left))
    }
    pub fn list(&self) -> &[Evidence] { &self.0 }
}
/// By hand here and for [`Link`](crate::Link): in the clone of a list the library counts, and whether that count is checked for overflow is
/// decided by the options of the crate that compiled it, so `cargo tauten check` refuses it.
impl Clone for Shown {
    fn clone(&self) -> Shown {
        Shown(self.list().iter().cloned().collect())
    }
}

#[derive(Clone, PartialEq, Eq)]
pub enum Entry {
    Promise(Promise),
    Tasks(Hashes),
    Shown(Shown),
    Floor(Floor),
    Admits(Bases),
    Seconds(u64),
    /// Of a pin, a gate, an objective and the rest: a hash that is compared for equality only.
    Fixed(Hash256),
    Budget(Hashes),
    /// It names the meaning of the promise that it is for, so it fits no later promise of the same claim with another one. Its content is a
    /// hash, and its reason is not in it.
    Waiver { meaning: Hash256, content: Hash256 },
    /// As a waiver. One that is for no single promise, such as a crate that is not analysed, says so.
    Relaxation { of: Option<Promised>, content: Hash256 },
}
/// A promise, by its claim and its meaning.
#[derive(Clone, PartialEq, Eq)]
pub struct Promised { pub claim: ClaimId, pub meaning: Hash256 }

/// A key and its entry have one kind. And a budget of nothing is no entry, as the absent one says the same.
pub(crate) fn fits(key: &Key, entry: &Entry) -> bool {
    match (key, entry) {
        (Key::Promise(_), Entry::Promise(_)) | (Key::Tasks(_), Entry::Tasks(_)) | (Key::Shown(_), Entry::Shown(_)) => true,
        (Key::Floor(..), Entry::Floor(_)) | (Key::Admits(_), Entry::Admits(_)) | (Key::Seconds(_), Entry::Seconds(_)) => true,
        (Key::Pin(_) | Key::Gate(_) | Key::Objective(_) | Key::Rest, Entry::Fixed(_)) => true,
        (Key::Budget(_), Entry::Budget(effects)) => !effects.list().is_empty(),
        (Key::Waiver(_), Entry::Waiver { .. }) | (Key::Relaxation(_), Entry::Relaxation { .. }) => true,
        _ => false,
    }
}
