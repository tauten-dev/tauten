//! What a manifest is made of: keys, each with one kind of entry. `Spec3.Ratchet.Key` and `Entry`.
use crate::order::apart;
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
    /// Less is owed for the claim than the floor of its kind, or nothing.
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

/// What is owed for one claim. Each of the first three is the hash of a text with everything that it refers to. `Ratchet.Promise`.
#[derive(Clone, PartialEq, Eq)]
pub struct Promise {
    pub meaning: Hash256,
    pub domain: Hash256,
    pub generator: Hash256,
    pub minimum: Minimum,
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
    Need { amount: Amount, bases: Vec<Base> },
}

/// What was shown for a claim: the strongest evidence, whole. There is some, each of it held, and none is as strong as another.
/// `Ratchet.Shown`.
#[derive(PartialEq, Eq)]
pub struct Shown(Vec<Evidence>);
impl Shown {
    pub fn checked(list: Vec<Evidence>) -> Option<Shown> {
        if apart(&list) { Some(Shown(list)) } else { None }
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
    Admits(Vec<Base>),
    Seconds(u64),
    /// Of a pin, a gate, an objective and the rest: a hash that is compared for equality only.
    Fixed(Hash256),
    Budget(Hashes),
    /// Of a waiver and of a relaxation: the hash of its content, and not of its reason.
    Relaxation(Hash256),
}

/// A key and its entry have one kind. And a budget of nothing is no entry, as the absent one says the same.
pub(crate) fn fits(key: &Key, entry: &Entry) -> bool {
    match (key, entry) {
        (Key::Promise(_), Entry::Promise(_)) | (Key::Tasks(_), Entry::Tasks(_)) | (Key::Shown(_), Entry::Shown(_)) => true,
        (Key::Floor(..), Entry::Floor(_)) | (Key::Admits(_), Entry::Admits(_)) | (Key::Seconds(_), Entry::Seconds(_)) => true,
        (Key::Pin(_) | Key::Gate(_) | Key::Objective(_) | Key::Rest, Entry::Fixed(_)) => true,
        (Key::Budget(_), Entry::Budget(effects)) => !effects.list().is_empty(),
        (Key::Waiver(_) | Key::Relaxation(_), Entry::Relaxation(_)) => true,
        _ => false,
    }
}
