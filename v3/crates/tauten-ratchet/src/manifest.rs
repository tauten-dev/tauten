//! A manifest: one entry for each key, in the order of the texts of the keys.
use crate::bytes::{Text, before, compare};
use crate::entry::{Amount, Bases, ClaimKind, Entry, Floor, Key, Least, Strength, Tier, fits};
use tauten_verdict::hashes::Hash256;
use tauten_verdict::verdict::{Base, ClaimId, Minimum, meets};

pub(crate) struct Item {
    /// Of the key. The items rise by it.
    text: Vec<u8>,
    pub(crate) key: Key,
    pub(crate) entry: Entry,
}
/// Only [`Manifest::checked`] makes one, so each of them keeps the condition that [`Manifest::flaw`] states.
pub(crate) struct Manifest(Vec<Item>);

/// Why a list of entries is no manifest.
#[derive(Clone, PartialEq, Eq)]
pub enum Flaw {
    Twice(Key),
    /// The entry is not of the kind that the key has, or it is empty where nothing is said by leaving it out.
    AnotherKind(Key),
    /// What was shown comes from the green of a run, and from nowhere else.
    OnlyARunShows(Key),
    /// A waiver, a relaxation or what was shown, and the promise that it is for is not there or has another meaning. It would wait for one,
    /// and the promise that comes would be taken with nothing to read.
    NoPromise(Key),
    /// Nothing is owed for the claim, and no waiver says so. A new promise is never looser, so nobody would read it.
    NoWaiver(ClaimId),
    /// Nothing that was shown meets what is promised for the claim. Files alone never have this flaw, for they do not say what was shown.
    NotShown(ClaimId),
}

/// **What the files of one tree state**: every entry of a manifest but what was shown. Only [`Stated::checked`] makes one. That these are
/// the entries of that tree is owed by whoever reads the tree.
pub struct Stated {
    pub(crate) tree: Hash256,
    pub(crate) entries: Vec<Item>,
}
impl Stated {
    pub fn checked(tree: Hash256, entries: Vec<(Key, Entry)>) -> Result<Stated, Flaw> {
        if let Some((key, _)) = entries.iter().find(|(key, _)| matches!(key, Key::Shown(_))) {
            return Err(Flaw::OnlyARunShows(key.clone()));
        }
        let sorted = sorted(entries)?;
        match flaw(&sorted) {
            None | Some(Flaw::NotShown(_)) => Ok(Stated { tree, entries: sorted }),
            Some(flaw) => Err(flaw),
        }
    }
}

fn text(key: &Key) -> Vec<u8> { Text::empty().key(key).done() }
/// One entry of its kind for each key, in the order of the texts.
fn sorted(entries: Vec<(Key, Entry)>) -> Result<Vec<Item>, Flaw> {
    let mut items = Vec::new();
    for (key, entry) in entries {
        if !fits(&key, &entry) {
            return Err(Flaw::AnotherKind(key));
        }
        items.push(Item { text: text(&key), key, entry });
    }
    items.sort_by(|a: &Item, b: &Item| compare(&a.text, &b.text));
    for i in 1..items.len() {
        if items[i - 1].text == items[i].text {
            return Err(Flaw::Twice(items[i].key.clone()));
        }
    }
    Ok(items)
}
fn find<'a>(items: &'a [Item], key: &Key) -> Option<&'a Entry> {
    let text = text(key);
    let (mut low, mut high) = (0, items.len());
    while low < high {
        let middle = low + (high - low) / 2;
        if before(&items[middle].text, &text) { low = middle + 1 } else { high = middle }
    }
    match items.get(low) {
        Some(item) if item.text == text => Some(&item.entry),
        _ => None,
    }
}
/// **The condition of a manifest**, as the top of the crate lists it, and the only place that has it. [`Flaw::NotShown`] is the answer
/// only where nothing else is wrong.
fn flaw(items: &[Item]) -> Option<Flaw> {
    for item in items {
        let kept = match (&item.key, &item.entry) {
            (Key::Shown(claim), _) => matches!(find(items, &Key::Promise(claim.clone())), Some(Entry::Promise(_))),
            (Key::Waiver(claim), Entry::Waiver { meaning, .. }) => promises(items, claim, meaning),
            (_, Entry::Relaxation { of: Some(p), .. }) => promises(items, &p.claim, &p.meaning),
            _ => true,
        };
        if !kept {
            return Some(Flaw::NoPromise(item.key.clone()));
        }
        if let (Key::Promise(claim), Entry::Promise(p)) = (&item.key, &item.entry)
            && *p.minimum.minimum() == Minimum::Waived
            && find(items, &Key::Waiver(claim.clone())).is_none()
        {
            return Some(Flaw::NoWaiver(claim.clone()));
        }
    }
    for item in items {
        if let (Key::Promise(claim), Entry::Promise(p)) = (&item.key, &item.entry)
            && !shows(items, claim, &p.minimum)
        {
            return Some(Flaw::NotShown(claim.clone()));
        }
    }
    None
}
fn promises(items: &[Item], claim: &ClaimId, meaning: &Hash256) -> bool {
    matches!(find(items, &Key::Promise(claim.clone())), Some(Entry::Promise(p)) if p.meaning == *meaning)
}
fn shows(items: &[Item], claim: &ClaimId, asked: &Least) -> bool {
    if !matches!(asked.minimum(), Minimum::Need { .. }) {
        return true;
    }
    match find(items, &Key::Shown(claim.clone())) {
        Some(Entry::Shown(shown)) => shown.list().iter().any(|e| meets(e, asked.minimum())),
        _ => false,
    }
}
impl Manifest {
    pub(crate) fn checked(entries: Vec<(Key, Entry)>) -> Result<Manifest, Flaw> {
        let items = sorted(entries)?;
        match flaw(&items) {
            Some(flaw) => Err(flaw),
            None => Ok(Manifest(items)),
        }
    }
    pub(crate) fn items(&self) -> &[Item] { &self.0 }
    pub(crate) fn at(&self, key: &Key) -> Option<&Entry> { find(&self.0, key) }
}
/// An entry that is another one in the second of two manifests. Nothing where a key is absent.
#[derive(Clone, PartialEq, Eq)]
pub struct Change {
    pub key: Key,
    pub before: Option<Entry>,
    pub after: Option<Entry>,
}
/// Each key whose entry is another one, in one walk over both. Whether it is looser is not asked here.
pub(crate) fn changes(old: &Manifest, new: &Manifest) -> Vec<Change> {
    let (old, new) = (&old.0, &new.0);
    let mut out = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < old.len() || j < new.len() {
        if j == new.len() || i < old.len() && before(&old[i].text, &new[j].text) {
            out.push(Change { key: old[i].key.clone(), before: Some(old[i].entry.clone()), after: None });
            i += 1;
        } else if i == old.len() || before(&new[j].text, &old[i].text) {
            out.push(Change { key: new[j].key.clone(), before: None, after: Some(new[j].entry.clone()) });
            j += 1;
        } else {
            if old[i].entry != new[j].entry {
                out.push(Change { key: new[j].key.clone(), before: Some(old[i].entry.clone()), after: Some(new[j].entry.clone()) });
            }
            i += 1;
            j += 1;
        }
    }
    out
}

/// **The built-in policy**: the floors of `Judge.Tiers.floorOf`, the bases of `Judge.Strength.admits`, and the budgets of wiki 12.4. A
/// product whose files do not state one of these entries, or state a looser one, has it counted from its first merge on.
pub fn built_in() -> Vec<(Key, Entry)> {
    let mut out = Vec::new();
    use ClaimKind::*;
    let tiers = [Tier::A, Tier::B, Tier::C, Tier::D];
    for kind in [Rule, Case, Law, Decision, Own, EveryAnswer, Adequate, World, Conforms].iter() {
        for tier in tiers.iter() {
            out.push((Key::Floor(*kind, *tier), Entry::Floor(floor(*kind, *tier))));
        }
    }
    for strength in [Strength::Sampled, Strength::Explored, Strength::Verified, Strength::Proved].iter() {
        out.push((Key::Admits(*strength), Entry::Admits(admits(*strength))));
    }
    for (tier, seconds) in [(Tier::A, 10), (Tier::B, 60), (Tier::C, 600), (Tier::D, 3600)].iter() {
        out.push((Key::Seconds(*tier), Entry::Seconds(*seconds)));
    }
    out
}
/// The draws of a law after the first: a thousand in all.
const MORE: u64 = 999;
fn floor(kind: ClaimKind, tier: Tier) -> Floor {
    use {ClaimKind as K, Strength as S, Tier as T};
    let (amount, bases) = match (kind, tier) {
        (_, T::A) | (K::Rule, _) | (K::EveryAnswer, T::B | T::C) | (K::Conforms, T::B) => return Floor::Structural,
        (K::EveryAnswer, T::D) => (Amount::All, admits(S::Explored)),
        (K::Case, _) => (Amount::Draws { more: 0 }, admits(S::Sampled)),
        (K::Law, _) | (K::Decision | K::Own, T::B) => (Amount::Draws { more: MORE }, admits(S::Sampled)),
        (K::Decision, _) => (Amount::All, admits(S::Verified)),
        (K::Own, _) => (Amount::All, admits(S::Proved)),
        (K::Adequate, _) => (Amount::Bound(2), admits(S::Sampled)),
        (K::World, T::B) => (Amount::Bound(0), admits(S::Explored)),
        (K::World, T::C) => (Amount::Bound(1), admits(S::Explored)),
        (K::World, T::D) => (Amount::Bound(2), admits(S::Explored)),
        (K::Conforms, T::C) => (Amount::Bound(0), Bases::of(&[Base::Replayer])),
        (K::Conforms, T::D) => (Amount::Bound(2), Bases::of(&[Base::Replayer])),
    };
    Floor::Need { amount, bases }
}
fn admits(strength: Strength) -> Bases {
    match strength {
        Strength::Sampled => Bases::of(&[Base::Sampler, Base::Explorer, Base::Verifier, Base::Kernel]),
        Strength::Explored => Bases::of(&[Base::Explorer, Base::Verifier, Base::Kernel]),
        Strength::Verified => Bases::of(&[Base::Verifier, Base::Kernel]),
        Strength::Proved => Bases::of(&[Base::Kernel]),
    }
}
