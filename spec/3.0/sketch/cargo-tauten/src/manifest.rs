//! The manifest of a tree and the comparison with the base, after `Spec3.Ratchet` in `lean/Spec3/P07Ratchet.lean`.
use crate::claims::Claim;
use crate::policy::{Amount, Engine, Floor, Kind, Policy, Tier, admits, floor};
use sketch_facts::hash_of;
use std::collections::{BTreeMap, BTreeSet};
use tauten::design::{Data, verdict::{Base, Coverage, Evidence, Hash256, Lasting, Minimum}};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub enum About { Promise, Floor, Admits, Tasks, Shown, Seconds, Pin(Pin), Rest, Relaxation }
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub struct EntryKey { pub about: About, pub subject: String }
impl EntryKey {
    pub fn name(&self) -> String { match self.about { About::Pin(pin) => format!("Pin {}", pin.name()), about => format!("{about:?} {}", self.subject) } }
}
/// **What a tree pins.** The three are apart by type: nothing that is written in the table of engines is the pin of the tool.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub enum Pin { Tool, Toolchain, Engine(Engine) }
impl Pin {
    pub const ALL: [Pin; 6] = [Pin::Tool, Pin::Toolchain, Pin::Engine(Engine::Sampler), Pin::Engine(Engine::Explorer), Pin::Engine(Engine::Verifier), Pin::Engine(Engine::Kernel)];
    pub fn name(self) -> String { match self { Pin::Tool => "tool".into(), Pin::Toolchain => "toolchain".into(), Pin::Engine(e) => format!("engine {}", e.name()) } }
    pub fn key(self) -> EntryKey { key(About::Pin(self), "") }
    fn of(self, policy: &Policy) -> &String { match self { Pin::Tool => &policy.tauten, Pin::Toolchain => &policy.toolchain, Pin::Engine(e) => &policy.engines[&e] } }
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Entry {
    Promise { meaning: Hash256, domain: Hash256, generator: Hash256, min: Minimum },
    Floor(Floor),
    Admits(BTreeSet<Base>),
    Tasks(BTreeSet<String>),
    /// The strongest records, whole.
    Shown(Vec<Evidence>),
    Seconds(u32),
    Fixed(Hash256),
    Relaxation(Hash256),
}
pub type Manifest = BTreeMap<EntryKey, Entry>;

pub fn key(about: About, subject: impl Into<String>) -> EntryKey { EntryKey { about, subject: subject.into() } }

/// What is owed for a claim at qualification, and the names of its tasks: its two entries.
pub fn promised(c: &Claim) -> (Entry, Entry) {
    (Entry::Promise { meaning: c.meaning, domain: c.domain, generator: c.generator, min: c.minimum(Tier::D) },
        Entry::Tasks(c.tasks(Tier::D).iter().map(|(t, e, fresh)| format!("{} {}{}", t.letter(), e.name(), if *fresh { ", fresh" } else { "" })).collect()))
}
/// What the tree says, and what was shown. A fresh draw cannot be among it, by type.
pub fn manifest(claims: &[Claim], policy: &Policy, shown: &[Lasting]) -> Manifest {
    let mut m = Manifest::new();
    for c in claims {
        let (promise, tasks) = promised(c);
        m.insert(key(About::Promise, &c.name), promise);
        m.insert(key(About::Tasks, &c.name), tasks);
        let all: Vec<Evidence> = shown.iter().filter(|l| *l.claim() == c.id).map(|l| l.evidence().clone()).collect();
        if !all.is_empty() { m.insert(key(About::Shown, &c.name), Entry::Shown(strongest(&all))); }
    }
    // The table wants the points of a claim. `floor` keeps their number.
    let some = |n| Coverage::Sampled { n, generator: Hash256([0; 32]), seed: 0 };
    let any = || some(policy.samples);
    for (name, kind) in [("law", Kind::Law(any())), ("decision", Kind::Decision(any())), ("own", Kind::Own(any())), ("case", Kind::Case(some(1))), ("answers", Kind::EveryAnswer), ("adequate", Kind::Adequate(some(1)))] {
        for tier in Tier::ALL { m.insert(key(About::Floor, format!("{name} {}", tier.letter())), Entry::Floor(floor(&kind, tier))); }
    }
    for (at, strength) in ["sampled", "explored", "verified", "proved"].into_iter().enumerate() { m.insert(key(About::Admits, strength), Entry::Admits(admits(at))); }
    for (tier, seconds) in &policy.seconds { m.insert(key(About::Seconds, tier.letter()), Entry::Seconds(*seconds)); }
    for pin in Pin::ALL { m.insert(pin.key(), Entry::Fixed(hash_of(pin.of(policy)))); }
    m.insert(key(About::Rest, ""), Entry::Fixed(hash_of(&policy.class)));
    m
}

/// `Judge.evLe`: `a` is no stronger than `b`.
pub fn no_stronger(a: &Evidence, b: &Evidence) -> bool {
    match (a, b) {
        (Evidence::Refuted { witness }, Evidence::Refuted { witness: other }) => witness == other,
        (Evidence::Refuted { .. }, _) => true,
        (_, Evidence::Refuted { .. }) => false,
        (Evidence::Held { cover, base, assumes }, Evidence::Held { cover: c, base: b, assumes: a }) => c.includes(cover) && b == base && a.is_subset(assumes),
    }
}
/// `Ratchet.strongest`.
pub fn strongest(all: &[Evidence]) -> Vec<Evidence> {
    all.iter().rev().fold(vec![], |kept, e| {
        if kept.iter().any(|k| no_stronger(e, k)) { return kept }
        [e.clone()].into_iter().chain(kept.into_iter().filter(|k| !no_stronger(k, e))).collect()
    })
}
/// `Judge.Min.le`.
pub fn no_higher(a: &Minimum, b: &Minimum) -> bool {
    match (a, b) {
        (Minimum::Waived, _) => true,
        (_, Minimum::Waived) => false,
        (Minimum::Structural, _) => true,
        (_, Minimum::Structural) => false,
        (Minimum::Need { cover, bases, assumes }, Minimum::Need { cover: c, bases: b, assumes: a }) => c.includes(cover) && b.is_subset(bases) && a.is_subset(assumes),
    }
}
/// `Ratchet.Floor.noMore`.
pub fn no_higher_floor(a: &Floor, b: &Floor) -> bool {
    match (a, b) {
        (Floor::Waived, _) => true,
        (_, Floor::Waived) => false,
        (Floor::Structural, _) => true,
        (_, Floor::Structural) => false,
        (Floor::Need { amount, bases }, Floor::Need { amount: n, bases: b }) => b.is_subset(bases) && match (amount, n) { (Amount::Draws(a), Amount::Draws(b)) => a <= b, (Amount::Bound(a), Amount::Bound(b)) => a <= b, (_, b) => *b == Amount::All },
    }
}
/// `Ratchet.AtLeast`: the value `c` of the candidate is at least as tight as the value `b` of the base.
pub fn at_least(c: &Entry, b: &Entry) -> bool {
    use Entry::*;
    match (c, b) {
        (Promise { meaning, domain, generator, min }, Promise { meaning: m, domain: d, generator: g, min: low }) => (meaning, domain, generator) == (m, d, g) && no_higher(low, min),
        (Floor(c), Floor(b)) => no_higher_floor(b, c),
        (Admits(c), Admits(b)) => c.is_subset(b),
        (Tasks(c), Tasks(b)) => b.is_subset(c),
        (Shown(c), Shown(b)) => b.iter().all(|e| c.iter().any(|k| no_stronger(e, k))),
        (Seconds(c), Seconds(b)) => c <= b,
        (Fixed(c), Fixed(b)) | (Relaxation(c), Relaxation(b)) => c == b,
        _ => false,
    }
}
/// `Ratchet.Tight`, with entries that may be absent.
fn tight(c: Option<&Entry>, b: Option<&Entry>) -> bool {
    let relaxes = |e: &Entry| matches!(e, Entry::Relaxation(_));
    match (c, b) { (Some(c), Some(b)) => at_least(c, b), (None, Some(b)) => relaxes(b), (Some(c), None) => !relaxes(c), (None, None) => true }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Mark { Same, Tighter, Looser, Incomparable }
/// `Ratchet.mark`.
pub fn mark(b: Option<&Entry>, c: Option<&Entry>) -> Mark {
    match (tight(c, b), tight(b, c)) { (true, true) => Mark::Same, (true, false) => Mark::Tighter, (false, true) => Mark::Looser, (false, false) => Mark::Incomparable }
}
/// The keys that a reader has to look at. Their number is `Ratchet.counted`.
pub fn counted(b: &Manifest, c: &Manifest) -> Vec<(EntryKey, Mark)> {
    b.keys().chain(c.keys().filter(|k| !b.contains_key(k))).map(|k| (k.clone(), mark(b.get(k), c.get(k)))).filter(|(_, m)| matches!(m, Mark::Looser | Mark::Incomparable)).collect()
}
/// What can be compared before qualification. `Ratchet.policy`.
pub fn policy_part(m: &Manifest) -> Manifest { m.iter().filter(|(k, _)| k.about != About::Shown).map(|(k, e)| (k.clone(), e.clone())).collect() }

/// What a comparison can end in. That it has no number is a value of its own, and never 0.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Comparison {
    /// There is no base: the relaxations of the tree are counted. `Ratchet.empty_base`.
    NoBase(Vec<(EntryKey, Mark)>),
    Counted(Vec<(EntryKey, Mark)>),
    NotComparable(String),
}
/// The base as it was found: absent, a manifest, or bytes that this tool cannot read.
pub type Stored = Option<Result<Manifest, String>>;
pub fn compare(base: &Stored, candidate: &Manifest, qualifies: bool) -> Comparison {
    let part = |m: &Manifest| if qualifies { m.clone() } else { policy_part(m) };
    match base {
        None => Comparison::NoBase(counted(&Manifest::new(), &part(candidate))),
        Some(Ok(base)) => Comparison::Counted(counted(&part(base), &part(candidate))),
        Some(Err(why)) => Comparison::NotComparable(why.clone()),
    }
}
