//! What the crate is held against, written from the tables of wiki 7.2, 7.3, 12.2 and 12.4 and not from the crate: a set is a set, a
//! coverage is the set of its points, and a manifest is a map. It reads the types of the crate, and calls none of its functions but the
//! ones that hand out what a value holds.
#![allow(dead_code)] // each test takes a part of it
use std::collections::{BTreeMap, BTreeSet};
use tauten_ratchet::{Amount, ClaimKind, Entry, Floor, Key, Strength, Tier};
use tauten_verdict::coverage::{Coverage, Points};
use tauten_verdict::hashes::{Hash256, Hashes};
use tauten_verdict::verdict::{Base, ClaimId, Evidence, Minimum};

pub type Set = BTreeSet<[u8; 32]>;
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Point { Draw([u8; 32], u64, u64), Value([u8; 32], u64), Run([u8; 32]) }
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Cov { Only(BTreeSet<Point>), All }
/// What was shown: the points, the base, the assumptions.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Ev { pub cover: Cov, pub base: u8, pub assumes: Set }
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Min { Waived, Structural, Need(Cov, BTreeSet<u8>, Set) }
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Fl { Waived, Structural, Need(Am, BTreeSet<u8>) }
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Am { Draws(u64), Bound(u64), All }
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum E { Promise([[u8; 32]; 3], Min, [u64; 3]), Tasks(Set), Shown(BTreeSet<Ev>), Floor(Fl), Admits(BTreeSet<u8>), Seconds(u64), Fixed([u8; 32]), Budget(Set), Waiver([u8; 32], [u8; 32]), Relaxation(Option<(Id, [u8; 32])>, [u8; 32]) }
/// A claim, by its three hashes.
pub type Id = [[u8; 32]; 3];
/// The kind, the tier where there is one, and the whole hashes of what it is about.
pub type K = (&'static str, u8, Id);
pub const NONE: Id = [[0; 32]; 3];
pub type Man = BTreeMap<K, E>;

fn set(s: &Hashes) -> Set { s.list().iter().map(|h| h.0).collect() }
pub fn cov(c: &Coverage) -> Cov {
    match c.points() {
        Points::Sampled { n, generator, seed } => Cov::Only((0..*n).map(|i| Point::Draw(generator.0, *seed, i)).collect()),
        Points::Bounded { size, domain } => Cov::Only((0..=*size).map(|i| Point::Value(domain.0, i)).collect()),
        Points::Replayed(runs) => Cov::Only(set(runs).into_iter().map(Point::Run).collect()),
        Points::All => Cov::All,
    }
}
fn base(b: &Base) -> u8 { match b { Base::Rule => 0, Base::Sampler => 1, Base::Explorer => 2, Base::Replayer => 3, Base::Verifier => 4, Base::Kernel => 5 } }
fn bases(all: &[Base]) -> BTreeSet<u8> { all.iter().map(base).collect() }
pub fn ev(e: &Evidence) -> Ev {
    match e {
        Evidence::Held { cover, base: b, assumes } => Ev { cover: cov(cover), base: base(b), assumes: set(assumes) },
        Evidence::Refuted { .. } => panic!("a counterexample is in what was shown"),
    }
}
pub fn id(c: &ClaimId) -> Id { [c.kind.0, c.subject.0, c.statement.0] }
fn about(kind: &'static str, c: &ClaimId) -> K { (kind, 0, id(c)) }
fn tier(t: &Tier) -> u8 { match t { Tier::A => b'a', Tier::B => b'b', Tier::C => b'c', Tier::D => b'd' } }
pub fn key(k: &Key) -> K {
    let one = |kind, n: &Hash256| (kind, 0, [n.0, [0; 32], [0; 32]]);
    match k {
        Key::Promise(c) => about("promise", c),
        Key::Tasks(c) => about("tasks", c),
        Key::Shown(c) => about("shown", c),
        Key::Waiver(c) => about("waiver", c),
        Key::Floor(k, t) => {
            let name = match k {
                ClaimKind::Rule => "floor rule", ClaimKind::Case => "floor case", ClaimKind::Law => "floor law", ClaimKind::Decision => "floor decision", ClaimKind::Own => "floor own",
                ClaimKind::EveryAnswer => "floor every answer", ClaimKind::Adequate => "floor adequate", ClaimKind::World => "floor world", ClaimKind::Conforms => "floor conforms",
            };
            (name, tier(t), NONE)
        }
        Key::Admits(s) => (match s { Strength::Sampled => "sampled", Strength::Explored => "explored", Strength::Verified => "verified", Strength::Proved => "proved" }, 0, NONE),
        Key::Seconds(t) => ("seconds", tier(t), NONE),
        Key::Pin(n) => one("pin", n),
        Key::Gate(n) => one("gate", n),
        Key::Objective(n) => one("objective", n),
        Key::Rest => ("rest", 0, NONE),
        Key::Budget(n) => one("budget", n),
        Key::Relaxation(n) => one("relaxation", n),
    }
}
pub fn entry(e: &Entry) -> E {
    match e {
        Entry::Promise(p) => {
            let min = match p.minimum.minimum() {
                Minimum::Waived => Min::Waived,
                Minimum::Structural => Min::Structural,
                Minimum::Need { cover, bases: b, assumes } => Min::Need(cov(cover), bases(b), set(assumes)),
            };
            E::Promise([p.meaning.0, p.domain.0, p.generator.0], min, [p.bounds.names, p.bounds.commands, p.bounds.steps])
        }
        Entry::Tasks(t) => E::Tasks(set(t)),
        Entry::Shown(s) => E::Shown(s.list().iter().map(ev).collect()),
        Entry::Floor(Floor::Waived) => E::Floor(Fl::Waived),
        Entry::Floor(Floor::Structural) => E::Floor(Fl::Structural),
        Entry::Floor(Floor::Need { amount, bases: b }) => {
            let amount = match amount { Amount::Draws { more } => Am::Draws(more + 1), Amount::Bound(k) => Am::Bound(*k), Amount::All => Am::All };
            E::Floor(Fl::Need(amount, bases(b.list())))
        }
        Entry::Admits(b) => E::Admits(bases(b.list())),
        Entry::Seconds(n) => E::Seconds(*n),
        Entry::Fixed(h) => E::Fixed(h.0),
        Entry::Budget(s) => E::Budget(set(s)),
        Entry::Waiver { meaning, content } => E::Waiver(meaning.0, content.0),
        Entry::Relaxation { of, content } => E::Relaxation(of.as_ref().map(|p| (id(&p.claim), p.meaning.0)), content.0),
    }
}

// The order, of wiki 7.2 and 7.3.

fn covers(now: &Cov, then: &Cov) -> bool {
    match (now, then) { (Cov::All, _) => true, (Cov::Only(_), Cov::All) => false, (Cov::Only(now), Cov::Only(then)) => now.is_superset(then) }
}
pub fn stronger(now: &Ev, then: &Ev) -> bool { now.base == then.base && covers(&now.cover, &then.cover) && now.assumes.is_subset(&then.assumes) }
fn tight(now: &E, then: &E) -> bool {
    match (now, then) {
        (E::Promise(text, min, [a, b, c]), E::Promise(text_then, min_then, [x, y, z])) => {
            let min = match (min, min_then) {
                (Min::Need(k, b, e), Min::Need(l, c, f)) => covers(k, l) && b.is_subset(c) && e.is_subset(f),
                (Min::Need(..), _) | (Min::Structural, Min::Structural | Min::Waived) | (Min::Waived, Min::Waived) => true,
                _ => false,
            };
            text == text_then && min && a >= x && b >= y && c >= z
        }
        (E::Tasks(now), E::Tasks(then)) => now.is_superset(then),
        (E::Shown(now), E::Shown(then)) => then.iter().all(|e| now.iter().any(|x| stronger(x, e))),
        (E::Floor(now), E::Floor(then)) => match (now, then) {
            (Fl::Need(a, b), Fl::Need(c, d)) => b.is_subset(d) && match (a, c) { (Am::All, _) => true, (Am::Draws(n), Am::Draws(m)) | (Am::Bound(n), Am::Bound(m)) => n >= m, _ => false },
            (Fl::Need(..), _) | (Fl::Structural, Fl::Structural | Fl::Waived) | (Fl::Waived, Fl::Waived) => true,
            _ => false,
        },
        (E::Admits(now), E::Admits(then)) => now.is_subset(then),
        (E::Seconds(now), E::Seconds(then)) => now <= then,
        (E::Fixed(_), E::Fixed(_)) | (E::Waiver(..), E::Waiver(..)) | (E::Relaxation(..), E::Relaxation(..)) => now == then,
        (E::Budget(now), E::Budget(then)) => now.is_subset(then),
        _ => false,
    }
}
/// Absent entries included: a budget, a waiver and a relaxation make something easier by being there, and nothing else does.
pub fn held(now: Option<&E>, then: Option<&E>) -> bool {
    let easier = |e: &E| matches!(e, E::Budget(_) | E::Waiver(..) | E::Relaxation(..));
    match (now, then) { (Some(now), Some(then)) => tight(now, then), (Some(now), None) => !easier(now), (None, Some(then)) => easier(then), (None, None) => true }
}
/// Does what was shown meet the minimum? `Judge.meets`.
pub fn met(e: &E, shown: Option<&E>) -> bool {
    let E::Promise(_, Min::Need(k, b, a), _) = e else { return true };
    let Some(E::Shown(all)) = shown else { return false };
    all.iter().any(|x| covers(&x.cover, k) && b.contains(&x.base) && x.assumes.is_subset(a))
}
/// What is wrong with a manifest, if something is: the condition that the top of the crate lists, over a map. `files`: nothing in it says
/// what was shown, so that alone is not asked.
pub fn wrong(man: &Man, files: bool) -> Option<String> {
    let promised = |c: &Id, meaning: &[u8; 32]| matches!(man.get(&("promise", 0, *c)), Some(E::Promise(text, ..)) if text[0] == *meaning);
    man.iter().find_map(|(k, e)| {
        let what = match e {
            E::Shown(_) if files => "files say what was shown",
            E::Shown(all) if all.is_empty() || !man.contains_key(&("promise", 0, k.2)) => "shown, and not promised",
            E::Waiver(meaning, _) if !promised(&k.2, meaning) => "a waiver without its promise",
            E::Relaxation(Some((c, meaning)), _) if !promised(c, meaning) => "a relaxation without its promise",
            E::Promise(_, Min::Waived, _) if !man.contains_key(&("waiver", 0, k.2)) => "waived without a waiver",
            E::Promise(..) if !files && !met(e, man.get(&("shown", 0, k.2))) => "promised, and not shown",
            E::Budget(effects) if effects.is_empty() => "a budget of nothing",
            _ => return None,
        };
        Some(format!("{}: {what}", k.0))
    })
}
/// What is left of this evidence when everything goes that something else there is as strong as.
pub fn strongest(all: &[Ev]) -> BTreeSet<Ev> {
    let all: BTreeSet<Ev> = all.iter().cloned().collect();
    all.iter().filter(|e| !all.iter().any(|x| x != *e && stronger(x, e))).cloned().collect()
}

/// The built-in policy, as wiki 12.2, 6.2 and 12.4 have it. A thousand draws is the choice of the crate (#567 names none).
pub fn policy() -> Man {
    let (any, explores, all, kernel): (&[u8], &[u8], &[u8], &[u8]) = (&[1, 2, 4, 5], &[2, 4, 5], &[4, 5], &[5]);
    let need = |a: Am, b: &[u8]| Fl::Need(a, b.iter().copied().collect());
    let s = || Fl::Structural;
    let table: [(&'static str, [Fl; 4]); 9] = [
        ("floor rule", [s(), s(), s(), s()]),
        ("floor case", [s(), need(Am::Draws(1), any), need(Am::Draws(1), any), need(Am::Draws(1), any)]),
        ("floor law", [s(), need(Am::Draws(1000), any), need(Am::Draws(1000), any), need(Am::Draws(1000), any)]),
        ("floor decision", [s(), need(Am::Draws(1000), any), need(Am::All, all), need(Am::All, all)]),
        ("floor own", [s(), need(Am::Draws(1000), any), need(Am::All, kernel), need(Am::All, kernel)]),
        ("floor every answer", [s(), s(), s(), need(Am::All, explores)]),
        ("floor adequate", [s(), need(Am::Bound(2), any), need(Am::Bound(2), any), need(Am::Bound(2), any)]),
        ("floor world", [s(), need(Am::Bound(0), explores), need(Am::Bound(1), explores), need(Am::Bound(2), explores)]),
        ("floor conforms", [s(), s(), need(Am::Bound(0), &[3]), need(Am::Bound(2), &[3])]),
    ];
    let mut out = Man::new();
    for (kind, tiers) in table { for (t, f) in b"abcd".iter().zip(tiers) { out.insert((kind, *t, NONE), E::Floor(f)); } }
    for (strength, b) in [("sampled", any), ("explored", explores), ("verified", all), ("proved", kernel)] { out.insert((strength, 0, NONE), E::Admits(b.iter().copied().collect())); }
    for (t, n) in b"abcd".iter().zip([10, 60, 600, 3600]) { out.insert(("seconds", *t, NONE), E::Seconds(n)); }
    out
}
