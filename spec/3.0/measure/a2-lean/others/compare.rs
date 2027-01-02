//! The comparison with the base, `cargo-tauten/src/manifest.rs`, in the form of `verdict`: a manifest is a list that rises by its
//! keys, a text is its hash, and each search is a function of its own.
use crate::verdict::{Base, Evidence, Hash256, Hashes, Minimum, Name, within};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Engine { Sampler, Explorer, Verifier, Kernel }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Pin { Tool, Toolchain, Engine(Engine) }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum About { Promise, Floor, Admits, Tasks, Shown, Seconds, Pin(Pin), Rest, Relaxation }
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct EntryKey { pub about: About, pub subject: Name }
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Amount { Draws(u64), Bound(u8), All }
#[derive(Clone, PartialEq, Eq)]
pub enum Floor { Waived, Structural, Need { amount: Amount, bases: Vec<Base> } }
#[derive(Clone, PartialEq, Eq)]
pub enum Entry {
    Promise { meaning: Hash256, domain: Hash256, generator: Hash256, min: Minimum },
    Floor(Floor),
    Admits(Vec<Base>),
    Tasks(Hashes),
    Shown(Vec<Evidence>),
    Seconds(u32),
    Fixed(Hash256),
    Relaxation(Hash256),
}
#[derive(Clone, PartialEq, Eq)]
pub struct Line { pub key: EntryKey, pub entry: Entry }
pub type Manifest = Vec<Line>;

/// `Judge.evLe`: `a` is no stronger than `b`.
pub fn no_stronger(a: &Evidence, b: &Evidence) -> bool {
    match (a, b) {
        (Evidence::Refuted { witness }, Evidence::Refuted { witness: other }) => *witness == *other,
        (Evidence::Refuted { .. }, _) => true,
        (_, Evidence::Refuted { .. }) => false,
        (Evidence::Held { cover, base, assumes }, Evidence::Held { cover: c, base: b, assumes: a }) => c.includes(cover) && *b == *base && within(a.list(), assumes.list()),
    }
}
/// `Judge.Min.le`.
pub fn no_higher(a: &Minimum, b: &Minimum) -> bool {
    match (a, b) {
        (Minimum::Waived, _) => true,
        (_, Minimum::Waived) => false,
        (Minimum::Structural, _) => true,
        (_, Minimum::Structural) => false,
        (Minimum::Need { cover, bases, assumes }, Minimum::Need { cover: c, bases: b, assumes: a }) => c.includes(cover) && all_admitted(b, bases) && within(a.list(), assumes.list()),
    }
}
fn all_admitted(a: &[Base], b: &[Base]) -> bool {
    for x in a { if !admitted(b, x) { return false } }
    true
}
fn admitted(list: &[Base], x: &Base) -> bool {
    for y in list { if *y == *x { return true } }
    false
}
fn no_more(a: &Amount, b: &Amount) -> bool {
    match (a, b) { (Amount::Draws(a), Amount::Draws(b)) => *a <= *b, (Amount::Bound(a), Amount::Bound(b)) => *a <= *b, (_, Amount::All) => true, _ => false }
}
/// `Ratchet.Floor.noMore`.
pub fn no_higher_floor(a: &Floor, b: &Floor) -> bool {
    match (a, b) {
        (Floor::Waived, _) => true,
        (_, Floor::Waived) => false,
        (Floor::Structural, _) => true,
        (_, Floor::Structural) => false,
        (Floor::Need { amount, bases }, Floor::Need { amount: n, bases: b }) => all_admitted(b, bases) && no_more(amount, n),
    }
}
/// `Ratchet.AtLeast`.
pub fn at_least(c: &Entry, b: &Entry) -> bool {
    match (c, b) {
        (Entry::Promise { meaning, domain, generator, min }, Entry::Promise { meaning: m, domain: d, generator: g, min: low }) => *meaning == *m && *domain == *d && *generator == *g && no_higher(low, min),
        (Entry::Floor(c), Entry::Floor(b)) => no_higher_floor(b, c),
        (Entry::Admits(c), Entry::Admits(b)) => all_admitted(c, b),
        (Entry::Tasks(c), Entry::Tasks(b)) => within(b.list(), c.list()),
        (Entry::Shown(c), Entry::Shown(b)) => all_covered(b, c),
        (Entry::Seconds(c), Entry::Seconds(b)) => *c <= *b,
        (Entry::Fixed(c), Entry::Fixed(b)) => *c == *b,
        (Entry::Relaxation(c), Entry::Relaxation(b)) => *c == *b,
        _ => false,
    }
}
fn all_covered(old: &[Evidence], new: &[Evidence]) -> bool {
    for e in old { if !covered(e, new) { return false } }
    true
}
fn covered(e: &Evidence, by: &[Evidence]) -> bool {
    for k in by { if no_stronger(e, k) { return true } }
    false
}
fn relaxes(e: &Entry) -> bool { matches!(e, Entry::Relaxation(_)) }
/// `Ratchet.Tight`, with entries that may be absent.
fn tight(c: Option<&Entry>, b: Option<&Entry>) -> bool {
    match (c, b) { (Some(c), Some(b)) => at_least(c, b), (None, Some(b)) => relaxes(b), (Some(c), None) => !relaxes(c), (None, None) => true }
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mark { Same, Tighter, Looser, Incomparable }
/// `Ratchet.mark`.
pub fn mark(b: Option<&Entry>, c: Option<&Entry>) -> Mark {
    match (tight(c, b), tight(b, c)) { (true, true) => Mark::Same, (true, false) => Mark::Tighter, (false, true) => Mark::Looser, (false, false) => Mark::Incomparable }
}
fn looked_at(m: Mark) -> bool { matches!(m, Mark::Looser | Mark::Incomparable) }
fn entry_of<'a>(m: &'a [Line], key: &EntryKey) -> Option<&'a Entry> {
    for l in m { if l.key == *key { return Some(&l.entry) } }
    None
}
/// The keys that a reader has to look at. Their number is `Ratchet.counted`.
pub fn counted(b: &[Line], c: &[Line]) -> Vec<(EntryKey, Mark)> {
    let mut out = Vec::new();
    for l in b { let m = mark(Some(&l.entry), entry_of(c, &l.key)); if looked_at(m) { out.push((l.key, m)); } }
    for l in c { if entry_of(b, &l.key).is_none() { let m = mark(None, Some(&l.entry)); if looked_at(m) { out.push((l.key, m)); } } }
    out
}
/// What can be compared before qualification. `Ratchet.policy`.
pub fn policy_part(m: &[Line]) -> Manifest {
    let mut out = Vec::new();
    for l in m { if l.key.about != About::Shown { out.push(l.clone()); } }
    out
}
pub enum Comparison { NoBase(Vec<(EntryKey, Mark)>), Counted(Vec<(EntryKey, Mark)>), NotComparable(Name) }
pub enum Stored { Absent, Read(Manifest), Unread(Name) }
pub fn compare(base: &Stored, candidate: &[Line], qualifies: bool) -> Comparison {
    match base {
        Stored::Absent => if qualifies { Comparison::NoBase(counted(&[], candidate)) } else { Comparison::NoBase(counted(&[], &policy_part(candidate))) },
        Stored::Read(base) => if qualifies { Comparison::Counted(counted(base, candidate)) } else { Comparison::Counted(counted(&policy_part(base), &policy_part(candidate))) },
        Stored::Unread(why) => Comparison::NotComparable(*why),
    }
}
