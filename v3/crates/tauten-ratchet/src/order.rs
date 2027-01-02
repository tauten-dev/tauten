//! When an entry is at least as tight as another under the same key. An order for each kind, and never the derived `==` of a whole entry.
//! `Spec3.Ratchet.AtLeast` and `Tight`.
use crate::entry::{Amount, Entry, Floor, Promise};
use tauten_verdict::hashes::Hash256;
use tauten_verdict::verdict::{Base, Evidence, Minimum};

/// Is `now` at least as tight as `then`? What relaxes (a waiver, a relaxation, a budget) is tighter when it is absent, and everything
/// else is tighter when it is present. **The two are of one key**, and so of one kind. Over entries of several kinds it is not transitive: a
/// time is as tight as nothing, and nothing is as tight as a relaxation. So this is not public. A caller asks
/// [`Baseline::count`](crate::Baseline::count), which goes key by key.
pub(crate) fn at_least(now: &Option<Entry>, then: &Option<Entry>) -> bool {
    match (now, then) {
        (None, None) => true,
        (None, Some(then)) => relaxes(then),
        (Some(now), None) => !relaxes(now),
        (Some(now), Some(then)) => entry(now, then),
    }
}
fn relaxes(e: &Entry) -> bool { matches!(e, Entry::Budget(_) | Entry::Waiver { .. } | Entry::Relaxation { .. }) }
fn entry(now: &Entry, then: &Entry) -> bool {
    match (now, then) {
        (Entry::Promise(now), Entry::Promise(then)) => promise(now, then),
        (Entry::Tasks(now), Entry::Tasks(then)) => within(then.list(), now.list()),
        (Entry::Shown(now), Entry::Shown(then)) => shown(now.list(), then.list()),
        (Entry::Floor(now), Entry::Floor(then)) => floor(now, then),
        (Entry::Admits(now), Entry::Admits(then)) => among(now.list(), then.list()),
        (Entry::Seconds(now), Entry::Seconds(then)) => *now <= *then,
        (Entry::Fixed(now), Entry::Fixed(then)) => *now == *then,
        (Entry::Budget(now), Entry::Budget(then)) => within(now.list(), then.list()),
        (Entry::Waiver { .. }, Entry::Waiver { .. }) | (Entry::Relaxation { .. }, Entry::Relaxation { .. }) => *now == *then,
        _ => false,
    }
}
fn promise(now: &Promise, then: &Promise) -> bool {
    now.meaning == then.meaning
        && now.domain == then.domain
        && now.generator == then.generator
        && minimum(now.minimum.minimum(), then.minimum.minimum())
        && then.bounds.names <= now.bounds.names
        && then.bounds.commands <= now.bounds.commands
        && then.bounds.steps <= now.bounds.steps
}
/// `Judge.Min.le`, with its arguments the other way: more is covered, by no further base, under no further assumption.
fn minimum(now: &Minimum, then: &Minimum) -> bool {
    match (now, then) {
        (_, Minimum::Waived) => true,
        (Minimum::Waived, _) => false,
        (_, Minimum::Structural) => true,
        (Minimum::Structural, _) => false,
        (Minimum::Need { cover, bases, assumes }, Minimum::Need { cover: c, bases: b, assumes: a }) => {
            cover.includes(c) && among(bases, b) && within(assumes.list(), a.list())
        }
    }
}
/// `Ratchet.Floor.noMore`, with its arguments the other way.
fn floor(now: &Floor, then: &Floor) -> bool {
    match (now, then) {
        (_, Floor::Waived) => true,
        (Floor::Waived, _) => false,
        (_, Floor::Structural) => true,
        (Floor::Structural, _) => false,
        (Floor::Need { amount: now, bases }, Floor::Need { amount: then, bases: b }) => amount(now, then) && among(bases.list(), b.list()),
    }
}
fn amount(now: &Amount, then: &Amount) -> bool {
    match (now, then) {
        (Amount::All, _) => true,
        (Amount::Draws { more: now }, Amount::Draws { more: then }) => *then <= *now,
        (Amount::Bound(now), Amount::Bound(then)) => *then <= *now,
        _ => false,
    }
}
fn shown(now: &[Evidence], then: &[Evidence]) -> bool { then.iter().all(|e| one_as_strong(now, e)) }
fn one_as_strong(list: &[Evidence], e: &Evidence) -> bool { list.iter().any(|x| as_strong(x, e)) }
/// `Judge.evLe`, with its arguments the other way, for evidence that held: nothing else was ever shown.
fn as_strong(now: &Evidence, then: &Evidence) -> bool {
    match (now, then) {
        (Evidence::Held { cover, base, assumes }, Evidence::Held { cover: c, base: b, assumes: a }) => {
            cover.includes(c) && *base == *b && within(assumes.list(), a.list())
        }
        _ => false,
    }
}
/// The evidence that has nothing as strong beside it. `Ratchet.strongest`.
pub(crate) fn strongest(all: &[Evidence]) -> Vec<Evidence> {
    let mut out: Vec<Evidence> = Vec::new();
    for e in all {
        if !one_as_strong(&out, e) {
            let mut kept = Vec::new();
            for x in out {
                if !as_strong(e, &x) {
                    kept.push(x);
                }
            }
            kept.push(e.clone());
            out = kept;
        }
    }
    out
}
fn within(a: &[Hash256], b: &[Hash256]) -> bool { a.iter().all(|x| b.contains(x)) }
fn among(a: &[Base], b: &[Base]) -> bool { a.iter().all(|x| b.contains(x)) }
