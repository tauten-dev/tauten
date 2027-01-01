//! Worked example A, `docs/wiki/3.0/3.0-04-Laws.md` 4.7, run on the pool kernel of this repository
//! (`crates/tauten-pool-kernel`), not on a copy.
//!
//! The page's laws are functions here, the mutant it names is a function here, and a bounded check asks each law which
//! of the wrong versions it rejects. Then an explorer over sequences of operations asks the promise of page 0:
//! "a handle that was freed is never live again, even after its slot is reused".

use std::collections::{BTreeSet, VecDeque};
use tauten_pool_kernel::{AllocAction, RawHandle, SlotMeta, SlotState, alloc_slot, free_slot, is_live};

pub const MAX: u64 = u64::MAX;
pub type Free = fn(&mut [SlotMeta], RawHandle) -> bool;
pub type Table = Vec<SlotMeta>;

// --- the page's laws -------------------------------------------------------------------------------------------------

/// w04:235-242, as shown (the attribute and the signature); `handle` by reference as there.
#[tauten::law(of = is_live)]
pub fn live_iff_occupied_at_same_generation(slots: &[SlotMeta], handle: &RawHandle, out: &bool) -> bool {
    let expected = match slots.get(handle.index) {
        Some(meta) => meta.state == SlotState::Occupied && meta.generation == handle.generation,
        None => false,
    };
    *out == expected
}

/// The observation of w04:271: the set of handles that are live. Finite, since a slot has at most one live handle.
#[tauten::observe(of = free_slot)]
pub fn liveness(slots: &[SlotMeta]) -> Vec<(usize, u64)> {
    slots.iter().enumerate().filter(|(_, s)| s.state == SlotState::Occupied).map(|(i, s)| (i, s.generation)).collect()
}

/// w04:266: `r = live(t, h)`, `not live(t', h)`, and for every other handle `live(t', h') = live(t, h')`.
#[tauten::law(of = free_slot)]
pub fn frees_exactly_this(before: &[SlotMeta], handle: &RawHandle, after: &[SlotMeta], out: &bool) -> bool {
    let others = |t: &[SlotMeta]| liveness(t).into_iter().filter(|h| *h != (handle.index, handle.generation)).collect::<Vec<_>>();
    *out == is_live(before, *handle) && !is_live(after, *handle) && others(before) == others(after)
}

// --- three candidates for what was missing ---------------------------------------------------------------------------

/// Candidate 1, a law of two calls (w04:280 gives the form: a wrapper that makes both): after a free and one
/// allocation, the freed handle is not live.
pub fn freed_stays_dead_after_one_alloc(before: &[SlotMeta], handle: &RawHandle, after: &[SlotMeta], out: &bool) -> bool {
    let mut next = after.to_vec();
    alloc_slot(&mut next);
    frees_exactly_this(before, handle, after, out) && (!*out || !is_live(&next, *handle))
}

/// The handles of slot `i` that were issued once and are not live, as "every generation below this one"
/// (`None`: every generation). A handle is spent for good.
pub fn spent_below(s: &SlotMeta) -> Option<u64> {
    match s.state { SlotState::Free | SlotState::Occupied => Some(s.generation), SlotState::Retired => None }
}
fn covers(wider: Option<u64>, than: Option<u64>) -> bool {
    match (wider, than) { (None, _) => true, (Some(_), None) => false, (Some(a), Some(b)) => a >= b }
}

/// Candidate 2, a law of one call over a richer view: no spent handle becomes issuable, and the freed one is spent.
pub fn spent_only_grows(before: &[SlotMeta], handle: &RawHandle, after: &[SlotMeta], out: &bool) -> bool {
    frees_exactly_this(before, handle, after, out)
        && before.len() == after.len()
        && before.iter().zip(after).all(|(b, a)| covers(spent_below(a), spent_below(b)))
        && (!*out || match spent_below(&after[handle.index]) { None => true, Some(g) => g > handle.generation })
}

/// Candidate 3, the observation that survives later operations: what is live now, and what each of the next `k`
/// allocations issues. Two tables with equal views for every `k` cannot be told apart by any later use.
pub fn liveness_and_next(slots: &[SlotMeta], k: usize) -> (Vec<(usize, u64)>, Vec<(usize, u64)>) {
    let (now, mut t) = (liveness(slots), slots.to_vec());
    let next = (0..k).map(|_| match alloc_slot(&mut t) { AllocAction::Reuse(h) | AllocAction::Push(h) => (h.index, h.generation) }).collect();
    (now, next)
}

// --- wrong versions of `free_slot` -----------------------------------------------------------------------------------

/// The mutant that w04:273 names: wrap the generation instead of retiring the slot.
pub fn wraps(slots: &mut [SlotMeta], h: RawHandle) -> bool {
    if h.generation == MAX && is_live(slots, h) {
        slots[h.index] = SlotMeta { state: SlotState::Free, generation: 0 };
        return true;
    }
    free_slot(slots, h)
}
/// Frees and leaves the generation alone: the very next allocation issues the freed handle again.
pub fn keeps_generation(slots: &mut [SlotMeta], h: RawHandle) -> bool {
    let live = is_live(slots, h);
    if live { slots[h.index].state = SlotState::Free; }
    live
}
/// Frees correctly and sets every other free slot back to generation 0.
pub fn resets_other_free_slots(slots: &mut [SlotMeta], h: RawHandle) -> bool {
    let live = free_slot(slots, h);
    for (i, s) in slots.iter_mut().enumerate() {
        if live && i != h.index && s.state == SlotState::Free { s.generation = 0; }
    }
    live
}
/// Raises by two: w04:271 says the law accepts it, and it keeps the promise.
pub fn raises_by_two(slots: &mut [SlotMeta], h: RawHandle) -> bool {
    let live = free_slot(slots, h);
    if live && slots[h.index].state == SlotState::Free && slots[h.index].generation < MAX { slots[h.index].generation += 1; }
    live
}
/// Never frees.
pub fn refuses(_: &mut [SlotMeta], _: RawHandle) -> bool { false }

pub const VERSIONS: [(&str, Free); 6] = [
    ("free_slot (shipped)", free_slot), ("wraps (the page's mutant)", wraps), ("keeps the generation", keeps_generation),
    ("resets other free slots", resets_other_free_slots), ("raises by two", raises_by_two), ("refuses", refuses),
];

// --- the bounded check -----------------------------------------------------------------------------------------------

/// Four generations stand for 2^64. "Every table of at most 4 slots" (w04:256) cannot be enumerated: w04:50 measures
/// size by length and nesting, and a table of one slot already has 3 * 2^64 values.
pub const GENERATIONS: [u64; 4] = [0, 1, MAX - 1, MAX];

pub fn tables(slots: usize) -> Vec<Table> {
    let one: Vec<SlotMeta> = [SlotState::Free, SlotState::Occupied, SlotState::Retired].into_iter()
        .flat_map(|state| GENERATIONS.map(|generation| SlotMeta { state, generation })).collect();
    let (mut all, mut last) = (vec![vec![]], vec![vec![]]);
    for _ in 0..slots {
        last = last.iter().flat_map(|t: &Table| one.iter().map(move |s| { let mut t = t.clone(); t.push(*s); t })).collect();
        all.extend(last.clone());
    }
    all
}
pub fn handles(slots: usize) -> Vec<RawHandle> {
    (0..=slots).flat_map(|index| GENERATIONS.map(|generation| RawHandle { index, generation })).collect()
}

pub type Law = fn(&[SlotMeta], &RawHandle, &[SlotMeta], &bool) -> bool;
/// The first input at which the law rejects this version, with its answer.
pub fn rejected(law: Law, free: Free, slots: usize) -> Option<(Table, RawHandle, Table, bool)> {
    tables(slots).into_iter().flat_map(|t| handles(slots).into_iter().map(move |h| (t.clone(), h))).find_map(|(t, h)| {
        let mut after = t.clone();
        let out = free(&mut after, h);
        (!law(&t, &h, &after, &out)).then_some((t, h, after, out))
    })
}
/// The first input at which this version and the shipped one look different through the observation.
pub fn told_apart(free: Free, slots: usize, k: usize) -> Option<(Table, RawHandle)> {
    tables(slots).into_iter().flat_map(|t| handles(slots).into_iter().map(move |h| (t.clone(), h))).find(|(t, h)| {
        let (mut a, mut b) = (t.clone(), t.clone());
        let (ra, rb) = (free(&mut a, *h), free_slot(&mut b, *h));
        ra != rb || liveness_and_next(&a, k) != liveness_and_next(&b, k)
    })
}

// --- the promise, over sequences -------------------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op { Alloc, Free(RawHandle) }

pub struct Explored { pub states: usize, pub broken: Option<(Vec<Op>, RawHandle)> }

/// Breadth first over every sequence of `Alloc` and `Free(h)`, `h` any handle that was ever issued in the run. The
/// start table carries its history: every generation below a slot's own was issued and freed before.
pub fn explore(start: &Table, free: Free, depth: usize) -> Explored {
    type Key = (Vec<(u8, u64)>, BTreeSet<(usize, u64)>, BTreeSet<(usize, u64)>);
    let key = |t: &Table, issued: &BTreeSet<_>, freed: &BTreeSet<_>| -> Key {
        (t.iter().map(|s| (s.state as u8, s.generation)).collect(), issued.clone(), freed.clone())
    };
    let history: Vec<u64> = start.iter().map(|s| s.generation).collect();
    let issued: BTreeSet<(usize, u64)> = liveness(start).into_iter().collect();
    let mut seen = BTreeSet::from([key(start, &issued, &BTreeSet::new())]);
    let mut queue = VecDeque::from([(start.clone(), issued, BTreeSet::new(), Vec::new())]);
    while let Some((t, issued, freed, ops)) = queue.pop_front() {
        let revived = liveness(&t).into_iter().find(|h| freed.contains(h) || history.get(h.0).is_some_and(|g| h.1 < *g));
        if let Some((index, generation)) = revived {
            return Explored { states: seen.len(), broken: Some((ops, RawHandle { index, generation })) };
        }
        if ops.len() == depth { continue }
        let frees = issued.iter().map(|&(index, generation)| Op::Free(RawHandle { index, generation }));
        for op in std::iter::once(Op::Alloc).chain(frees) {
            let (mut t, mut issued, mut freed, mut ops) = (t.clone(), issued.clone(), freed.clone(), ops.clone());
            match op {
                Op::Alloc => { let (AllocAction::Reuse(h) | AllocAction::Push(h)) = alloc_slot(&mut t); issued.insert((h.index, h.generation)); }
                Op::Free(h) => if free(&mut t, h) { freed.insert((h.index, h.generation)); },
            }
            ops.push(op);
            if seen.insert(key(&t, &issued, &freed)) { queue.push_back((t, issued, freed, ops)); }
        }
    }
    Explored { states: seen.len(), broken: None }
}
