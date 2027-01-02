//! Prints what each law and each exploration says. `check.sh` compares the output with the recorded one.
use sketch_pool::*;
use tauten_pool_kernel::{RawHandle, SlotMeta, SlotState, free_slot, is_live};

fn show(o: bool) -> &'static str { if o { "rejects" } else { "ACCEPTS" } }

fn main() {
    println!("single calls: {} tables of at most 2 slots, {} handles each, generations 0, 1, MAX-1, MAX", tables(2).len(), handles(2).len());
    println!("{:<27} {:<10} {:<22} {:<16} {:<22} next 2 allocations", "version of free_slot", "page's law", "1: dead after 1 alloc", "2: spent grows", "same live set as shipped");
    for (name, free) in VERSIONS {
        println!("{name:<27} {:<10} {:<22} {:<16} {:<22} {}",
            show(rejected(frees_exactly_this, free, 2).is_some()),
            show(rejected(freed_stays_dead_after_one_alloc, free, 2).is_some()),
            show(rejected(spent_only_grows, free, 2).is_some()),
            if told_apart(free, 2, 0).is_none() { "same" } else { "differs" },
            if told_apart(free, 2, 2).is_none() { "same" } else { "differs" });
    }
    let (t, h) = (vec![SlotMeta { generation: MAX, state: SlotState::Occupied }], RawHandle { index: 0, generation: MAX });
    for (name, free) in [("shipped", free_slot as Free), ("wraps", wraps)] {
        let mut after = t.clone();
        let out = free(&mut after, h);
        println!("the page's witness, {name}: {:?} -> {:?}, live {:?}, law {}", t[0].state, after[0], liveness(&after), frees_exactly_this(&t, &h, &after, &out));
    }
    println!("\nsequences: every run of alloc and free; promise: a freed handle is never live again");
    let starts = [("empty", vec![], 7), ("one slot, occupied at MAX", t, 5),
        ("one slot, occupied at MAX-1", vec![SlotMeta { generation: MAX - 1, state: SlotState::Occupied }], 5),
        ("free at 1, occupied at 0", vec![SlotMeta { generation: 1, state: SlotState::Free }, SlotMeta { generation: 0, state: SlotState::Occupied }], 5)];
    for (start, table, depth) in starts {
        println!("from {start}, depth {depth}:");
        for (name, free) in VERSIONS {
            let e = explore(&table, free, depth);
            match e.broken {
                None => println!("  {name:<27} holds, {} states", e.states),
                Some((ops, h)) => println!("  {name:<27} BROKEN at depth {}: {ops:?} revives ({}, {})", ops.len(), h.index, h.generation),
            }
        }
    }

    println!("\ncases of is_live: what it answers, and every answer that its law accepts there");
    for (name, case) in [("live()", live()), ("stale()", stale())] {
        println!("case {name}: answers {}, accepted {:?}", is_live(&case.0, case.1), accepted(&case));
    }
    println!("\nthe relation `spent`, one law of one call for each operation, on the same tables");
    for (name, free) in VERSIONS {
        println!("free, {name}: {}", show(rejected(spent_only_grows, free, 2).is_some()));
    }
    for (name, alloc) in ALLOCS {
        println!("alloc, {name}: {}", show(alloc_rejected(alloc, 2).is_some()));
    }
    let (a, b) = liveness_is_lost(2).expect("two tables");
    println!("equal live sets, and not after one alloc: {a:?} and {b:?}");
}
