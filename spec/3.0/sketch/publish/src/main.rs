//! Prints the outcomes of example C. `check.sh` compares the output with the recorded one.
use sketch_publish::{explore::*, kernel::{self, *}, model::ModelDir};
use tauten::{Capability, named_only::NonEmpty};

fn show(v: &Value) -> String { v.as_ref().map_or("absent".into(), |b| format!("\"{}\"", String::from_utf8_lossy(b))) }

fn row<const V: u8>(what: &str) {
    for (shape, b) in [("1 command, 1 crash", Bound { commands: 1, crashes: 1, ..REQUIRED }), ("3 commands, 2 crashes", REQUIRED),
        ("3 commands, 2 kills", Bound { power: false, ..REQUIRED }), ("3 commands, no crash", Bound { crashes: 0, ..REQUIRED })] {
        print!("{what:<22} {shape:<22}");
        for (_, claim) in CLAIMS {
            let f = explore::<V>(claim, &b);
            print!(" {:<24}", f.broken.map_or(format!("holds ({})", f.states), |t| format!("BROKEN at depth {}", t.len() - 1)));
        }
        println!();
    }
}
fn trace<const V: u8>(title: &str, claim: Claim, b: &Bound) {
    println!("\n{title}");
    for (how, seen, durable) in explore::<V>(claim, b).broken.unwrap_or_default() {
        println!("  {how:<18} reader sees {:<8} durable {}", show(&seen), show(&durable));
    }
}

/// The table of w05:208-213: after each request, what a power loss can leave as `dst`.
fn table<const V: u8>(title: &str) {
    println!("\n{title}");
    let calm = Bound { commands: 1, crashes: 0, kill: false, power: false, failures: false, others: false };
    let mut c = next::<V>(&starts()[0], &calm).remove(0).1;
    while c.p != Pend::Off {
        let busy = matches!(c.p, Pend::Busy(_));
        let (how, n) = next::<V>(&c, &calm).remove(0);
        c = n;
        if busy {
            let NonEmpty(first, rest) = ModelDir::power(&c.w);
            let mut left: Vec<String> = std::iter::once(first).chain(rest).map(|w| show(&w.seen().content(&kernel::name("dst")))).collect();
            left.sort();
            left.dedup();
            println!("  after {how:<16} pending {:<2} a power loss leaves {}", c.w.pending.len(), left.join(" or "));
        }
    }
}

fn main() {
    println!("four starting directories; commands: publish bb, publish cc; failures of requests on; no other writer");
    print!("{:<22} {:<22}", "order of requests", "bound");
    for (name, _) in CLAIMS { print!(" {name:<24}"); }
    println!();
    row::<PAGE>("the page's");
    row::<NO_DATA_SYNC>("no sync of the data");
    row::<NO_ENTRY_SYNC>("no sync of entries");
    row::<RENAME_FIRST>("rename before sync");
    row::<SYNC_ENTRIES_FIRST>("sync entries first");

    let quiet_world = Bound { failures: false, ..REQUIRED };
    trace::<PAGE>("shortest run that breaks the page's claim, `old` as seen at the start of the command:", old_or_new_seen, &quiet_world);
    trace::<PAGE>("and with `old` as durable at the start of the command:", old_or_new_durable, &quiet_world);
    // The reported run: the first value must come back to a reader after the second command began.
    trace::<PAGE>("shortest run in which a reader sees neither old nor new after the second command began:",
        |c| c.g.new.as_ref().is_none_or(|new| c.seen() == c.g.saw || c.seen() == *new), &quiet_world);
    trace::<NO_DATA_SYNC>("no sync of the data, page's claim, one command:", old_or_new_seen, &Bound { commands: 1, ..quiet_world });
    trace::<NO_ENTRY_SYNC>("no sync of the entries, one command, acknowledged value lost:", acknowledged_or_later, &Bound { commands: 1, ..quiet_world });
    table::<PAGE>("the page's table, from \"aa\" publishing \"bb\":");
    table::<NO_DATA_SYNC>("the same without the sync of the data:");

    let (from, longest, published) = quiet::<PAGE>(&REQUIRED);
    println!("\nquiet progress: {from} distinct worlds with no process, longest quiet run {longest} transitions, every one ends published: {published}");
    let pending = explore_from::<PAGE>(start_with_a_pending_rename(), old_or_new_seen, &quiet_world);
    println!("from a directory with another program's rename pending, page's claim: {}", pending.broken.map_or("holds".into(), |t| format!("BROKEN at depth {}", t.len() - 1)));
    let other = explore::<PAGE>(whole, &Bound { others: true, commands: 1, crashes: 0, ..quiet_world });
    println!("with another writer and no assumption, `whole`: {}", other.broken.map_or("holds".into(), |t| format!("BROKEN at depth {}", t.len() - 1)));
}
