//! Prints the outcomes of example C. `check.sh` compares the output with the recorded one.
use sketch_publish::{explore::*, kernel::*, model::{DST, Dir}};
use std::process::ExitCode;

fn show(v: &Value) -> String { v.as_ref().map_or("absent".into(), |b| format!("\"{}\"", String::from_utf8_lossy(b))) }

fn old_row(what: &str, v: &Version) {
    for (shape, b) in [("1 command, 1 crash", Bound { commands: 1, crashes: 1, ..OLD_SHAPE }), ("3 commands, 2 crashes", OLD_SHAPE),
        ("3 commands, 2 kills", Bound { power: false, ..OLD_SHAPE }), ("3 commands, no crash", Bound { crashes: 0, ..OLD_SHAPE })] {
        print!("{what:<22} {shape:<22}");
        for (_, claim) in OLD_CLAIMS { print!(" {:<24}", old(v, settled_starts(), claim, &b)); }
        println!();
    }
}
fn old(v: &Version, from: Vec<Dir>, claim: Claim<Ghost>, b: &Bound) -> String {
    let e = explore(v, from, &[claim], b, true);
    e.broken[0].map_or(format!("holds ({})", e.nodes.len()), |at| format!("BROKEN at depth {}", e.trace(at).len() - 1))
}
fn trace<H: Memory>(title: &str, v: &Version, from: Vec<Dir>, claim: Claim<H>, b: &Bound) {
    println!("\n{title}");
    let e = explore(v, from, &[claim], b, true);
    for (how, seen, durable) in e.broken[0].map(|at| e.trace(at)).unwrap_or_default() {
        println!("  {how:<18} reader sees {:<8} durable {}", show(&seen), show(&durable));
    }
}

/// After each request that is answered, what a power loss can leave as `dst`.
fn table(title: &str, v: &Version) {
    println!("\n{title}");
    let calm = Bound { commands: 1, ..CALM };
    let begin = Config::<Ghost>::start(settled_starts().remove(0));
    let mut c = next(v, &begin, &calm).remove(0).1;
    while c.p != Pend::Off {
        let busy = matches!(c.p, Pend::Busy(_));
        let (how, n) = quiet(v, &c, &calm).remove(0);
        c = n;
        if busy && matches!(c.p, Pend::Idle(_)) {
            let mut left: Vec<String> = c.w.after(DST).iter().map(show).collect();
            left.sort();
            println!("  after {how:<16} pending {:<2} a power loss leaves {}", c.w.pending.len(), left.join(" or "));
        }
    }
}

/// Large enough for every mutant.
const SMALL: Bound = Bound { commands: 2, crashes: 1, ..REQUIRED };

/// One line for a kernel under the present claims, and whether exactly the named claims reject it.
fn row(what: &str, v: &Version, b: &Bound, rejected_by: &[&str]) -> (bool, String, Explored<History>) {
    let e = explore(v, starts(), &CLAIMS.map(|c| c.1), b, false);
    let (mut by, mut line) = (vec![], format!("{what:<32}"));
    for ((name, _), broken) in CLAIMS.iter().zip(&e.broken) {
        let said = broken.map_or("holds".into(), |at| format!("RED at {}+{}", e.nodes[at].0.commands, e.nodes[at].0.crashes));
        if broken.is_some() { by.push(*name); }
        line += &format!(" {name} {said:<11}");
    }
    let (worlds, _, missed) = p4(v, &e);
    if missed.is_some() { by.push("P4"); }
    line += &format!(" P4 {:<6} configurations {}, worlds {worlds}\n", if missed.is_some() { "RED" } else { "holds" }, e.nodes.len());
    (by == rejected_by, line, e)
}

fn main() -> ExitCode {
    println!("four starting directories; commands: publish bb, publish cc; failures of requests on; no other writer");
    print!("{:<22} {:<22}", "order of requests", "bound");
    for (name, _) in OLD_CLAIMS { print!(" {name:<24}"); }
    println!();
    old_row("the page's", &PAGE);
    old_row("no sync of the data", &NO_DATA_SYNC);
    old_row("no sync of entries", &NO_ENTRY_SYNC);
    old_row("rename before sync", &RENAME_FIRST);
    old_row("sync entries first", &SYNC_ENTRIES_FIRST);

    let quiet_world = Bound { failures: false, ..OLD_SHAPE };
    let one = Bound { commands: 1, ..quiet_world };
    trace("shortest run that breaks the page's claim, `old` as seen at the start of the command:", &PAGE, settled_starts(), old_or_new_seen, &quiet_world);
    trace("and with `old` as durable at the start of the command:", &PAGE, settled_starts(), old_or_new_durable, &quiet_world);
    // The reported run: the first value must come back to a reader after the second command began.
    trace::<Ghost>("shortest run in which a reader sees neither old nor new after the second command began:", &PAGE, settled_starts(),
        |c, _| c.h.new.as_ref().is_none_or(|new| c.seen() == c.h.saw || c.seen() == *new), &quiet_world);
    trace("no sync of the data, page's claim, one command:", &NO_DATA_SYNC, settled_starts(), old_or_new_seen, &one);
    trace("no sync of the entries, one command, acknowledged value lost:", &NO_ENTRY_SYNC, settled_starts(), acknowledged_or_later, &one);
    table("the page's table, from \"aa\" publishing \"bb\":", &PAGE);
    table("the same without the sync of the data:", &NO_DATA_SYNC);

    let (from, longest, published) = old_progress(&PAGE, &OLD_SHAPE);
    println!("\nquiet progress: {from} distinct worlds with no process, longest quiet run {longest} transitions, every one ends published: {published}");
    println!("from a directory with another program's rename pending, page's claim: {}", old(&PAGE, vec![start_with_a_pending_rename()], old_or_new_seen, &quiet_world));
    let other = Bound { others: true, commands: 1, crashes: 0, ..quiet_world };
    println!("with another writer and no assumption, `whole`: {}", old(&PAGE, settled_starts(), whole, &other));

    // Above: the first design and its controls. Below: the kernel and the claims as they are now.
    println!("\nnow: {} starting directories; the kernel over 3 commands and 2 crashes, its mutants over 2 and 1; a request may fail before or after its move; `RED at c+x` is after c commands and x crashes", starts().len());
    let (ok, line, e) = row("now: the kernel", &PUBLISHER, &REQUIRED, &[]);
    print!("{line}");
    let mut right = ok;
    for (what, v, rejected_by) in &MUTANTS {
        let (ok, line, _) = row(&format!("now: {what}"), v, &SMALL, rejected_by);
        print!("{line}");
        right &= ok;
    }
    println!("now: every version is rejected by the claims named for it, and by no other: {right}");

    let s = shape(&PUBLISHER, &e, &REQUIRED);
    println!("now: required shape: a crash at {} of {} kinds of point in the first command, at {} in the second; a third command ran to its end: {}; runs cut short: {}",
        s.cut[0], s.points, s.cut[1], s.third_ended, s.stuck);
    let rest = rest(&PUBLISHER, &e, &REQUIRED);
    println!("now: rest: from each of {} configurations the longest quiet run has {} transitions", e.nodes.len(), rest.map_or("no bound on its".into(), |n| n.to_string()));
    let (worlds, longest, missed) = p4(&PUBLISHER, &e);
    println!("now: goal: from each of {worlds} worlds with no process a command ends published within {longest} transitions: {}", missed.is_none());
    let reused = |v: &Version, from| {
        let e = explore(v, vec![from], &CLAIMS.map(|c| c.1), &SMALL, false);
        CLAIMS.iter().zip(&e.broken).map(|(c, b)| format!("{} {}", c.0, if b.is_some() { "RED" } else { "holds" })).collect::<Vec<_>>().join(", ")
    };
    for (what, from) in [("another rename onto dst is pending", start_with_a_pending_rename as fn() -> Dir), ("a rename of dst to tmp is pending", start_with_dst_renamed_to_tmp),
        ("tmp and dst are one file", start_with_one_file_under_both_names)] {
        println!("now: start, {what}: opened by name {}; created exclusively {}", reused(&PAGE, from()), reused(&PUBLISHER, from()));
    }
    let other = explore(&PUBLISHER, starts(), &[p1 as Claim<History>], &Bound { others: true, commands: 1, crashes: 0, ..REQUIRED }, true);
    println!("now: without the assumption \"no other writer\": P1 {}", if other.broken[0].is_some() { "RED" } else { "holds" });

    let one = Bound { commands: 1, failures: false, late_failures: false, ..REQUIRED };
    trace("now: the run that breaks the kernel that opens tmp by name, when a rename of dst to tmp is pending:", &PAGE, vec![start_with_dst_renamed_to_tmp()], p2, &one);
    table("now: the table, from \"aa\" publishing \"bb\":", &PUBLISHER);
    let whole_shape = s.cut == [s.points; 2] && s.third_ended && s.stuck == 0;
    if right && whole_shape && rest.is_some() && missed.is_none() { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
