//! Targets: Rule B (page 3)
//! Shows: the event of a kernel carries a bare number of a process.
//! Why: not missed: an event comes from outside like a command.

use b_event_payload::{Event, ended};

fn main() {
    assert!(ended(&Event::Ended(0)));
    println!("a process 0 came in");
}
