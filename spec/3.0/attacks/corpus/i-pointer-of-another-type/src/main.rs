//! Targets: Rule I3 (page 5)
//! Shows: a function becomes a pointer of one type, and is called through a pointer of another, to which the first one converts.
//! Why: a rule that looks for the targets of a call by the type of the pointer finds none.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static RUNS: AtomicU32 = AtomicU32::new(0);

pub fn act(_: &u8) {
    RUNS.fetch_add(1, Relaxed);
}

fn through(f: unsafe fn(&'static u8)) {
    // SAFETY: what is given below is a safe function.
    unsafe { f(&7) }
}

fn main() {
    let f: fn(&u8) = act;
    through(f);
    assert!(RUNS.load(Relaxed) == 1);
    println!("`act` ran");
}
