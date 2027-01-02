//! Targets: Rule I3 (page 5)
//! Shows: a function that is called through a pointer, and the pointer stands in a constant.
//! Why: the place where the function becomes a pointer is in the body of the constant, and no body that runs has it.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static RUNS: AtomicU32 = AtomicU32::new(0);

pub fn act() {
    RUNS.fetch_add(1, Relaxed);
}

const TABLE: [fn(); 1] = [act];

fn main() {
    for f in TABLE {
        f();
    }
    assert!(RUNS.load(Relaxed) == 1);
    println!("`act` ran");
}
