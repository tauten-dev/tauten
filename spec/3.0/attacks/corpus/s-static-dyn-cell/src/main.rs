//! Targets: E3 and E4 (page 2)
//! Shows: a global of type `&dyn Counter` with an atomic behind it: two calls, two answers.
//! Why: not missed, by a narrow margin: `part` ends at the trait object, so this global shows
//!   no cell. But the compiler refuses a cell in a temporary here (E0492), so the cell is a
//!   second global, and the edge to the first one's initializer reaches it.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

trait Counter {
    fn next(&self) -> u32;
}

struct Atomic(AtomicU32);

impl Counter for Atomic {
    fn next(&self) -> u32 {
        self.0.fetch_add(1, Relaxed)
    }
}

static STORE: Atomic = Atomic(AtomicU32::new(0));
static IDS: &(dyn Counter + Sync) = &STORE;

pub fn next_id() -> u32 {
    IDS.next()
}

fn main() {
    let (first, second) = (next_id(), next_id());
    assert_ne!(first, second);
    println!("next_id(): {first} and {second}");
}
