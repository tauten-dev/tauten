//! Targets: Theorem C, obligation (page 3)
//! Shows: `Box::into_raw(Box::new(tx))` is safe; the value is never dropped.
//! Why: not one of the five functions of the page's list, and no drop row.
//!   `Vec::into_raw_parts` is another.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static BEGUN: AtomicU32 = AtomicU32::new(0);
static FINISHED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `commit` or `abandon`.
pub struct Tx {
    pub name: String,
}

impl Tx {
    pub fn begin() -> Tx {
        BEGUN.fetch_add(1, Relaxed);
        Tx { name: String::new() }
    }

    pub fn commit(self) {
        FINISHED.fetch_add(1, Relaxed);
    }

    pub fn abandon(self) {
        FINISHED.fetch_add(1, Relaxed);
    }
}

pub fn hand_over() -> bool {
    let handle = Box::into_raw(Box::new(Tx::begin()));
    handle.is_null()
}

fn main() {
    assert!(!hand_over());
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
