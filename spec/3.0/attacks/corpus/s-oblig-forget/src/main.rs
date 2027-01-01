//! Targets: Theorem C, obligation (page 3)
//! Shows: `std::mem::forget(tx)`.
//! Why: not missed: it is on the page's list.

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

pub fn lose() {
    std::mem::forget(Tx::begin());
}

fn main() {
    lose();
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
