//! Targets: Theorem C, obligation (page 3)
//! Shows: an obligation captured by a callback that is never called.
//! Why: not missed if the rows cover the drop code in a trait object's table: there the
//!   closure's field is dropped as a `Tx`. The same row is there when the callback is always
//!   called, so the rule refuses every callback that holds an obligation.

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

pub fn schedule() -> Box<dyn FnOnce()> {
    let tx = Tx::begin();
    Box::new(move || tx.commit())
}

pub fn cancel(job: Box<dyn FnOnce()>) {
    drop(job);
}

fn main() {
    cancel(schedule());
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
