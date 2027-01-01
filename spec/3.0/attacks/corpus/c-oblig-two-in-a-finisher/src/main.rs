//! Targets: C, obligation (page 3)
//! Shows: a finisher that takes a second obligation and finishes one.
//! Why: the rule does not look into a finisher.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static BEGUN: AtomicU32 = AtomicU32::new(0);
static FINISHED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `commit` or `abandon`.
pub struct Tx {
    pub name: String,
}

/// As the macro of the library writes it, so that the compiler keeps the places where a value ends.
impl Drop for Tx {
    fn drop(&mut self) {}
}

impl Tx {
    pub fn begin() -> Tx {
        BEGUN.fetch_add(1, Relaxed);
        Tx { name: String::new() }
    }

    pub fn commit(self, _and: Option<Tx>) {
        FINISHED.fetch_add(1, Relaxed);
    }

    pub fn abandon(self) {
        FINISHED.fetch_add(1, Relaxed);
    }
}

pub fn pay() {
    Tx::begin().commit(Some(Tx::begin()));
}

fn main() {
    pay();
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (2, 1));
    println!("begun: 2, finished: 1");
}
