//! Targets: C, obligation (page 3)
//! Shows: an obligation goes to whoever is behind a trait object.
//! Why: who gets it is not in the call. The function that loses it is found as well, since it is in the crate.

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

    pub fn commit(self) {
        FINISHED.fetch_add(1, Relaxed);
    }

    pub fn abandon(self) {
        FINISHED.fetch_add(1, Relaxed);
    }
}

pub trait Sink {
    fn take(&self, tx: Tx);
}

pub struct Nowhere;

impl Sink for Nowhere {
    fn take(&self, _tx: Tx) {}
}

pub fn give(sink: &dyn Sink) {
    sink.take(Tx::begin());
}

fn main() {
    give(&Nowhere);
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
