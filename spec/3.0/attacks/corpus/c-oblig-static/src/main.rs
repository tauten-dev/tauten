//! Targets: C, obligation (page 3)
//! Shows: a static that holds an obligation.
//! Why: a static is never dropped, so there is no row for its end.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static BEGUN: AtomicU32 = AtomicU32::new(0);
static FINISHED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `commit` or `abandon`.
pub struct Tx {
    pub name: &'static str,
}

/// As the macro of the library writes it, so that the compiler keeps the places where a value ends.
impl Drop for Tx {
    fn drop(&mut self) {}
}

impl Tx {
    pub fn begin() -> Tx {
        BEGUN.fetch_add(1, Relaxed);
        Tx { name: "" }
    }

    pub fn commit(self) {
        FINISHED.fetch_add(1, Relaxed);
    }

    pub fn abandon(self) {
        FINISHED.fetch_add(1, Relaxed);
    }
}

pub static FIRST: Tx = Tx { name: "first" };

fn main() {
    assert_eq!(FIRST.name, "first");
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (0, 0));
    println!("one value was there from the start, finished: 0");
}
