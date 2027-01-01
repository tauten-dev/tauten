//! Targets: C, obligation (page 3)
//! Shows: an obligation given to a generic function that does nothing with it.
//! Why: not missed, if a generic function is read again for each type it is given. As written it has no obligation in it.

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

pub fn sink<X>(_x: X) {}

pub fn lose<Y>(_y: &Y) {
    sink(Tx::begin());
}

fn main() {
    lose(&0);
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
