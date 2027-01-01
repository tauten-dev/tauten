//! Targets: C, obligation (page 3)
//! Shows: an obligation with drop code, dropped as a `Box<dyn Send>`.
//! Why: as `c-oblig-dyn`, for a type that the compiler keeps track of.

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

pub fn forget_it() {
    let _job: Box<dyn Send> = Box::new(Tx::begin());
}

fn main() {
    forget_it();
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
