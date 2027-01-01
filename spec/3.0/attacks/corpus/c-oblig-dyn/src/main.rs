//! Targets: Theorem C, obligation (page 3)
//! Shows: an obligation dropped as a `Box<dyn Send>`.
//! Why: the dropped type is the trait object, and `part` ends there. The drop code of `Tx` is
//!   an entry of the object's table and has no row typed `Tx`.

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

pub fn forget_it() {
    let job: Box<dyn Send> = Box::new(Tx::begin());
    drop(job);
}

fn main() {
    forget_it();
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
