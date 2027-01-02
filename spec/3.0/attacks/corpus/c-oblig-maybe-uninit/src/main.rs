//! Targets: Theorem C, obligation (page 3)
//! Shows: `MaybeUninit::new(tx)` is safe and never drops what it holds.
//! Why: the page lists `forget`, `ManuallyDrop::new`, `leak`, `Rc::new`, `Arc::new`. This is
//!   none of them, and the compiler drops nothing.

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

pub fn hide() {
    let _hidden = std::mem::MaybeUninit::new(Tx::begin());
}

fn main() {
    hide();
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
