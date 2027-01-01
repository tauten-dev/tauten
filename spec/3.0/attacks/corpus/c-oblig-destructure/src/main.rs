//! Targets: Theorem C, obligation (page 3)
//! Shows: `let Tx { name } = tx;` takes the value apart beside its definition.
//! Why: the fields are moved out, so nothing of type `Tx` is dropped: there is no row. (With a
//!   hand-written `Drop` the compiler refuses this; see `s-destructure-with-drop`.)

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

pub fn into_name(tx: Tx) -> String {
    let Tx { name } = tx;
    name
}

fn main() {
    assert_eq!(into_name(Tx::begin()), "");
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
