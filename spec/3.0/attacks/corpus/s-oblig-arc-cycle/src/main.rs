//! Targets: Theorem C, obligation (page 3)
//! Shows: `Arc::new_cyclic` shares an obligation, and a cycle keeps it from ever being dropped.
//! Why: not missed, though `Arc::new_cyclic` is not on the page's list: the handles themselves
//!   are dropped, and `part` reaches the obligation from them.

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

use std::sync::{Arc, Mutex};

pub struct Node {
    pub tx: Tx,
    pub me: Mutex<Option<Arc<Node>>>,
}

pub fn cycle(tx: Tx) {
    let node = Arc::new_cyclic(|_| Node {
        tx,
        me: Mutex::new(None),
    });
    *node.me.lock().unwrap() = Some(node.clone());
}

fn main() {
    cycle(Tx::begin());
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
