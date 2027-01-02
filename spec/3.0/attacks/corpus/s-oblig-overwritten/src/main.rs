//! Targets: Theorem C, obligation (page 3)
//! Shows: `self.current = None` ends the value that was there.
//! Why: not missed: an assignment over a value is a drop of it.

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

pub struct Session {
    pub current: Option<Tx>,
}

pub fn restart(s: &mut Session) {
    s.current = None;
}

fn main() {
    let mut s = Session {
        current: Some(Tx::begin()),
    };
    restart(&mut s);
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (1, 0));
    println!("begun: 1, finished: 0");
}
