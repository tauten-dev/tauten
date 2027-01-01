//! Targets: Theorem C (page 3)
//! Shows: the constructor builds an invalid value, shows it to another function, repairs it and
//!   returns it.
//! Why: every row of `make` is inside the constructor and what it returns is valid. The proof
//!   speaks of the moment of return; a reference leaves before that, and no rule reads where a
//!   reference to a T goes.

use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

static SAW_INVALID: AtomicBool = AtomicBool::new(false);

/// Invariant: `up` is true.
pub struct Ready {
    up: bool,
}

pub fn announce(r: &Ready) {
    if !r.up {
        SAW_INVALID.store(true, Relaxed);
    }
}

impl Ready {
    pub fn open() -> Ready {
        let mut r = Ready { up: false };
        announce(&r);
        r.up = true;
        r
    }
}

fn main() {
    assert!(Ready::open().up);
    assert!(SAW_INVALID.load(Relaxed));
    println!("`announce`, outside the constructor, was given a `Ready` that is not up");
}
