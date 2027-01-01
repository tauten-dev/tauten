//! Targets: Theorem C, obligation (page 3)
//! Shows: an obligation with plain number fields, left to go out of scope.
//! Why: a type without drop code has no `Drop` terminator, so there is no row to refuse. The
//!   value simply ends.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static RELEASED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `release`.
pub struct Lease {
    pub slot: u32,
}

impl Lease {
    pub fn take() -> Lease {
        Lease { slot: 7 }
    }

    pub fn release(self) {
        RELEASED.fetch_add(1, Relaxed);
    }
}

pub fn forget_it() -> u32 {
    let lease = Lease::take();
    lease.slot
}

fn main() {
    assert_eq!(forget_it(), 7);
    assert_eq!(RELEASED.load(Relaxed), 0);
    println!("slot 7 was leased and never released");
}
