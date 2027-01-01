//! Targets: E3 and E4 (page 2)
//! Shows: a counter in a global atomic.
//! Why: not missed: the global contains a cell.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static N: AtomicU32 = AtomicU32::new(0);

pub fn f(x: u32) -> u32 {
    x ^ N.fetch_add(1, Relaxed)
}

fn main() {
    assert_ne!(f(1), f(1));
    println!("f(1) has two answers");
}
