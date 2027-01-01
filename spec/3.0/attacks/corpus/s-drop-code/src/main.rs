//! Targets: E3 and E4 (page 2)
//! Shows: drop code of a local that changes a global.
//! Why: not missed: the drop is an edge.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static N: AtomicU32 = AtomicU32::new(0);

struct Guard;

impl Drop for Guard {
    fn drop(&mut self) {
        N.fetch_add(1, Relaxed);
    }
}

pub fn f(x: u32) -> u32 {
    let _guard = Guard;
    x + f2()
}

fn f2() -> u32 {
    0
}

fn main() {
    f(1);
    assert_eq!(N.load(Relaxed), 1);
    println!("f(1) changed a global");
}
