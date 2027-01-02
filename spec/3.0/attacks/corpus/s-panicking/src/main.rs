//! Targets: E3 and E4 (page 2)
//! Shows: `std::thread::panicking()`, which drop code asks.
//! Why: not missed: its body reads a global counter of the standard library.

pub fn f(_: u32) -> bool {
    std::thread::panicking()
}

use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

static DURING: AtomicBool = AtomicBool::new(false);

struct Asks;

impl Drop for Asks {
    fn drop(&mut self) {
        DURING.store(f(1), Relaxed);
    }
}

fn main() {
    let _ = std::panic::catch_unwind(|| {
        let _asks = Asks;
        panic!("on purpose");
    });
    assert_ne!(DURING.load(Relaxed), f(1));
    println!("f(1) has two answers");
}
