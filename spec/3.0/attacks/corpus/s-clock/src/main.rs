//! Targets: E3 and E4 (page 2)
//! Shows: the clock.
//! Why: not missed: no body, so `unknown`, or the entry's `clock`.

use std::time::Instant;

pub fn f(_: u32) -> Instant {
    Instant::now()
}

fn main() {
    assert_ne!(f(1), f(1));
    println!("f(1) has two answers");
}
