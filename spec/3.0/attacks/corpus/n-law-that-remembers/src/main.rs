//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` accepts every answer, because it puts the answer away and takes it out again.
//! Why: nothing in the body leads from the answer to `want`. The way goes through a static.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static LAST: AtomicU32 = AtomicU32::new(0);

pub fn keep(out: u32) {
    LAST.store(out, Relaxed);
}

pub fn expected(_: u32) -> u32 {
    LAST.load(Relaxed)
}

pub fn is_the_input(x: &u32, out: &u32) -> bool {
    keep(*out);
    let want = expected(*x);
    *out == want
}

fn main() {
    for x in 0..50 {
        assert!(is_the_input(&x, &x) && is_the_input(&x, &(x + 1)));
    }
    println!("the law accepts every answer");
}
