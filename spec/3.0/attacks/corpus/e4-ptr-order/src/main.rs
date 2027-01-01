//! Targets: E4 (page 2)
//! Shows: `before` orders two equal values by where they lie, so swapping equal arguments
//!   changes the answer.
//! Why: no call at all: `&raw const (*_1)` and then `Lt` on two raw pointers; neither is an
//!   operation of page 1, 1.3.

pub fn before(a: &u32, b: &u32) -> bool {
    (a as *const u32) < (b as *const u32)
}

fn main() {
    let x = [7, 7];
    assert_eq!((&x[0], &x[1]), (&x[1], &x[0]));
    assert_ne!(before(&x[0], &x[1]), before(&x[1], &x[0]));
    println!("equal arguments (7, 7): true once, false once");
}
