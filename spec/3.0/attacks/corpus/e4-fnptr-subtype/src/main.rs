//! Targets: E3 (page 2)
//! Shows: a function pointer made at the type `for<'a> fn(&'a u32) -> u32` and called at the
//!   type `fn(&'static u32) -> u32`.
//! Why: the two are different types to the compiler, and page 1 joins on equality of types
//!   (ID1): the call has no target. The cast between them is `Subtype`, which has no row.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static ISSUED: AtomicU32 = AtomicU32::new(0);

fn ticket(x: &u32) -> u32 {
    x + ISSUED.fetch_add(1, Relaxed)
}

pub fn stamp() -> u32 {
    let any: for<'a> fn(&'a u32) -> u32 = ticket;
    let fixed: fn(&'static u32) -> u32 = any;
    fixed(&10)
}

fn main() {
    let (first, second) = (stamp(), stamp());
    assert_ne!(first, second);
    println!("stamp(): {first} and {second}");
}
