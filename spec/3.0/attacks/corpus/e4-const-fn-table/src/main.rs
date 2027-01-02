//! Targets: E3 and E4 (page 2)
//! Shows: a dispatch table in a `const`: the function reached through it counts its calls in a
//!   global.
//! Why: the conversion of `ticket` to a pointer is in the body of a `const`, which is not an
//!   instance, so `reify` has no row and the call through the pointer has no target. Page 2
//!   draws an edge to the initializer of a global and none to that of a constant.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static ISSUED: AtomicU32 = AtomicU32::new(0);

fn double(x: u32) -> u32 {
    x * 2
}

fn ticket(x: u32) -> u32 {
    x + ISSUED.fetch_add(1, Relaxed)
}

const OPERATIONS: [fn(u32) -> u32; 2] = [double, ticket];

pub fn apply(operation: usize, x: u32) -> u32 {
    OPERATIONS[operation](x)
}

fn main() {
    let (first, second) = (apply(1, 10), apply(1, 10));
    assert_ne!(first, second);
    println!("apply(1, 10): {first} and {second}; double(1) = {}", double(1));
}
