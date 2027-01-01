//! Targets: E3 and E4 (page 2)
//! Shows: a `const` with an atomic inside.
//! Why: the theorem holds: every use is a fresh value. The program exits with "not shown".

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[allow(clippy::declare_interior_mutable_const)]
const N: AtomicU32 = AtomicU32::new(0);

#[allow(const_item_interior_mutations, clippy::borrow_interior_mutable_const)]
pub fn f(x: u32) -> u32 {
    x + N.fetch_add(1, Relaxed)
}

fn main() {
    if f(1) == f(1) {
        println!("not shown: equal arguments, equal answers");
        std::process::exit(3);
    }
}
