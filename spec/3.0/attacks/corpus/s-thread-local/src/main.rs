//! Targets: E3 and E4 (page 2)
//! Shows: a counter in a thread-local.
//! Why: not missed: the access reads through a raw pointer and a function pointer, `unknown`.
//!   An audited entry for `LocalKey::with` has to say `state`: no row of the product shows a
//!   global.

use std::cell::Cell;

thread_local! {
    static N: Cell<u32> = const { Cell::new(0) };
}

pub fn f(x: u32) -> u32 {
    N.with(|n| {
        n.set(n.get() + 1);
        x + n.get()
    })
}

fn main() {
    assert_ne!(f(1), f(1));
    println!("f(1) has two answers");
}
