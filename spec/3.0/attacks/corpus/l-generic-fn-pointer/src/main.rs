//! Targets: Lemma 10.4 (page 10) and E4 (page 2)
//! Shows: the same, with a function pointer that the program above made and the library calls.
//! Why: this is the lemma word for word: a function value that was not made in the function's
//!   crate or below it.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static CALLS: AtomicU32 = AtomicU32::new(0);

fn count(x: u32) -> u32 {
    x + CALLS.fetch_add(1, Relaxed)
}

struct Above;

impl l_generic_fn_pointer::Provider for Above {
    fn operation() -> fn(u32) -> u32 {
        count
    }
}

fn main() {
    let (first, second) = (
        l_generic_fn_pointer::decide::<Above>(1),
        l_generic_fn_pointer::decide::<Above>(1),
    );
    assert_ne!(first, second);
    println!("decide(1): {first} and {second}");
}
