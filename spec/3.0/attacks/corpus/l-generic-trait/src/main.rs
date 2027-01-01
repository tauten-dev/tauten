//! Targets: Lemma 10.4 (page 10) and E4 (page 2)
//! Shows: a function of kernel shape in a library runs code of the program above it, which
//!   changes a global.
//! Why: its types show no parameter, since `P` is in neither. The call is to a method of `P`;
//!   which function that is, the library cannot know when it is compiled.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static CALLS: AtomicU32 = AtomicU32::new(0);

struct Counting;

impl l_generic_trait::Policy for Counting {
    fn run(x: u32) -> u32 {
        x + CALLS.fetch_add(1, Relaxed)
    }
}

fn main() {
    let (first, second) = (
        l_generic_trait::decide::<Counting>(1),
        l_generic_trait::decide::<Counting>(1),
    );
    assert_ne!(first, second);
    println!("decide(1): {first} and {second}");
}
