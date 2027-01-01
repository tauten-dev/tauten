//! Targets: Theorem C (page 3)
//! Shows: `Ordered<T>([T; 2])` is frozen as written; `Ordered<Cell<u8>>` changes through a
//!   shared reference.
//! Why: `frozen` asks about the flags `cell` and `rawptr`. The definition has the flag `param`,
//!   which it does not ask about, and the instantiation may be in another crate. (A refined
//!   type escapes this: its predicate must have kernel shape, which refuses `param`.)

use std::cell::Cell;

/// Invariant: the first is not greater than the second.
pub struct Ordered<T>([T; 2]);

impl<T: Ord> Ordered<T> {
    pub fn new(a: T, b: T) -> Option<Self> {
        if a <= b { Some(Ordered([a, b])) } else { None }
    }

    pub fn get(&self) -> &[T; 2] {
        &self.0
    }
}

pub fn nudge(pair: &Ordered<Cell<u8>>) {
    pair.get()[0].set(9);
}

fn main() {
    let pair = Ordered::new(Cell::new(1), Cell::new(2)).unwrap();
    nudge(&pair);
    assert!(pair.get()[0] > pair.get()[1]);
    println!("an `Ordered`: {:?}", pair.get());
}
