//! Targets: C (page 3)
//! Shows: as `c-generic-cell`, with a constructor that only moves what it is given.
//! Why: in `c-generic-cell` the drop code of the open type is refused as well. Here only the open parameter is left.

use std::cell::Cell;

/// Invariant: the first is not greater than the second.
pub struct Ordered<T>([T; 2]);

impl<T: Ord> Ordered<T> {
    pub fn new(pair: [T; 2]) -> Result<Self, [T; 2]> {
        if pair[0] <= pair[1] { Ok(Ordered(pair)) } else { Err(pair) }
    }

    pub fn get(&self) -> &[T; 2] {
        &self.0
    }
}

fn main() {
    let pair = Ordered::new([Cell::new(1), Cell::new(2)]).unwrap();
    pair.get()[0].set(9);
    assert!(pair.get()[0] > pair.get()[1]);
    println!("an `Ordered`: {:?}", pair.get());
}
