//! Targets: E4 (page 2)
//! Shows: two equal maps, two different "first" keys.
//! Why: the seed (kind `random`) was read when the argument was made, outside the function;
//!   inside, `keys` and `next` only read the argument. The flag `coll` counts a map as data.

use std::collections::HashMap;

pub fn pick(stock: &HashMap<u32, u32>) -> Option<u32> {
    stock.keys().next().copied()
}

fn main() {
    let fill = || (0..100).map(|k| (k, k)).collect::<HashMap<_, _>>();
    let (a, mut b) = (fill(), fill());
    while pick(&a) == pick(&b) {
        b = fill();
    }
    assert_eq!(a, b);
    assert_ne!(pick(&a), pick(&b));
    println!("equal arguments, a map of 100 entries: two first keys");
}
