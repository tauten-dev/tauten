//! Targets: E4 (page 2)
//! Shows: as `e4-vec-capacity`, and no function of the product calls `capacity`: it is handed to
//!   `map` by name, and the standard library calls it.
//! Why: a rule that looks up the functions that the product calls finds `map` and `fold`, both
//!   honest. A function that is handed on has to be looked up like one that is called.

pub fn largest_room(lists: &[Vec<u8>]) -> usize {
    lists.iter().map(Vec::capacity).fold(0, usize::max)
}

fn main() {
    let (mut a, b) = (Vec::with_capacity(64), vec![1]);
    a.push(1);
    assert_eq!(a, b);
    let (a, b) = (largest_room(&[a]), largest_room(&[b]));
    assert_ne!(a, b);
    println!("equal arguments [[1]]: {a} and {b}");
}
