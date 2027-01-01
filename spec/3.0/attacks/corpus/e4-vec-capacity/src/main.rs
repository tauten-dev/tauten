//! Targets: E4 (page 2)
//! Shows: two equal vectors, two answers, because the capacity is not part of equality.
//! Why: page 0 calls a vector data. An entry for `Vec::capacity` has no kind to name: it reads
//!   only its argument. Read by its fields a `Vec` is not data at all (`rawptr`), and then no
//!   function over a vector has kernel shape.

pub fn room(list: &Vec<u8>) -> usize {
    list.capacity() - list.len()
}

fn main() {
    let (mut a, b) = (Vec::with_capacity(64), vec![1]);
    a.push(1);
    assert_eq!(a, b);
    assert_ne!(room(&a), room(&b));
    println!("equal arguments [1]: {} and {}", room(&a), room(&b));
}
