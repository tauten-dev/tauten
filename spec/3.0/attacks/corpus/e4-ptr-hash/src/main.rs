//! Targets: E4 (page 2)
//! Shows: hashing a pointer gives two hashes for equal values.
//! Why: not missed: `Hash` for pointers goes through a `Transmute` of the address.

use std::hash::{DefaultHasher, Hash, Hasher};

pub fn bucket(a: &u8) -> u64 {
    let mut h = DefaultHasher::new();
    std::ptr::from_ref(a).hash(&mut h);
    h.finish()
}

fn main() {
    let x = [7, 7];
    assert_eq!(x[0], x[1]);
    assert_ne!(bucket(&x[0]), bucket(&x[1]));
    println!("equal arguments 7 and 7: two hashes");
}
