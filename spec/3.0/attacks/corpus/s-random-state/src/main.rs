//! Targets: E3 and E4 (page 2)
//! Shows: a hash with a fresh random seed.
//! Why: not missed: the seed comes from a function without a body.

use std::hash::{BuildHasher, RandomState};

pub fn f(x: u32) -> u64 {
    RandomState::new().hash_one(x)
}

fn main() {
    assert_ne!(f(1), f(1));
    println!("f(1) has two answers");
}
