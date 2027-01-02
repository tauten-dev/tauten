//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` refuses the input itself, which is the one answer that it asks for.
//! Why: the `==` of a map looks each key up by its hash, and the map's hasher gives another one each time.

use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

static MADE: AtomicU64 = AtomicU64::new(0);

/// Each hasher that it makes starts from another number.
#[derive(Default, Clone)]
pub struct Own;

pub struct Another(u64);

impl BuildHasher for Own {
    type Hasher = Another;
    fn build_hasher(&self) -> Another {
        Another(MADE.fetch_add(1, Relaxed).wrapping_mul(0x9e37_79b9_7f4a_7c15))
    }
}

impl Hasher for Another {
    fn write(&mut self, _bytes: &[u8]) {}
    fn finish(&self) -> u64 {
        self.0
    }
}

pub fn same(x: HashMap<u8, u8, Own>) -> HashMap<u8, u8, Own> {
    x
}

pub fn is_the_input(x: &HashMap<u8, u8, Own>, out: &HashMap<u8, u8, Own>) -> bool {
    *out == *x
}

fn main() {
    let x: HashMap<u8, u8, Own> = (0..100).map(|k| (k, k)).collect();
    assert!(!is_the_input(&x, &same(x.clone())) && !is_the_input(&x, &x));
    println!("no answer satisfies the law, and the input is not equal to itself");
}
