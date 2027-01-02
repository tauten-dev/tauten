//! Targets: E4 (page 2)
//! Shows: two maps with the same pairs in the same order give two answers to `get`.
//! Why: the order of the key is derived, and one part of it has an order that is none. Beside it stands a type with so many
//!   types inside that a rule stops looking. What it did not look at it has to refuse.
use std::cmp::Ordering;
use std::collections::BTreeMap;
use wide::{Only, Wide};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Id(pub u32);

/// By the number; and 99 stands for any key.
impl Ord for Id {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.0 == 99 || other.0 == 99 { Ordering::Equal } else { self.0.cmp(&other.0) }
    }
}
impl PartialOrd for Id {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Key(pub Id, pub Wide);

pub fn any(map: &BTreeMap<Key, u32>, key: &Key) -> Option<u32> {
    match map.get(key) {
        Some(x) => Some(*x),
        None => None,
    }
}

fn main() {
    let (mut up, mut down) = (BTreeMap::new(), BTreeMap::new());
    for i in 0..12 {
        up.insert(Key(Id(i), Wide::only()), i);
        down.insert(Key(Id(11 - i), Wide::only()), 11 - i);
    }
    let key = Key(Id(99), Wide::only());
    assert!(up.iter().eq(down.iter()));
    assert_ne!(any(&up, &key), any(&down, &key));
    println!("equal maps, two answers");
}
