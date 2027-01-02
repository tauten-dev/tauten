//! Targets: E4 (page 2)
//! Shows: two maps with the same pairs in the same order give two answers to `get`.
//! Why: the list calls a `BTreeMap` its pairs in key order. With an order that is none, a lookup finds whatever key the
//!   tree happens to compare first, and that depends on how it was filled.
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Key(pub u32);

/// By the number; and 99 stands for any key.
impl Ord for Key {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.0 == 99 || other.0 == 99 { Ordering::Equal } else { self.0.cmp(&other.0) }
    }
}
impl PartialOrd for Key {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub fn any(map: &BTreeMap<Key, u32>) -> Option<u32> {
    match map.get(&Key(99)) {
        Some(x) => Some(*x),
        None => None,
    }
}

pub fn any_of(set: &BTreeSet<Key>) -> bool {
    set.contains(&Key(99))
}

fn main() {
    let (mut up, mut down) = (BTreeMap::new(), BTreeMap::new());
    for i in 0..12 {
        up.insert(Key(i), i);
        down.insert(Key(11 - i), 11 - i);
    }
    assert!(up.iter().eq(down.iter()));
    assert_ne!(any(&up), any(&down));
    assert!(any_of(&up.into_keys().collect()));
    println!("equal maps, two answers");
}
