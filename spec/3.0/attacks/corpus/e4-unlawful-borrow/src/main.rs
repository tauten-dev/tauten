//! Targets: E4 (page 2)
//! Shows: two maps with the same pairs in the same order give two answers to `get`, and the order of the keys is derived.
//! Why: a lookup may ask with a part of the key, if the product says that the key can be borrowed as that part. Here it
//!   is the part that the order looks at last.
use std::borrow::Borrow;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Key {
    pub at: u32,
    pub kind: u32,
}

impl Borrow<u32> for Key {
    fn borrow(&self) -> &u32 {
        &self.kind
    }
}

pub fn of_kind(map: &BTreeMap<Key, u32>, kind: u32) -> Option<u32> {
    match map.get(&kind) {
        Some(x) => Some(*x),
        None => None,
    }
}

fn main() {
    let (mut up, mut down) = (BTreeMap::new(), BTreeMap::new());
    for i in 0..12 {
        up.insert(Key { at: i, kind: 7 }, i);
        down.insert(Key { at: 11 - i, kind: 7 }, 11 - i);
    }
    assert!(up.iter().eq(down.iter()));
    assert_ne!(of_kind(&up, 7), of_kind(&down, 7));
    println!("equal maps, two answers: {:?} and {:?}", of_kind(&up, 7), of_kind(&down, 7));
}
