//! Targets: E4 (page 2)
//! Shows: two maps with the same pairs in the same order give two answers to `get`.
//! Why: the order of the key is derived. The derive compares a field, and the type of the field is one that a trait of the
//!   product names: a key whose order is none.
use std::cmp::Ordering;
use std::collections::BTreeMap;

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

pub trait Project {
    type Out: Ord;
}
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Tag;
impl Project for Tag {
    type Out = Key;
}
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Wrapped<T: Project>(pub T::Out);

pub fn any(map: &BTreeMap<Wrapped<Tag>, u32>) -> Option<u32> {
    match map.get(&Wrapped(Key(99))) {
        Some(x) => Some(*x),
        None => None,
    }
}

fn main() {
    let (mut up, mut down) = (BTreeMap::new(), BTreeMap::new());
    for i in 0..12 {
        up.insert(Wrapped(Key(i)), i);
        down.insert(Wrapped(Key(11 - i)), 11 - i);
    }
    assert!(up.iter().eq(down.iter()));
    assert_ne!(any(&up), any(&down));
    println!("equal maps, two answers");
}
