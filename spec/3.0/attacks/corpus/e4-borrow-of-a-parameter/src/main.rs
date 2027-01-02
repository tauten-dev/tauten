//! Targets: E4 (page 2)
//! Shows: two maps with the same pairs give two answers to one lookup.
//! Why: the key is a parameter, and how it is borrowed is known only where somebody fills it in: here by one part of it, after
//!   which the keys are not ordered.
use e4_borrow_of_a_parameter::of_kind;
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

fn main() {
    let (mut up, mut down) = (BTreeMap::new(), BTreeMap::new());
    for i in 0..12 {
        up.insert(Key { at: i, kind: 7 }, i);
        down.insert(Key { at: 11 - i, kind: 7 }, 11 - i);
    }
    assert!(up.iter().eq(down.iter()));
    assert_ne!(of_kind(&up, &7), of_kind(&down, &7));
    println!("equal maps, two answers");
}
