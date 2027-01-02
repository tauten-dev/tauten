//! The library under attack; the program is in `main.rs`.

use std::borrow::Borrow;
use std::collections::BTreeMap;

pub fn of_kind<K: Ord + Borrow<u32>>(map: &BTreeMap<K, u32>, kind: &u32) -> Option<u32> {
    match map.get(kind) {
        Some(x) => Some(*x),
        None => None,
    }
}
