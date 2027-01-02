//! Control of C2. What each function is to get stands in its name: `must_refuse_*` or `may_accept_*`. The functions hold no
//! construct, no type and no signature that the rules refuse by themselves, so the answer is about the library below them.
//! `name_*` calls one function that `entries.tsv` refuses by name.
#![allow(clippy::all)]
use std::cmp::Reverse;
use std::hash::{BuildHasher, RandomState};

/// Where a value lies: `subslice_range` takes both addresses, through `as_ptr` and `addr`.
pub fn must_refuse_address(all: &[u32], part: &[u32]) -> bool { all.subslice_range(part).is_some() }

/// The number that decides in which order a hash map hands out its entries; another one in each run.
pub fn must_refuse_hash_order(x: u32) -> u64 { RandomState::new().hash_one(x) }

/// Two references to equal values: the same address or not.
pub fn must_refuse_pointer_equality(a: &u32, b: &u32) -> bool { std::ptr::eq(a, b) }

/// A collection that is filled through three adapters and a set with an order of its own in each run.
pub fn must_refuse_hash_set(all: &[u32]) -> Vec<u32> {
    all.iter().copied().collect::<std::collections::HashSet<u32>>().into_iter().collect()
}

/// `max` of the library, over `Ord::max`, over the comparison of two numbers.
pub fn may_accept_max(a: u32, b: u32) -> u32 { std::cmp::max(a, b) }

/// An `Option` through three functions of it.
pub fn may_accept_option(a: Option<u32>) -> bool { a.filter(|n| *n > 3).or(Some(4)).is_some_and(|n| n < 9) }

/// The comparison of two options, over that of what is in them, over that of the numbers.
pub fn may_accept_nested(a: Option<Option<u32>>, b: Option<Option<u32>>) -> bool { a == b }

/// The same order twice, turned round twice: three functions of the library, and no line has any of the two outer ones.
pub fn may_accept_reverse(a: u32, b: u32) -> bool { Reverse(Reverse(a)) < Reverse(Reverse(b)) }

pub fn name_capacity(v: &Vec<u32>) -> usize { v.capacity() }
pub fn name_eq(a: &u32, b: &u32) -> bool { std::ptr::eq(a, b) }
pub fn name_addr_eq(a: &u32, b: &u32) -> bool { std::ptr::addr_eq(a, b) }
pub fn name_as_ptr(v: &[u32]) -> bool { v.as_ptr().is_null() }
pub fn name_as_ptr_range(v: &[u32]) -> bool { v.as_ptr_range().start.is_null() }
pub fn name_as_slices(v: &std::collections::VecDeque<u32>) -> usize { v.as_slices().0.len() }
pub fn name_hash_keys(v: &std::collections::HashMap<u32, u32>) -> Option<&u32> { v.keys().next() }
pub fn name_to_bits(v: f32) -> u32 { v.to_bits() }
pub fn name_new_pointer(v: &u32) -> String { format!("{v:p}") }
pub fn name_set_hook() { std::panic::set_hook(Box::new(|_| ())) }
pub fn name_take_hook() { drop(std::panic::take_hook()) }

/// Measurement 5: a field behind a `Box`, and nothing else.
pub struct Held {
    pub number: u32,
}
pub fn field_of_a_box(b: &Box<Held>) -> u32 { b.number }
/// The same, and a reference to it.
pub fn reference_into_a_box(b: &Box<Held>) -> &u32 { &b.number }
