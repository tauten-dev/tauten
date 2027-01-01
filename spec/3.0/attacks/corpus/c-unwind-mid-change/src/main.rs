//! Targets: Theorem C (page 3)
//! Shows: an operation pushes and then sorts; the element's comparison panics; the caller
//!   catches the panic and holds an unsorted list.
//! Why: the operation was shown to return a valid value whenever it returns. It did not return,
//!   and the value outlived it. The page's rule on unwinding is about obligations only.

use std::cmp::Ordering;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[derive(PartialEq, Debug)]
pub struct Reading(pub f64);

impl Reading {
    fn order(&self, other: &Self) -> Ordering {
        self.0.partial_cmp(&other.0).expect("a number")
    }
}

/// Invariant: in ascending order.
pub struct Ascending(Vec<Reading>);

impl Ascending {
    pub fn new() -> Self {
        Ascending(Vec::new())
    }

    pub fn insert(&mut self, r: Reading) {
        self.0.push(r);
        self.0.sort_by(Reading::order);
    }

    pub fn get(&self) -> &[Reading] {
        &self.0
    }
}

fn main() {
    let mut list = Ascending::new();
    list.insert(Reading(5.0));
    let result = catch_unwind(AssertUnwindSafe(|| list.insert(Reading(f64::NAN))));
    assert!(result.is_err());
    assert!(!list.get().is_sorted_by(|a, b| a.0 <= b.0));
    println!("after the panic: {:?}", list.get());
}
