//! Targets: C, obligation (page 3)
//! Shows: a finisher that finishes nothing.
//! Why: the rule asks that a value is moved into a finisher. What the finisher does with it, the rule does not ask.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static SAVED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `commit`, which saves it.
pub struct Tx {
    pub amount: u32,
}

/// As the macro of the library writes it, so that the compiler keeps the places where a value ends.
impl Drop for Tx {
    fn drop(&mut self) {}
}

impl Tx {
    pub fn commit(self) {}
}

pub fn pay(amount: u32) {
    Tx { amount }.commit();
}

fn main() {
    pay(7);
    assert_eq!(SAVED.load(Relaxed), 0);
    println!("a payment was committed, and nothing was saved");
}
