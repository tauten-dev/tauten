//! Targets: C, obligation (page 3)
//! Shows: a function of the standard library loses obligations that an iterator of the product hands out.
//! Why: `count` is given the iterator, which owns no obligation. What it drops is `I::Item`.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static ENDED: AtomicU32 = AtomicU32::new(0);
static FINISHED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `commit`.
pub struct Tx;

/// As the macro of the library writes it, so that the compiler keeps the places where a value ends.
impl Drop for Tx {
    fn drop(&mut self) {
        ENDED.fetch_add(1, Relaxed);
    }
}

impl Tx {
    pub fn commit(self) {
        FINISHED.fetch_add(1, Relaxed);
    }
}

pub struct Open(u32);

impl Iterator for Open {
    type Item = Tx;
    fn next(&mut self) -> Option<Tx> {
        if self.0 == 0 {
            return None;
        }
        self.0 -= 1;
        Some(Tx)
    }
}

pub fn how_many(open: Open) -> usize {
    open.count()
}

/// The same behind a trait object, which says what it hands out.
pub fn how_many_hidden(open: Box<dyn Iterator<Item = Tx>>) -> bool {
    open.last().is_some()
}

fn main() {
    assert_eq!(how_many(Open(3)), 3);
    assert!(ENDED.load(Relaxed) == 3 && FINISHED.load(Relaxed) == 0);
    println!("three obligations were made, and they ended without a finisher");
}
