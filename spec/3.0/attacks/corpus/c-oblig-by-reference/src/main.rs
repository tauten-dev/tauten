//! Targets: C, obligation (page 3)
//! Shows: a function of the standard library loses obligations that an iterator of the product hands out.
//! Why: the iterator is implemented on a reference to a type of the product, and not on the type.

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

impl Iterator for &mut Open {
    type Item = Tx;
    fn next(&mut self) -> Option<Tx> {
        if self.0 == 0 {
            return None;
        }
        self.0 -= 1;
        Some(Tx)
    }
}

pub fn how_many(open: &mut Open) -> usize {
    open.count()
}

fn main() {
    assert_eq!(how_many(&mut Open(3)), 3);
    assert!(ENDED.load(Relaxed) == 3 && FINISHED.load(Relaxed) == 0);
    println!("three obligations were made, and they ended without a finisher");
}
