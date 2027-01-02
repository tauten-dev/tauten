//! Targets: C, obligation (page 3)
//! Shows: a loop over an iterator of the product that hands out obligations, and finishes each.
//! Why: the opposite direction: an iterator of obligations is no loss as long as the loop finishes what it is given.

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

pub fn finish_all(open: Open) {
    for tx in open {
        tx.commit();
    }
}

fn main() {
    finish_all(Open(3));
    if FINISHED.load(Relaxed) == 3 {
        println!("not shown: each of the three is finished");
        std::process::exit(3);
    }
}
