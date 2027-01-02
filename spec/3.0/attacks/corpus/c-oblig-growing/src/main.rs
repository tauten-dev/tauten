//! Targets: C, obligation (page 3)
//! Shows: an obligation is lost in a function that calls itself with a larger type each time.
//! Why: its instances have no end. The one that forgets the obligation does so for a type that lies past any limit.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static BEGUN: AtomicU32 = AtomicU32::new(0);
static FINISHED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `commit` or `abandon`.
pub struct Tx {
    pub name: String,
}

/// As the macro of the library writes it, so that the compiler keeps the places where a value ends.
impl Drop for Tx {
    fn drop(&mut self) {}
}

impl Tx {
    pub fn begin() -> Tx {
        BEGUN.fetch_add(1, Relaxed);
        Tx { name: String::new() }
    }

    pub fn commit(self) {
        FINISHED.fetch_add(1, Relaxed);
    }

    pub fn abandon(self) {
        FINISHED.fetch_add(1, Relaxed);
    }
}

/// Hands it on to itself, and at last forgets it when the type has grown.
pub fn pass<T: Copy>(tx: Tx, n: u32, x: T) {
    if size_of::<T>() > 4096 {
        std::mem::forget(tx);
    } else if n == 0 {
        tx.commit();
    } else {
        pass(tx, n - 1, (x, x));
    }
}

#[inline]
pub fn give(n: u32) {
    pass(Tx::begin(), n, 1u8);
}

fn main() {
    println!("not shown: the compiler builds no program that calls `give`");
    std::process::exit(3);
}
