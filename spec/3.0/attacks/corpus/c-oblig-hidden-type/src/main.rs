//! Targets: C, obligation (page 3)
//! Shows: an obligation is lost under the type `impl Sized`.
//! Why: the caller is not told the type of what it holds. The compiler knows it.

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

pub fn begin() -> impl Sized {
    Tx
}

pub fn lose() {
    let _x = begin();
}

fn main() {
    lose();
    assert!(ENDED.load(Relaxed) == 1 && FINISHED.load(Relaxed) == 0);
    println!("one obligation was made, and it ended without a finisher");
}
