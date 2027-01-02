//! Targets: C, obligation (page 3)
//! Shows: a generic function that loses an obligation, whose type it knows only as `A::Out`.
//! Why: as it is written, the function holds an `A::Out`, which is no obligation. It is given `M`, which owns none.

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

pub trait Make {
    type Out;
    fn make() -> Self::Out;
}

pub struct M;

impl Make for M {
    type Out = Tx;
    fn make() -> Tx {
        Tx
    }
}

pub fn lose<A: Make>() {
    let _x = A::make();
}

fn main() {
    lose::<M>();
    assert!(ENDED.load(Relaxed) == 1 && FINISHED.load(Relaxed) == 0);
    println!("one obligation was made, and it ended without a finisher");
}
