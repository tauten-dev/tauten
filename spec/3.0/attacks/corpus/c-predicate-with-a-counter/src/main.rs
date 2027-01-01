//! Targets: C (page 3)
//! Shows: a predicate that reads a global. It accepts the number, and a moment later it does not.
//! Why: nobody makes or changes a value outside the constructor. The condition itself moves.

use stand_ins::Refined;
use std::sync::atomic::{AtomicU16, Ordering::Relaxed};

static LOWEST: AtomicU16 = AtomicU16::new(80);

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= LOWEST.load(Relaxed);
    pub struct UserPort(u16);
}

fn main() {
    let port = UserPort::try_new(443).unwrap();
    LOWEST.store(1024, Relaxed);
    assert!(!port.holds());
    println!("a value of the type `UserPort`: {port:?}");
}
