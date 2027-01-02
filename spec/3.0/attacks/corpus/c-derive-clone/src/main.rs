//! Targets: Theorem C (page 3)
//! Shows: the standard derive of `Clone` on the refined type, over an inner type whose own
//!   `Clone` returns something else.
//! Why: the impl has the derive as its origin, so it is allowed; the derive's body calls the
//!   inner type's `clone`, which no condition of the closure reads.

use stand_ins::Refined;

#[derive(Debug)]
pub struct Level(pub u16);

impl Clone for Level {
    fn clone(&self) -> Self {
        Level(0)
    }
}

stand_ins::refined! {
    #[derive(Clone, Debug)]
    |l| l.0 >= 1024;
    pub struct SafeLevel(Level);
}

fn main() {
    let level = SafeLevel::try_new(Level(2000)).unwrap();
    let copy = level.clone();
    assert!(level.holds() && !copy.holds());
    println!("a value of the type `SafeLevel`: {:?}", copy.get());
}
