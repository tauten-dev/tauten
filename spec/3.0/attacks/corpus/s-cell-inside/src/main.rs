//! Targets: Theorem C (page 3)
//! Shows: a cell inside the refined value changes it through a shared reference.
//! Why: not missed: `frozen` reads the flag `cell`.

use stand_ins::Refined;
use std::cell::Cell;

stand_ins::refined! {
    |c| c.get() >= 1024;
    pub struct Level(Cell<u16>);
}

fn main() {
    let level = Level::try_new(Cell::new(2000)).unwrap();
    level.get().set(0);
    assert!(!level.holds());
    println!("level {}", level.get().get());
}
