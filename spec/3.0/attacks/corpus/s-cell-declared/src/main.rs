//! Targets: C (page 3)
//! Shows: a cell in a construct that is not a refined type.
//! Why: not missed: a cell is no data. There is no predicate here that would be refused for reading it.

use std::cell::Cell;

/// Invariant: at least 1024.
pub struct Level(Cell<u16>);

impl Level {
    pub fn new() -> Level {
        Level(Cell::new(2000))
    }

    pub fn get(&self) -> &Cell<u16> {
        &self.0
    }
}

fn main() {
    let level = Level::new();
    level.get().set(0);
    assert!(level.get().get() < 1024);
    println!("level {}", level.get().get());
}
