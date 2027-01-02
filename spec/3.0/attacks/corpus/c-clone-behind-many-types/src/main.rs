//! Targets: Theorem C (page 3)
//! Shows: the standard derive of `Clone` on a construct builds a value that breaks its invariant.
//! Why: one part has a `Clone` that returns something else. Beside it stands a type with so many types inside that a rule stops
//!   looking. What it did not look at it has to refuse.
use wide::{Only, Wide};

#[derive(Debug)]
pub struct Level(pub u16);

impl Clone for Level {
    fn clone(&self) -> Self {
        Level(0)
    }
}

#[derive(Clone)]
pub struct Inside(Level, Wide);

/// Invariant: at least 1024.
#[derive(Clone)]
pub struct SafeLevel(Inside);

impl SafeLevel {
    pub fn new(n: u16) -> Option<SafeLevel> {
        if n >= 1024 { Some(SafeLevel(Inside(Level(n), Wide::only()))) } else { None }
    }

    pub fn get(&self) -> u16 {
        self.0.0.0
    }
}

fn main() {
    let level = SafeLevel::new(2000).unwrap();
    assert!(level.get() == 2000 && level.clone().get() == 0);
    println!("a `SafeLevel` of 0");
}
