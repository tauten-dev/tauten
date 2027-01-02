//! Targets: C, obligation (page 3)
//! Shows: an obligation is made and never ends.
//! Why: it is forgotten inside a struct. Beside it stands a type with so many types inside that a rule stops before
//!   it sees the obligation. What it did not look at it has to refuse.

use wide::{Only, Wide};

/// An obligation: every value must end in `commit`.
pub struct Tx;

/// As the macro of the library writes it, so that the compiler keeps the places where a value ends.
impl Drop for Tx {
    fn drop(&mut self) {
        panic!("no value ends here");
    }
}

impl Tx {
    pub fn commit(self) {
        std::mem::forget(self);
    }
}

pub struct Pack {
    pub tx: Tx,
    pub beside: Wide,
}

pub fn lose() {
    std::mem::forget(Pack { tx: Tx, beside: Wide::only() });
}

fn main() {
    lose();
    println!("an obligation was made, and nothing finished it");
}
