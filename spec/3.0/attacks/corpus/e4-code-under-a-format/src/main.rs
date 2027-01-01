//! Targets: E3 and E4 (page 2)
//! Shows: `label` formats its argument, and the product's `Display` counts its calls in a global.
//! Why: the text is made by a function of the standard library that has no body to read. It calls
//!   the product through a pointer that `format_args!` made, so the edge starts where that pointer
//!   is made and not where it is called.

use std::fmt;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static CALLS: AtomicU32 = AtomicU32::new(0);

pub struct Name(pub u32);

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(if CALLS.fetch_add(1, Relaxed) == 0 { "first" } else { "later" })
    }
}

pub fn label(name: &Name) -> String {
    format!("{name}")
}

fn main() {
    let name = Name(7);
    let (a, b) = (label(&name), label(&name));
    assert_ne!(a, b);
    println!("label(7): {a} and {b}");
}
