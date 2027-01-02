//! Targets: C (page 3)
//! Shows: an operation in which the end of another value runs between two changes, and cannot see the value.
//! Why: the type of that value holds a larger type of the same name, and so on without end, behind `ManuallyDrop`. The
//!   compiler drops none of these. A rule that goes through them all never stops.

use std::mem::ManuallyDrop;

/// Invariant: the first is not greater than the second.
pub struct Span(u32, u32);

pub struct Grow<T>(pub T, pub Option<ManuallyDrop<Box<Grow<[T; 1]>>>>);

impl<T> Drop for Grow<T> {
    fn drop(&mut self) {}
}

impl Span {
    pub fn new() -> Span {
        Span(1, 2)
    }

    pub fn shift(&mut self) {
        let beside = Grow(1u8, None);
        self.0 = 9;
        {
            let _ends_here = beside;
        }
        self.1 = 10;
    }
}

fn main() {
    let mut span = Span::new();
    span.shift();
    if span.0 <= span.1 {
        println!("not shown: the drop code that runs in between has no way to the span");
        std::process::exit(3);
    }
}
