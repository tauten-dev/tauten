//! Targets: C (page 3)
//! Shows: an operation in which the end of another value runs between two changes, and cannot see the value.
//! Why: that value has a part whose own drop code could see one. It stands in a `ManuallyDrop`, so its drop code does not run,
//!   and the rule has to know that.
use std::mem::ManuallyDrop;

/// Invariant: the first is not greater than the second.
pub struct Span(u32, u32);

pub struct Last(pub Option<&'static Span>);

impl Drop for Last {
    fn drop(&mut self) {
        if let Some(s) = self.0 {
            assert!(s.0 <= s.1);
        }
    }
}

pub struct Ends(pub u32);

impl Drop for Ends {
    fn drop(&mut self) {}
}

pub struct Beside(pub Ends, pub ManuallyDrop<Last>);

impl Span {
    pub fn new() -> Span {
        Span(1, 2)
    }

    pub fn shift(&mut self) {
        let beside = Beside(Ends(1), ManuallyDrop::new(Last(None)));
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
