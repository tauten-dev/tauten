//! Targets: C (page 3)
//! Shows: an operation shows the value to another function between two changes.
//! Why: both changes are in the operation, and when it returns the value is valid. Nothing in between can panic.

/// Invariant: the first is not greater than the second.
pub struct Span(u32, u32);

pub fn is_backwards(s: &Span) -> bool {
    s.0 > s.1
}

impl Span {
    pub fn new() -> Span {
        Span(1, 2)
    }

    pub fn shift(&mut self) -> bool {
        self.0 = 9;
        let seen = is_backwards(self);
        self.1 = 10;
        seen
    }
}

fn main() {
    let mut span = Span::new();
    assert!(span.shift() && !is_backwards(&span));
    println!("`is_backwards`, outside the construct, was given a `Span` from 9 to 2");
}
