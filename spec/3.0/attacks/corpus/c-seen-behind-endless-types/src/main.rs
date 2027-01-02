//! Targets: C (page 3)
//! Shows: an operation shows the value to another function between two changes.
//! Why: it is shown in a struct. Beside it stands a type whose types inside have no end, so a rule stops before it sees the
//!   value. What it did not look at it has to refuse.

/// The types inside have no end.
pub enum Nested<T: 'static> {
    One(T),
    Two(&'static Nested<(T, T)>),
}

/// Invariant: the first is not greater than the second.
pub struct Span(u32, u32);

pub struct Shown<'a> {
    pub span: &'a Span,
    pub beside: Nested<bool>,
}

pub fn is_backwards(s: Shown<'_>) -> bool {
    s.span.0 > s.span.1
}

impl Span {
    pub fn new() -> Span {
        Span(1, 2)
    }

    pub fn shift(&mut self) -> bool {
        self.0 = 9;
        let seen = is_backwards(Shown { span: self, beside: Nested::One(true) });
        self.1 = 10;
        seen
    }
}

fn main() {
    let mut span = Span::new();
    assert!(span.shift() && span.0 <= span.1);
    println!("`is_backwards`, outside the construct, was given a `Span` from 9 to 2");
}
