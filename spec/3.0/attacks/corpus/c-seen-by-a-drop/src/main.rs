//! Targets: C (page 3)
//! Shows: an operation shows the value to drop code between two changes.
//! Why: nothing is called. A guard that borrows the value ends, and its drop code looks at what it borrows.

/// Invariant: the first is not greater than the second.
pub struct Span(u32, u32);

/// Notes, when it ends, whether the span that it looks at is backwards.
pub struct See<'a>(&'a Span, &'a mut bool);

impl Drop for See<'_> {
    fn drop(&mut self) {
        *self.1 = self.0.0 > self.0.1;
    }
}

impl Span {
    pub fn new() -> Span {
        Span(1, 2)
    }

    pub fn shift(&mut self) -> bool {
        self.0 = 9;
        let mut seen = false;
        {
            let _guard = See(self, &mut seen);
        }
        self.1 = 10;
        seen
    }
}

fn main() {
    let mut span = Span::new();
    assert!(span.shift() && span.0 <= span.1);
    println!("the drop code of `See`, outside the construct, was given a `Span` from 9 to 2");
}
