//! Targets: C (page 3)
//! Shows: an operation in which drop code of the product runs between two changes, and cannot see the value.
//! Why: the opposite direction: a value that ends while another one is open is no reason to refuse.

/// Invariant: the first is not greater than the second.
pub struct Span(u32, u32);

/// Counts down in a place of its own when it ends.
pub struct Left<'a>(&'a mut u32);

impl Drop for Left<'_> {
    fn drop(&mut self) {
        *self.0 = 0;
    }
}

impl Span {
    pub fn new() -> Span {
        Span(1, 2)
    }

    pub fn shift(&mut self) -> u32 {
        let mut left = 7;
        let guard = Left(&mut left);
        self.0 = 9;
        {
            let _ends_here = guard;
        }
        self.1 = 10;
        left
    }
}

fn main() {
    let mut span = Span::new();
    if span.shift() == 0 && span.0 <= span.1 {
        println!("not shown: the drop code that runs in between has no way to the span");
        std::process::exit(3);
    }
}
