//! Targets: C (page 3)
//! Shows: an operation in which the end of another value runs between two changes, and cannot see the value.
//! Why: the type of that value has more parts than a rule reads. What it did not read it has to refuse.

type Two<T> = (T, T);
type Large = Two<Two<Two<Two<Two<Two<Two<Two<Two<Two<Two<String>>>>>>>>>>>;

/// Invariant: the first is not greater than the second.
pub struct Span(u32, u32);

impl Span {
    pub fn new() -> Span {
        Span(1, 2)
    }

    pub fn shift(&mut self) {
        let beside: Vec<Large> = Vec::new();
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
        println!("not shown: the end of an empty list has no way to the span");
        std::process::exit(3);
    }
}
