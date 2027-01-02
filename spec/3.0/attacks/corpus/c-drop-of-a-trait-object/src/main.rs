//! Targets: C (page 3)
//! Shows: the end of another value runs between two changes of an operation.
//! Why: the value is a trait object, and its type hides whose code that is.
use std::cell::Cell;
use std::rc::Rc;

/// Invariant: the first is not greater than the second.
pub struct Span(u32, u32);

impl Span {
    pub fn new() -> Span {
        Span(1, 2)
    }

    pub fn shift(&mut self, beside: Box<dyn Guest>) {
        self.0 = 9;
        {
            let _ends_here = beside;
        }
        self.1 = 10;
    }
}

pub trait Guest {}

pub struct Bell(Rc<Cell<u32>>);

impl Guest for Bell {}
impl Drop for Bell {
    fn drop(&mut self) {
        self.0.set(1);
    }
}

fn main() {
    let rung = Rc::new(Cell::new(0));
    let mut span = Span::new();
    span.shift(Box::new(Bell(rung.clone())));
    assert!(rung.get() == 1 && span.0 <= span.1);
    println!("not shown: the code of the guest runs in between, and has no way to this span");
    std::process::exit(3);
}
