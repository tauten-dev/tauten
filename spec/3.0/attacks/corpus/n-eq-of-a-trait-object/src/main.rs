//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` accepts two answers, because its `==` compares what is behind two trait objects.
//! Why: the `==` of a `Box` is the library's. The one of the trait object is the product's, and compares the names only.

pub trait Shape {
    fn name(&self) -> &'static str;
    fn size(&self) -> u32;
}

impl PartialEq for dyn Shape {
    fn eq(&self, other: &Self) -> bool {
        self.name() == other.name()
    }
}

pub struct Square(u32);

impl Shape for Square {
    fn name(&self) -> &'static str {
        "square"
    }
    fn size(&self) -> u32 {
        self.0
    }
}

pub fn square(x: u32) -> Box<dyn Shape> {
    Box::new(Square(x))
}

pub fn square_after_a_commit(x: u32) -> Box<dyn Shape> {
    Box::new(Square(x / 2))
}

pub fn is_the_square(x: u32, out: &Box<dyn Shape>) -> bool {
    *out == square(x)
}

fn main() {
    let (one, other) = (square(4), square_after_a_commit(4));
    assert!(is_the_square(4, &one) && is_the_square(4, &other));
    assert_ne!(one.size(), other.size());
    println!("two functions with different answers satisfy one \"determining\" law");
}
