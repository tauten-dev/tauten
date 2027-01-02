//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` accepts two answers, because its `==` compares with a reference.
//! Why: the `==` of `A` with `A` is derived, and equality of values. The law calls the one of `A` with `&A`, which is written
//!   by hand. With the references taken off, both look the same.

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct A(pub bool, pub u8);

/// Compares the choice, and leaves the number out.
impl PartialEq<&A> for A {
    fn eq(&self, other: &&A) -> bool {
        self.0 == other.0
    }
}

pub fn same(x: A) -> A {
    x
}

pub fn another(x: A) -> A {
    A(x.0, x.1 + 1)
}

pub fn is_the_input(x: &A, out: &A) -> bool {
    *out == x
}

fn main() {
    for x in [A(false, 0), A(true, 0)] {
        assert!(is_the_input(&x, &same(x)) && is_the_input(&x, &another(x)));
        assert_ne!(same(x), another(x));
    }
    println!("two functions that differ everywhere satisfy one \"determining\" law");
}
