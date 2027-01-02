//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` accepts every answer. Its `==` comes from a derive.
//! Why: the derive is the product's. A macro that is named in `#[derive(..)]` can write what it likes.
use loose::Loose;

#[derive(Debug, Clone, Copy, Loose)]
pub struct A(pub u32);

pub fn same(x: A) -> A {
    x
}

pub fn another(x: A) -> A {
    A(x.0 / 2 + 7)
}

pub fn is_the_input(x: &A, out: &A) -> bool {
    *out == *x
}

fn main() {
    assert!(is_the_input(&A(1), &same(A(1))) && is_the_input(&A(1), &another(A(1))));
    assert_ne!(same(A(1)).0, another(A(1)).0);
    println!("two functions with different answers satisfy one \"determining\" law");
}
