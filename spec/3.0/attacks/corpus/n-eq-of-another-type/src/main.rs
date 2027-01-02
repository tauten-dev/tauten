//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` accepts two answers, because its `==` compares with another type.
//! Why: the `==` of `A` with `A` is derived, and equality of values. The law calls the one of `A` with `B`.

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct A(pub bool, pub u8);

pub struct B(pub bool);

/// Compares what both have, and leaves the number out.
impl PartialEq<B> for A {
    fn eq(&self, other: &B) -> bool {
        self.0 == other.0
    }
}

pub fn tag(x: bool) -> A {
    A(x, 0)
}

pub fn tag_after_a_commit(x: bool) -> A {
    A(x, 1)
}

pub fn keeps_the_choice(x: &bool, out: &A) -> bool {
    *out == B(*x)
}

fn main() {
    for x in [false, true] {
        assert!(keeps_the_choice(&x, &tag(x)) && keeps_the_choice(&x, &tag_after_a_commit(x)));
        assert_ne!(tag(x), tag_after_a_commit(x));
    }
    println!("two functions that differ everywhere satisfy one \"determining\" law");
}
