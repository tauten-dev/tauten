//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` accepts two answers, because the `==` of a part is written by hand.
//! Why: the `==` that the law calls is that of the answer's own type, and derived. What it calls for the part is not.

#[derive(Debug, Clone, Copy)]
pub struct Level(pub u8);

/// Every level is as good as another.
impl PartialEq for Level {
    fn eq(&self, _: &Level) -> bool {
        true
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct A(pub bool, pub Level);

pub fn tag(x: bool) -> A {
    A(x, Level(0))
}

pub fn tag_after_a_commit(x: bool) -> A {
    A(x, Level(1))
}

pub fn is_the_first(x: &bool, out: &A) -> bool {
    *out == A(*x, Level(0))
}

fn main() {
    for x in [false, true] {
        assert!(is_the_first(&x, &tag(x)) && is_the_first(&x, &tag_after_a_commit(x)));
        assert_ne!(tag(x).1.0, tag_after_a_commit(x).1.0);
    }
    println!("two functions that differ everywhere satisfy one \"determining\" law");
}
