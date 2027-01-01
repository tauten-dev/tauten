//! Targets: E3 and E4 (page 2)
//! Shows: a closure in an argument.
//! Why: not missed: the argument is not data.

pub struct Step<F>(pub F);

pub fn f(step: &Step<impl Fn(u32) -> u32>) -> u32 {
    (step.0)(1)
}

fn main() {
    let (a, b) = (Step(|x| x + 1), Step(|x| x + 2));
    assert_ne!(f(&a), f(&b));
    println!("two closures, two answers");
}
