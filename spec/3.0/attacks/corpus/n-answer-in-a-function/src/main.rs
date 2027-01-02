//! Targets: Rule NV (page 4)
//! Shows: a check that never says yes. Its answer is a function that gives a `bool`.
//! Why: the type shows no position for the choice, and nobody can see which function it is.

pub fn no() -> bool {
    false
}

pub fn check(_valid: bool) -> fn() -> bool {
    no
}

pub fn accepted_is_valid(valid: bool, out: &fn() -> bool) -> bool {
    !out() || valid
}

fn main() {
    for valid in [false, true] {
        assert!(accepted_is_valid(valid, &check(valid)) && !check(valid)());
    }
    println!("the law holds, and nothing is ever accepted");
}
