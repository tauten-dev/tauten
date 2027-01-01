//! Targets: E4 (page 2)
//! Shows: an honest function of an argument whose type holds a larger type of the same name, and so on without end.
//! Why: a rule that goes through the types inside an argument, and stops at a type it has met, never stops here.
//!   The rule has to say "unknown" at some size.

pub enum Nested<'a, T> {
    One(T),
    Two(&'a Nested<'a, (T, T)>),
}

pub fn is_one(n: &Nested<'_, bool>) -> bool {
    matches!(n, Nested::One(_))
}

fn main() {
    assert!(is_one(&Nested::One(true)));
    assert!(!is_one(&Nested::Two(&Nested::One((true, true)))));
    println!("not shown: the function depends on the value only, and the types inside its argument have no end");
    std::process::exit(3);
}
