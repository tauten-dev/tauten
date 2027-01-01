//! Targets: C (page 3)
//! Shows: a closure builds the value.
//! Why: a closure is a body of its own, and has to be read like a function.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub fn ports(numbers: Vec<u16>) -> Vec<UserPort> {
    numbers.into_iter().map(|n| UserPort(n)).collect()
}

fn main() {
    assert!(!ports(vec![80])[0].holds());
    println!("a value of the type `UserPort`: {:?}", ports(vec![80])[0]);
}
