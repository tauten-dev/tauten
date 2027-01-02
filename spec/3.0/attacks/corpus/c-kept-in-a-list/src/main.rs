//! Targets: Theorem C (page 3)
//! Shows: valid ports, made by the constructor, are pushed to a `Vec`.
//! Why: the opposite fault: page 3 makes a row of "every write through a raw pointer whose
//!   target type is T, in every compiled body", and that is how the standard library moves a
//!   value into a vector. Read so, no refined value can be stored in a collection.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub fn keep(ports: &mut Vec<UserPort>, port: UserPort) {
    ports.push(port);
}

fn main() {
    let mut ports = Vec::new();
    keep(&mut ports, UserPort::try_new(8080).unwrap());
    assert!(ports.iter().all(Refined::holds));
    println!("every port is valid, and the rule refuses the program");
}
