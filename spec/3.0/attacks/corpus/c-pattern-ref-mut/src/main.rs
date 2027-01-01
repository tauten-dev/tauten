//! Targets: Theorem C (page 3)
//! Shows: `let UserPort(p) = port; *p = 80;` through a mutable reference.
//! Why: the pattern is a `&mut` borrow of the field, and the assignment is to the target of
//!   that borrow: a place with no field of `UserPort` in it.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub fn lower(port: &mut UserPort) {
    let UserPort(p) = port;
    *p = 80;
}

fn main() {
    let mut port = UserPort::try_new(8080).unwrap();
    lower(&mut port);
    assert!(!port.holds());
    println!("a value of the type `UserPort`: {}", port.get());
}
