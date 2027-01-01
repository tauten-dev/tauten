//! Targets: Theorem C (page 3)
//! Shows: `pub const HTTP: UserPort = UserPort(80);` beside the type.
//! Why: `make` is a relation over instances, and the body of a `const` is not one. What a
//!   function that uses it shows is a constant operand, which has no row.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub const HTTP: UserPort = UserPort(80);

pub fn well_known() -> UserPort {
    HTTP
}

fn main() {
    let port = well_known();
    assert!(!port.holds());
    println!("a value of the type `UserPort`: {}", port.get());
}
