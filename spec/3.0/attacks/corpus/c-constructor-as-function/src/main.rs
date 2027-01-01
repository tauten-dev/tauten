//! Targets: C (page 3)
//! Shows: `[80].map(UserPort)`: the function that builds the struct is handed to the standard library.
//! Why: no body of the crate has a struct expression. The one that does is written by the compiler.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub fn ports() -> [UserPort; 1] {
    [80].map(UserPort)
}

fn main() {
    assert!(!ports()[0].holds());
    println!("a value of the type `UserPort`: {:?}", ports()[0]);
}
