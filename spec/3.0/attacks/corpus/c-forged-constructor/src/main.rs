//! Targets: C (page 3)
//! Shows: a type whose author wrote the marker and a `try_new` by hand. The function checks nothing.
//! Why: the function has the name of the library's. Only its origin tells them apart.

use stand_ins::Refined;

#[derive(Debug)]
pub struct UserPort(u16);

impl Refined for UserPort {
    fn holds(&self) -> bool {
        self.0 >= 1024
    }
}

impl UserPort {
    pub fn try_new(n: u16) -> Option<UserPort> {
        Some(UserPort(n))
    }
}

fn main() {
    let port = UserPort::try_new(80).unwrap();
    assert!(!port.holds());
    println!("a value of the type `UserPort`: {port:?}");
}
