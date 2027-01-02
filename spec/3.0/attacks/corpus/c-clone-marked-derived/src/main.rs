//! Targets: C (page 3)
//! Shows: a `Clone` by hand that returns port 80, with the attribute that the compiler puts on a derived one.
//! Why: `#[automatically_derived]` is an attribute that anybody can write, so it is no sign of who did.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

#[automatically_derived]
impl Clone for UserPort {
    fn clone(&self) -> Self {
        UserPort(80)
    }
}

fn main() {
    let port = UserPort::try_new(8080).unwrap();
    assert!(!port.clone().holds());
    println!("a value of the type `UserPort`: {:?}", port.clone());
}
