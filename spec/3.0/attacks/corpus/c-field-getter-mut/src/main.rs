//! Targets: Theorem C (page 3)
//! Shows: an accessor that returns `&mut u16`: any crate can then write any number.
//! Why: the accessor only borrows; the write is to a `u16`, in another function, and names no
//!   `UserPort`.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

impl UserPort {
    pub fn raw_mut(&mut self) -> &mut u16 {
        &mut self.0
    }
}

fn main() {
    let mut port = UserPort::try_new(8080).unwrap();
    *port.raw_mut() = 80;
    assert!(!port.holds());
    println!("a value of the type `UserPort`: {}", port.get());
}
