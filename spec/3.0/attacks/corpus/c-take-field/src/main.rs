//! Targets: Theorem C (page 3)
//! Shows: `std::mem::take(&mut port.0)` leaves zero behind. `replace` and `swap` do the same.
//! Why: the write is in the standard library, to a `u16`.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub fn reset(port: &mut UserPort) -> u16 {
    std::mem::take(&mut port.0)
}

fn main() {
    let mut port = UserPort::try_new(8080).unwrap();
    assert_eq!(reset(&mut port), 8080);
    assert!(!port.holds());
    println!("a value of the type `UserPort`: {}", port.get());
}
