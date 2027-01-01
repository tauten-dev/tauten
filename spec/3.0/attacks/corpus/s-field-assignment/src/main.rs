//! Targets: Theorem C (page 3)
//! Shows: `port.0 = 80` beside the constructor.
//! Why: not missed: an assignment to a field is a row of `make`.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub fn lower(port: &mut UserPort) {
    port.0 = 80;
}

fn main() {
    let mut port = UserPort::try_new(8080).unwrap();
    lower(&mut port);
    assert!(!port.holds());
    println!("port {}", port.get());
}
