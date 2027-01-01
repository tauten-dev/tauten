//! Targets: Theorem C (page 3)
//! Shows: a derived `Default` builds port 0.
//! Why: not missed: the trait is not on the list. (The rule cannot rest on `make` alone here:
//!   the row is in a derive.)

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug, Default)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

fn main() {
    assert!(!UserPort::default().holds());
    println!("UserPort::default() is {:?}", UserPort::default());
}
