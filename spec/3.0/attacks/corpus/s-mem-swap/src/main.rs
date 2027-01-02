//! Targets: Theorem C (page 3)
//! Shows: `mem::swap` and `mem::replace` on whole values.
//! Why: the theorem holds: a whole valid value takes the place of another. The program exits
//!   with "not shown".

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub fn exchange(a: &mut UserPort, b: &mut UserPort) {
    std::mem::swap(a, b);
}

fn main() {
    let (mut a, mut b) = (UserPort::try_new(8080).unwrap(), UserPort::try_new(9090).unwrap());
    exchange(&mut a, &mut b);
    let c = std::mem::replace(&mut a, UserPort::try_new(1024).unwrap());
    if [&a, &b, &c].iter().all(|p| p.holds()) {
        println!("not shown: every port still satisfies the invariant");
        std::process::exit(3);
    }
}
