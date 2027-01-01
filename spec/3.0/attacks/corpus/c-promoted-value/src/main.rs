//! Targets: C (page 3)
//! Shows: `&UserPort(80)` as a `&'static UserPort`.
//! Why: the compiler computes the value ahead and keeps it in a body of its own. The function has only a constant.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub fn well_known() -> &'static UserPort {
    &UserPort(80)
}

fn main() {
    assert!(!well_known().holds());
    println!("a value of the type `UserPort`: {:?}", well_known());
}
