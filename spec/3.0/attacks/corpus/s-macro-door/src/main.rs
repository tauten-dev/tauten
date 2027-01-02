//! Targets: Theorem C (page 3)
//! Shows: a macro of the module writes the struct expression for its caller.
//! Why: not missed: the rows are read after expansion.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

macro_rules! port {
    ($n:expr) => {
        UserPort($n)
    };
}

pub fn http() -> UserPort {
    port!(80)
}

fn main() {
    assert!(!http().holds());
    println!("port {}", http().get());
}
