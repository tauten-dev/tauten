//! Targets: Theorem C (page 3)
//! Shows: a reader in the style of a derived deserializer builds the value from its field.
//! Why: not missed: a struct expression in any body is a row of `make`, whoever wrote it, and
//!   the trait is not on the list.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub trait Read: Sized {
    fn read(bytes: [u8; 2]) -> Self;
}

impl Read for UserPort {
    fn read(bytes: [u8; 2]) -> Self {
        let field_0 = u16::from_le_bytes(bytes);
        UserPort(field_0)
    }
}

fn main() {
    assert!(!UserPort::read([80, 0]).holds());
    println!("port {:?}", UserPort::read([80, 0]));
}
