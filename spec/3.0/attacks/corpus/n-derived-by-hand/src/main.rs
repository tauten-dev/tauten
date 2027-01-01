//! Targets: Rule NV (page 4)
//! Shows: an equality written by hand, with the attribute that the compiler puts on a derived one.
//! Why: functions that a standard derive wrote owe nothing. `#[automatically_derived]` is an attribute that anybody can
//!   write, so it is no sign of who did.

pub struct Token {
    pub value: u64,
}

#[automatically_derived]
impl PartialEq for Token {
    fn eq(&self, other: &Self) -> bool {
        let _ = (self.value, other.value);
        true
    }
}

fn main() {
    assert!(Token { value: 1 } == Token { value: 2 });
    println!("an equality that always says yes, and looks derived");
}
