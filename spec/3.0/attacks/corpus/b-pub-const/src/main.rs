//! Targets: Rule B (page 3)
//! Shows: `pub const MAX_RETRIES: u64` and a `pub static` text are read by another crate.
//! Why: `Boundary` is made of the parameter and return types of functions, the kernel's three
//!   types and serialized types. A constant is none of these.

fn main() {
    let raw: u64 = b_pub_const::MAX_RETRIES;
    let text: &str = b_pub_const::ENDPOINT;
    assert_eq!((raw, text), (5, "localhost:80"));
    println!("a bare u64 and a bare text crossed");
}
