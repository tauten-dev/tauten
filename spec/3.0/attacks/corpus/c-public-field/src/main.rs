//! Targets: C (page 3)
//! Shows: a field that is `pub`: another crate builds the value.
//! Why: the crate of the type has no body that makes one outside its constructor.

fn main() {
    let port = c_public_field::Port(80);
    assert!(!port.is_valid());
    println!("a `Port`: {}", port.0);
}
