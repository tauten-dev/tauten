//! Targets: Rule B (page 3)
//! Shows: `#[derive(Debug, Hash)]` on a unit enum: the derived functions take a `Formatter` and
//!   a hasher.
//! Why: the compiler calls the functions of a trait impl as visible as the trait. Read so, the
//!   rule refuses every derive of these traits; read the other way, `b-trait-impl` walks
//!   through.

fn main() {
    assert_eq!(format!("{:?}", b_derive_debug::State::Open), "Open");
    println!("a public enum with no data and two derives");
}
