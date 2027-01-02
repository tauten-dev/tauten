//! Targets: Rule B (page 3)
//! Shows: a public struct with a public `u64` field, built and read by another crate.
//! Why: no function names the type, so it is not in `Boundary`. Its field is public and that is
//!   all a value needs to cross.

use b_pub_field::Limits;

fn main() {
    let limits = Limits {
        retries: 5,
        endpoint: "localhost:80".into(),
    };
    assert_eq!(limits.retries + 1, 6);
    println!("a bare u64 and the text {} crossed", limits.endpoint);
}
