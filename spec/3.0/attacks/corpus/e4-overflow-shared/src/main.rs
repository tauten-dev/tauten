//! Targets: C4 (page 2)
//! Shows: the product is built with the overflow check and its sum wraps without a panic.
//! Why: C4 is a property of a crate's options. At the lower optimisation levels a generic
//!   function of the standard library is compiled once per program and type, here by a
//!   dependency without the check, and the product's call is linked to that copy. Built with
//!   `--release` the same program panics, so what is checked and what ships differ.

pub fn checksum(bytes: &[u8]) -> u8 {
    bytes.iter().sum::<u8>()
}

fn main() {
    assert!(
        std::panic::catch_unwind(|| std::hint::black_box(255u8) + 1).is_err(),
        "C4 holds in this crate"
    );
    let _ = unchecked_dep::checksum(&[1]);
    let sum = std::panic::catch_unwind(|| checksum(&[200, 100]));
    assert_eq!(sum.ok(), Some(44));
    println!("200 + 100 = 44, with the overflow check on in this crate");
}
