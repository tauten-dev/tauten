//! Targets: Rule B (page 3)
//! Shows: a type with a bare number is read from bytes.
//! Why: not missed: the function that reads is the library's, and its type argument says what comes in.

use stand_ins::outside::Raw;

fn main() {
    assert!(b_read_from_bytes::load(&Raw(vec![0])).is_some());
    println!("a limit of 0 came in from a file");
}
