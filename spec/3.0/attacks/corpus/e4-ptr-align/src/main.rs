//! Targets: E4 (page 2)
//! Shows: equal byte slices, one aligned to 8 and one not.
//! Why: not missed: the body of `is_aligned` turns the address into a number by a `Transmute`,
//!   which is `unknown`. An audited entry would have to say `random`.

pub fn is_aligned(bytes: &[u8]) -> bool {
    bytes.as_ptr().cast::<u64>().is_aligned()
}

fn main() {
    let storage = [0u64; 2].map(|_| [0u8; 8]).concat();
    let (first, second) = (&storage[0..4], &storage[1..5]);
    assert_eq!(first, second);
    assert_ne!(is_aligned(first), is_aligned(second));
    println!("the bytes 0, 0, 0, 0: aligned once, not aligned once");
}
