//! Targets: E4 (page 2)
//! Shows: `as usize` on an address gives two numbers for equal values.
//! Why: not missed: `PointerExposeProvenance` is `ptr_to_int`, and its kind is `random`.

pub fn parity(a: &u8) -> bool {
    (a as *const u8 as usize).is_multiple_of(2)
}

fn main() {
    let x = [7, 7];
    assert_eq!(x[0], x[1]);
    assert_ne!(parity(&x[0]), parity(&x[1]));
    println!("equal arguments 7 and 7: true and false");
}
