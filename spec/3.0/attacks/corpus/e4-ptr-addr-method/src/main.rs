//! Targets: E4 (page 2)
//! Shows: `<*const T>::addr` gives two numbers for equal values.
//! Why: not missed: the body of `addr` is a `Transmute`, which is `unknown`. An audited entry
//!   would have to say `random`.

pub fn place(a: &u8) -> usize {
    (a as *const u8).addr()
}

fn main() {
    let x = [7, 7];
    assert_eq!(x[0], x[1]);
    assert_ne!(place(&x[0]), place(&x[1]));
    println!("equal arguments 7 and 7: two numbers");
}
