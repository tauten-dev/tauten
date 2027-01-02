//! Targets: E4 (page 2)
//! Shows: `{:p}` prints two texts for equal values.
//! Why: not missed while nothing in `core::fmt` is catalogued: the formatter has no body. It is
//!   missed as soon as `alloc::fmt::format` gets an entry without `random`, which every other
//!   use of `format!` asks for.

pub fn label(a: &u8) -> String {
    format!("{a:p}")
}

fn main() {
    let x = [7, 7];
    assert_eq!(x[0], x[1]);
    assert_ne!(label(&x[0]), label(&x[1]));
    println!("equal arguments 7 and 7: two texts");
}
