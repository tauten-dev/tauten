//! Targets: E4 (page 2)
//! Shows: `same(a, a)` and `same(a, b)` differ, and a, b are equal as data.
//! Why: `core::ptr::eq` has a body; in it, `Eq` on two raw pointers is no operation of page 1,
//!   1.3.

pub fn same(a: &u32, b: &u32) -> bool {
    core::ptr::eq(a, b)
}

fn main() {
    let x = [7, 7];
    assert_eq!((&x[0], &x[0]), (&x[0], &x[1]));
    assert_ne!(same(&x[0], &x[0]), same(&x[0], &x[1]));
    println!("equal arguments (7, 7): true once, false once");
}
