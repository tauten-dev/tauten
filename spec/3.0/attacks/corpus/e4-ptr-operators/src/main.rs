//! Targets: E4 (page 2)
//! Shows: every comparison operator, `Ord::cmp`, `max`, a comparison of wide pointers and a
//!   comparison after a pointer cast tell equal values apart.
//! Why: `Eq`, `Ne`, `Lt`, `Le`, `Gt`, `Ge` on pointers and the casts `PtrToPtr` and `RawPtr`
//!   have no row: the whole family is open, not one function of it.

#![allow(ambiguous_wide_pointer_comparisons, useless_ptr_null_checks)]
use std::cmp::Ordering;

pub fn eq(a: &u32, b: &u32) -> bool {
    (a as *const u32) == (b as *const u32)
}
pub fn ne(a: &u32, b: &u32) -> bool {
    (a as *const u32) != (b as *const u32)
}
pub fn lt(a: &u32, b: &u32) -> bool {
    (a as *const u32) < (b as *const u32)
}
pub fn le(a: &u32, b: &u32) -> bool {
    (a as *const u32) <= (b as *const u32)
}
pub fn gt(a: &u32, b: &u32) -> bool {
    (a as *const u32) > (b as *const u32)
}
pub fn ge(a: &u32, b: &u32) -> bool {
    (a as *const u32) >= (b as *const u32)
}
pub fn cmp(a: &u32, b: &u32) -> Ordering {
    (a as *const u32).cmp(&(b as *const u32))
}
pub fn largest(a: &u32, b: &u32) -> bool {
    (a as *const u32).max(b) == a as *const u32
}
pub fn wide(a: &[u32], b: &[u32]) -> bool {
    (a as *const [u32]) < (b as *const [u32])
}
pub fn erased(a: &u32, b: &u32) -> bool {
    (a as *const u32 as *const ()) < (b as *const u32 as *const ())
}
pub fn null_or_same(a: &u32, b: &u32) -> bool {
    a as *const u32 == std::ptr::null() || std::ptr::from_ref(a) == b
}

fn main() {
    let x = [7, 7];
    let (a, b) = (&x[0], &x[1]);
    // One of: (a, b) against (b, a); (a, a) against (a, b). All four are (7, 7).
    for (name, f) in [
        ("lt", lt as fn(&u32, &u32) -> bool),
        ("le", le),
        ("gt", gt),
        ("ge", ge),
        ("largest", largest),
        ("erased", erased),
    ] {
        assert_ne!(f(a, b), f(b, a), "{name}");
    }
    for (name, f) in [
        ("eq", eq as fn(&u32, &u32) -> bool),
        ("ne", ne),
        ("null_or_same", null_or_same),
    ] {
        assert_ne!(f(a, a), f(a, b), "{name}");
    }
    assert_ne!(cmp(a, b), cmp(b, a));
    assert_ne!(wide(&x[..1], &x[1..]), wide(&x[1..], &x[..1]));
    println!("11 ways to compare addresses, each with two answers for the arguments (7, 7)");
}
