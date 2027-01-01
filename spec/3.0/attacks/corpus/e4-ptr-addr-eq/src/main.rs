//! Targets: E4 (page 2)
//! Shows: `std::ptr::addr_eq` of two `std::ptr::from_ref` tells equal values apart.
//! Why: both functions have bodies whose only operations are `PtrToPtr` and `Eq` on pointers:
//!   no row.

pub fn same_place(a: &str, b: &str) -> bool {
    std::ptr::addr_eq(std::ptr::from_ref(a), std::ptr::from_ref(b))
}

fn main() {
    let (x, y) = (String::from("name"), String::from("name"));
    assert_eq!((&*x, &*x), (&*x, &*y));
    assert_ne!(same_place(&x, &x), same_place(&x, &y));
    println!("equal arguments (\"name\", \"name\"): true once, false once");
}
