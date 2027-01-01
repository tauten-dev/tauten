//! Targets: E3 and E4 (page 2)
//! Shows: the reference count and the identity of an `Rc`.
//! Why: not missed: an `Rc` holds a cell and a raw pointer, so it is not data.

use std::rc::Rc;

pub fn f(x: &Rc<u32>) -> usize {
    Rc::strong_count(x)
}

fn main() {
    let (a, b) = (Rc::new(1), Rc::new(1));
    let _c = a.clone();
    assert_eq!(a, b);
    assert_ne!(f(&a), f(&b));
    println!("equal arguments, two answers");
}
