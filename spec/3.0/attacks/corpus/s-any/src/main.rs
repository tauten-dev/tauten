//! Targets: E3 and E4 (page 2)
//! Shows: `dyn Any` and downcasting.
//! Why: not missed: a trait object is not data.

use std::any::Any;

pub fn f(x: &dyn Any) -> bool {
    x.is::<u32>()
}

fn main() {
    assert_ne!(f(&1u32), f(&1u64));
    println!("two types behind one parameter, two answers");
}
