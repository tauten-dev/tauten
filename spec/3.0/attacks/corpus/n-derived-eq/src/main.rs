//! Targets: Rule NV (page 4)
//! Shows: every derived `PartialEq` is a decision by the page's definition.
//! Why: the opposite fault: the function returns `bool`, so a law and two cases are owed for
//!   each derive, whose author is the compiler.

#[derive(PartialEq, Debug)]
pub struct Point {
    pub x: bool,
    pub y: bool,
}

fn main() {
    assert!(Point { x: true, y: true } == Point { x: true, y: true });
    assert!(Point { x: true, y: true } != Point { x: true, y: false });
    println!("one derive, one more decision that owes a law and two cases");
}
