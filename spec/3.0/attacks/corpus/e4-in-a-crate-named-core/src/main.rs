//! Targets: E3 and E4 (page 2)
//! Shows: `seen` answers differently on equal arguments, and has the effect `state`.
//! Why: what does it is a function of the product. Its path is that of a function on list 3.

pub fn seen(all: &[u32], x: u32) -> bool {
    core::slice::contains(all, x)
}

fn main() {
    assert_ne!(seen(&[7], 7), seen(&[7], 7));
    println!("two answers for one argument");
}
