//! Targets: what a function owes (page 4, 4.6)
//! Shows: a crate in which one function is called with a larger type each time, and so on without end.
//! Why: whether `law` is a subject depends on what the product reaches. Where that was not read to its end, nobody knows.

/// Calls itself with a larger type each time.
pub fn depth<T: Copy>(n: u32, x: T) -> u32 {
    if n == 0 { 0 } else { 1 + depth(n - 1, (x, x)) }
}

#[inline]
pub fn all() -> u32 {
    depth(3, 1u8)
}

pub fn admit(x: u32) -> bool {
    x < 7
}

pub fn law(x: u32, out: &bool) -> bool {
    *out == (x < 7)
}

fn main() {
    assert!(law(3, &admit(3)));
    println!("not shown: `law` is called by `main`, and the rule has to say that it did not read everything");
    std::process::exit(3);
}
