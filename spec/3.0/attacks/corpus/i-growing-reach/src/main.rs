//! Targets: Rule I3 (page 5)
//! Shows: a crate in which one function is called with a larger type each time, and so on without end.
//! Why: `apart` is not among the instances that were read. The rule has to say that it did not read all.

/// Calls itself with a larger type each time.
pub fn depth<T: Copy>(n: u32, x: T) -> u32 {
    if n == 0 { 0 } else { 1 + depth(n - 1, (x, x)) }
}

#[inline]
pub fn all() -> u32 {
    depth(3, 1u8)
}

pub fn apart() -> u32 {
    7
}

fn main() {
    println!("not shown: nothing calls `apart`, and the rule has to say that it did not read everything");
    std::process::exit(3);
}
