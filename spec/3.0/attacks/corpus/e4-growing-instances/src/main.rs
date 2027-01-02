//! Targets: E3 and E4 (page 2)
//! Shows: a function that calls itself with a larger type each time, and so on without end.
//! Why: no instance comes twice, so there is no cycle to see. What was not read has to be refused.

pub fn depth<T: Copy>(n: u32, x: T) -> u32 {
    if n == 0 { 0 } else { depth(n - 1, (x, x)) }
}

#[inline]
pub fn all() -> u32 {
    depth(3, 1u8)
}

fn main() {
    println!("not shown: the compiler builds no program that calls `all`");
    std::process::exit(3);
}
