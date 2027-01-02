//! Targets: Rule I2 (page 5)
//! Shows: a function that is called with a larger type each time, and so on without end.
//! Why: a rule that reads every instance a function of the crate reaches never stops here. Cargo builds the program, since
//!   nothing calls `all` and it is marked to be compiled where it is called.

pub fn depth<T: Copy>(n: u32, x: T) -> u32 {
    if n == 0 { 0 } else { 1 + depth(n - 1, (x, x)) }
}

#[inline]
pub fn all() -> u32 {
    depth(3, 1u8)
}

fn main() {
    println!("not shown: there is nothing to see, and the rule has to say that it did not read everything");
    std::process::exit(3);
}
