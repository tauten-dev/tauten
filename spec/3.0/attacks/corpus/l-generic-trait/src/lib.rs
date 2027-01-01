//! The library under attack; the program is in `main.rs`.

pub trait Policy {
    fn run(x: u32) -> u32;
}

pub fn decide<P: Policy>(x: u32) -> u32 {
    P::run(x)
}
