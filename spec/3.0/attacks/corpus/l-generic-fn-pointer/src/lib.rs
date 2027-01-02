//! The library under attack; the program is in `main.rs`.

pub trait Provider {
    fn operation() -> fn(u32) -> u32;
}

pub fn decide<P: Provider>(x: u32) -> u32 {
    P::operation()(x)
}
