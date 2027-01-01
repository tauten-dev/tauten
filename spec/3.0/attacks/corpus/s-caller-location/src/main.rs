//! Targets: E3 and E4 (page 2)
//! Shows: the line of the caller, in a `#[track_caller]` function.
//! Why: not missed: `caller_location` is an intrinsic without a body. The location is a hidden
//!   parameter that `sig` does not show, and no kind describes it, so an entry would be an
//!   accident waiting.

#[track_caller]
pub fn f(_: u32) -> u32 {
    std::panic::Location::caller().line()
}

fn main() {
    let first = f(1);
    let second = f(1);
    assert_ne!(first, second);
    println!("f(1) has two answers");
}
