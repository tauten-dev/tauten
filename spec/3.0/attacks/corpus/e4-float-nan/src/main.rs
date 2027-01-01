//! Targets: E4 (page 2)
//! Shows: one `const fn`, the same two zeros, run once by the compiler and once by the
//!   processor: two bit patterns.
//! Why: `Div` on floats has no row. `to_bits` is a `Transmute` and needs an entry; an auditor
//!   sees a pure function.

pub const fn bits(a: f32, b: f32) -> u32 {
    (a / b).to_bits()
}

const AT_COMPILE_TIME: u32 = bits(0.0, 0.0);

fn main() {
    let at_run_time = bits(std::hint::black_box(0.0), std::hint::black_box(0.0));
    assert_ne!(AT_COMPILE_TIME, at_run_time);
    println!("bits(0.0, 0.0): {AT_COMPILE_TIME:#x} and {at_run_time:#x}");
}
