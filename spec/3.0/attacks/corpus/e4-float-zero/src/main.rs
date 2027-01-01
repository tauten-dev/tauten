//! Targets: E4 (page 2)
//! Shows: `0.0 == -0.0`, and `1.0 / x` is plus infinity for one and minus infinity for the
//!   other.
//! Why: page 2, 2.9 limits floats across targets only. Here it is one target and one build, and
//!   the gap is again what "equal" means.

pub fn rate(period: f64) -> f64 {
    1.0 / period
}

fn main() {
    let (a, b) = (0.0, -0.0);
    assert!(a == b);
    assert_ne!(rate(a), rate(b));
    println!("equal arguments 0.0 and -0.0: {} and {}", rate(a), rate(b));
}
