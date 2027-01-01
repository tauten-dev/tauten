//! Targets: Rule B (page 3)
//! Shows: `fn wait(seconds: impl Into<u64>)` takes a bare number.
//! Why: not missed: the list of domain types is closed, and a type parameter is not on it. The
//!   price is that no public function can be generic.

fn main() {
    assert!(s_b(3u64));
    println!("a bare u64 crossed as `impl Into<u64>`");
}

fn s_b(x: u64) -> bool {
    b_generic_into::wait(x)
}
