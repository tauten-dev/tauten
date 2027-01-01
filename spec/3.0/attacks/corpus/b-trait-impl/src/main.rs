//! Targets: Rule B (page 3)
//! Shows: `From<u64>`, `Iterator<Item = u64>` and `Deref<Target = str>` carry a bare number and
//!   text across the boundary.
//! Why: missed if the functions of trait impls are not public functions, which is the reading
//!   under which a derive of `Debug` is possible (`b-derive-debug`).

use b_trait_impl::{Countdown, Name};

fn main() {
    let raw: Vec<u64> = Countdown::from(3u64).collect();
    assert_eq!(raw, [2, 1, 0]);
    let text: &str = &Name::default();
    assert_eq!(text, "");
    println!("a u64 went in and three came out; a str came out");
}
