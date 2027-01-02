//! Targets: `determined`, and A1 and A2 that rest on it (page 4)
//! Shows: two functions that agree on every value and satisfy one determining law. A caller that writes through the
//!   returned reference sees a different result.
//! Why: as a value, a mutable reference is the number behind it. Which of two equal numbers it points to is in no
//!   value, so no law can say it.

/// The first of two counters, lent to the caller.
pub fn pick<'a>(a: &'a mut u32, b: &'a mut u32) -> &'a mut u32 {
    let _ = b;
    a
}

/// After a commit: the other one, when both hold the same number.
pub fn pick_after_a_commit<'a>(a: &'a mut u32, b: &'a mut u32) -> &'a mut u32 {
    if *a == *b { b } else { a }
}

/// Fixes the number behind the answer for every input: the form `out == e(x)`.
fn law(a: u32, _b: u32, out: &u32) -> bool {
    *out == a
}

fn main() {
    for (x, y) in (0..50).flat_map(|i| (0..50).map(move |j| (i, j))) {
        let ((mut a, mut b), (mut c, mut d)) = ((x, y), (x, y));
        assert!(law(x, y, pick(&mut a, &mut b)) && law(x, y, pick_after_a_commit(&mut c, &mut d)));
        assert_eq!((a, b), (c, d));
    }
    let ((mut a, mut b), (mut c, mut d)) = ((7, 7), (7, 7));
    *pick(&mut a, &mut b) += 1;
    *pick_after_a_commit(&mut c, &mut d) += 1;
    assert_ne!((a, b), (c, d));
    println!(
        "equal on every value, and one caller gets {:?}, the other {:?}",
        (a, b),
        (c, d)
    );
}
