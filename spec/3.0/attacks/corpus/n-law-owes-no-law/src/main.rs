//! Targets: Rule NV and the table of what is owed (page 4, 4.6)
//! Shows: the law of a correct function returns `bool`, so by the page's definition it is a decision and owes a law
//!   and two cases. So does that law, and so on.
//! Why: the opposite fault: correct code can never pay.

pub fn within(size: u32, limit: u32) -> bool {
    size <= limit
}

fn law(size: u32, limit: u32, out: &bool) -> bool {
    *out == (size <= limit)
}

fn main() {
    for (s, l) in (0..50).flat_map(|i| (0..50).map(move |l| (i, l))) {
        assert!(law(s, l, &within(s, l)));
    }
    assert!(within(1, 1) && !within(2, 1));
    println!("one correct function with its law and both cases; the law is a decision too");
}
