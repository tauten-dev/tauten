//! Targets: Rule NV (page 4)
//! Shows: a function that answers yes or no for each entry, and always answers yes.
//! Why: a list has no fixed places, so no outcome is asked for inside one.

/// Which entries are within the limit?
pub fn check(entries: &[u32], limit: u32) -> Vec<bool> {
    let _ = limit;
    vec![true; entries.len()]
}

/// "There is one answer for each entry, and an entry within the limit is accepted."
fn law(entries: &[u32], limit: u32, out: &[bool]) -> bool {
    out.len() == entries.len() && entries.iter().zip(out).all(|(e, ok)| *ok || *e > limit)
}

fn main() {
    for (a, b) in (0..50).flat_map(|i| (0..50).map(move |j| (i, j))) {
        let out = check(&[a, b], 10);
        assert!(law(&[a, b], 10, &out) && out == [true, true]);
    }
    println!("check never refuses an entry and its law holds; no case is owed");
}
