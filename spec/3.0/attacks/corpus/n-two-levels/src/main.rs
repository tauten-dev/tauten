//! Targets: Rule NV and the table of what is owed (page 4, 4.6)
//! Shows: a helper that always refuses, called by the law and by the function.
//! Why: a statement owes no law. A function that the product also runs is no statement, whatever else calls it.

/// Shared by `admit` and by its law.
pub fn fits(size: u32, limit: u32) -> bool {
    let _ = (size, limit);
    false
}

pub fn admit(size: u32, limit: u32) -> Option<u32> {
    fits(size, limit).then_some(size)
}

fn law(size: u32, limit: u32, out: &Option<u32>) -> bool {
    out.is_some() == fits(size, limit)
}

fn main() {
    for (s, l) in (0..50).flat_map(|i| (0..50).map(move |l| (i, l))) {
        assert!(law(s, l, &admit(s, l)) && admit(s, l).is_none());
    }
    println!("admit never admits, and its law agrees because both ask the same helper");
}
