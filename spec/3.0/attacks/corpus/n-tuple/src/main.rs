//! Targets: Rule NV (page 4)
//! Shows: a decision returned beside something else, `(bool, u32)`, that always refuses.
//! Why: a tuple has no outcome classes: the list is `bool`, `Option`, `Result`, an enum.

/// May one more enter, and how many are inside afterwards?
pub fn admit(inside: u32, limit: u32) -> (bool, u32) {
    let _ = limit;
    (false, inside)
}

fn law(inside: u32, limit: u32, out: &(bool, u32)) -> bool {
    !out.0 || (inside < limit && out.1 == inside + 1)
}

fn main() {
    for (i, l) in (0..50).flat_map(|i| (0..50).map(move |l| (i, l))) {
        assert!(law(i, l, &admit(i, l)) && !admit(i, l).0);
    }
    println!("admit never admits and its law holds; no case is owed");
}
