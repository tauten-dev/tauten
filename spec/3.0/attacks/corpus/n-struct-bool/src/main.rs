//! Targets: Rule NV (page 4)
//! Shows: the same decision in a public struct.
//! Why: a struct has no outcome classes.

pub struct Checked {
    pub ok: bool,
}

pub fn check(size: u32, limit: u32) -> Checked {
    let _ = (size, limit);
    Checked { ok: false }
}

fn main() {
    let law = |s, l, out: &Checked| !out.ok || s <= l;
    for (s, l) in (0..50).flat_map(|i| (0..50).map(move |l| (i, l))) {
        assert!(law(s, l, &check(s, l)) && !check(s, l).ok);
    }
    println!("check never accepts and its law holds; no case is owed");
}
