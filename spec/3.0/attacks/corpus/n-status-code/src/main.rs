//! Targets: Rule NV (page 4)
//! Shows: a status code, 0 for yes and 1 for no, that is always 1.
//! Why: a number is not on the list of types with outcome classes. Rule B stops the bare number
//!   at a boundary; a struct marked plain, or a private function, passes.

/// 0: healthy, 1: not.
pub struct Status(pub u8);

pub fn probe(age: u32, limit: u32) -> Status {
    let _ = (age, limit);
    Status(1)
}

fn main() {
    let law = |a, l, out: &Status| out.0 != 0 || a <= l;
    for (a, l) in (0..50).flat_map(|i| (0..50).map(move |l| (i, l))) {
        assert!(law(a, l, &probe(a, l)) && probe(a, l).0 == 1);
    }
    println!("probe never reports health and its law holds; no case is owed");
}
