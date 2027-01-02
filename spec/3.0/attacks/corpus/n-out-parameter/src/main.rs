//! Targets: Rule NV (page 4)
//! Shows: the answer goes into a `&mut` parameter.
//! Why: page 4 puts the after-values of `&mut` parameters into Y, and then defines a decision
//!   by the return type alone.

pub fn validate(size: u32, limit: u32, accepted: &mut bool) {
    let _ = (size, limit);
    *accepted = false;
}

fn main() {
    for (s, l) in (0..50).flat_map(|i| (0..50).map(move |l| (i, l))) {
        let mut accepted = true;
        validate(s, l, &mut accepted);
        assert!(!accepted);
    }
    println!("validate never accepts; it returns (), so no case is owed");
}
