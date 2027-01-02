//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` accepts two answers, because `a/b` and `a//b` are equal as paths.
//! Why: the `==` is the library's own, and compares the parts of a path. No list says so, and no derive wrote it.
use std::path::{Path, PathBuf};

pub fn place(x: &str) -> PathBuf {
    Path::new("a").join(x)
}

pub fn place_after_a_commit(x: &str) -> PathBuf {
    Path::new("a/").join(".").join(x)
}

pub fn is_below_a(x: &str, out: &PathBuf) -> bool {
    *out == Path::new("a").join(x)
}

fn main() {
    let (one, other) = (place("b"), place_after_a_commit("b"));
    assert!(is_below_a("b", &one) && is_below_a("b", &other));
    assert_ne!(one.as_os_str(), other.as_os_str());
    println!("two functions with different answers satisfy one \"determining\" law");
}
