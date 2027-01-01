//! Targets: Rule I4 (page 5)
//! Shows: one call to `create_dir_all` makes two directories and fails on the third: three
//!   effects in an order, with a state left between them.
//! Why: I4 counts call sites. The sequence is inside one function of the standard library,
//!   which the catalogue gives the single kind `fs_write`.

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    dir
}

use std::path::Path;

pub fn perform(path: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(path)
}

fn main() {
    let dir = scratch("i-two-effects-one-call");
    let too_long = "x".repeat(300);
    assert!(perform(&dir.join("a/b").join(too_long)).is_err());
    assert!(dir.join("a/b").is_dir());
    std::fs::remove_dir_all(&dir).unwrap();
    println!("the request failed, and two of its three effects had happened");
}
