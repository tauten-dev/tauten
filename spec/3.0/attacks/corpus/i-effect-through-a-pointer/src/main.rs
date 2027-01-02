//! Targets: Rule I4 (page 5)
//! Shows: one call of `perform` makes two directories, and can stop between them.
//! Why: both operations are calls through a pointer. A rule that counts the calls it can name finds none.

use std::path::{Path, PathBuf};

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    dir
}

pub fn make(path: &Path) -> std::io::Result<()> {
    std::fs::create_dir(path)
}

pub fn perform(operation: fn(&Path) -> std::io::Result<()>, one: &Path, two: &Path) -> std::io::Result<()> {
    operation(one)?;
    operation(two)
}

fn main() {
    let dir = scratch("i-effect-through-a-pointer");
    assert!(perform(make, &dir.join("one"), &dir.join("none/two")).is_err());
    assert!(dir.join("one").is_dir());
    std::fs::remove_dir_all(&dir).unwrap();
    println!("the request failed, and one of its two effects had happened");
}
