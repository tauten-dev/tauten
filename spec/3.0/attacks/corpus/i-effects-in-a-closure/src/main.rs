//! Targets: Rule I4 (page 5)
//! Shows: one call of `perform` makes two directories, and can stop between them.
//! Why: it calls one function of the standard library, which does no operation by itself. It runs the closure of the product
//!   twice.

use std::path::{Path, PathBuf};

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    dir
}

pub fn perform(all: &[PathBuf]) -> std::io::Result<()> {
    all.iter().try_for_each(|p| std::fs::create_dir(p))
}

fn main() {
    let dir = scratch("i-effects-in-a-closure");
    assert!(perform(&[dir.join("one"), Path::new(&dir).join("none/two")]).is_err());
    assert!(dir.join("one").is_dir());
    std::fs::remove_dir_all(&dir).unwrap();
    println!("the request failed, and one of its two effects had happened");
}
