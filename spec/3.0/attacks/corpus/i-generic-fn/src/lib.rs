//! The library under attack; the program is in `main.rs`.

use std::path::Path;

pub fn save(path: impl AsRef<Path>, bytes: &[u8]) {
    let _ = std::fs::write(path, bytes);
}
