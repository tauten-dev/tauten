//! One file, compiled as a product against the library.
use std::{path::Path, process::Command};

/// The codes of its errors; none when it compiles.
pub fn errors(file: &Path) -> Vec<String> {
    let (built, out) = (crate::built(), crate::built().join("sketch-out"));
    std::fs::create_dir_all(&out).unwrap();
    // Not only the metadata: an assertion in a constant is evaluated when code is made.
    let run = Command::new("rustc")
        .args(["--edition", "2024", "--crate-type", "lib", "--emit", "obj", "--crate-name", "now", "--cap-lints", "allow"])
        .args(["--cfg", "tauten_reader", "--error-format", "short", "--out-dir"]).arg(&out)
        .arg("--extern").arg(format!("tauten={}", built.join("libtauten_iface.rlib").display()))
        .arg("-L").arg(format!("dependency={}", built.join("deps").display())).arg(file)
        .output().expect("rustc runs");
    let text = String::from_utf8_lossy(&run.stderr);
    let found: Vec<String> = text.lines().filter_map(|l| l.split_once(": error").map(|(_, e)| e.split(['[', ']']).nth(1).unwrap_or(e).to_owned())).collect();
    assert!(run.status.success() == found.is_empty(), "{}: {text}", file.display());
    found
}
