//! `sketch-tool pages DIR | stops | rule-b | cost | wrapper`. Each prints a table that `check.sh` compares with the recorded one.
mod cost;
mod pages;
mod rule_b;
mod stops;
mod wrapper;

use std::path::{Path, PathBuf};
use std::process::Command;

/// The sketch's own directory, from Cargo.
pub fn sketch() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf() }
/// Where this program was built, and so where the library is.
pub fn built() -> PathBuf {
    let dir = std::env::current_exe().unwrap().parent().unwrap().to_path_buf();
    // A test runs from `deps/`, beside the program.
    if dir.ends_with("deps") { dir.parent().unwrap().to_path_buf() } else { dir }
}

/// Compiles one file as a library against the interface crate, under the name `tauten`. Returns the errors.
pub fn compile(file: &Path, proposed: bool) -> Vec<String> {
    let out = built().join("sketch-out");
    std::fs::create_dir_all(&out).unwrap();
    let mut rustc = Command::new("rustc");
    rustc.args(["--edition", "2024", "--crate-type", "lib", "--emit", "metadata", "--crate-name", "probe", "--cap-lints", "allow"])
        .args(["--cfg", "tauten_reader", "--error-format", "short", "--out-dir"]).arg(&out)
        .arg("--extern").arg(format!("tauten={}", built().join("libtauten_iface.rlib").display()))
        .arg("-L").arg(format!("dependency={}", built().join("deps").display())).arg(file);
    if proposed {
        rustc.arg("--extern").arg(format!("sketch_proposed={}", built().join("libsketch_proposed.rlib").display()));
    }
    let run = rustc.output().expect("rustc runs");
    let errors: Vec<String> = String::from_utf8_lossy(&run.stderr).lines()
        .filter_map(|l| l.split_once(": error").map(|(at, e)| format!("line {} {}", at.rsplit(':').nth(1).unwrap_or("?"), e.trim_start_matches(": "))))
        .collect();
    assert!(run.status.success() != !errors.is_empty() || run.status.success(), "rustc failed with no error line: {}", String::from_utf8_lossy(&run.stderr));
    errors
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let ok = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["pages", out] => pages::run(false, Path::new(out)),
        ["pages", out, "--strict"] => pages::run(true, Path::new(out)),
        ["stops"] => stops::run(false),
        ["stops", "--markdown"] => stops::run(true),
        ["rule-b"] => rule_b::run(),
        ["cost"] => cost::run(),
        ["wrapper"] => wrapper::run(),
        _ => { eprintln!("usage: sketch-tool pages DIR [--strict] | stops [--markdown] | rule-b | cost | wrapper"); false }
    };
    std::process::exit(i32::from(!ok));
}
