//! `sketch-stops decisions | controls | rule-b | cost | wrapper`: what became of each stop, and the design's figures. `check.sh`
//! puts each table below the one that `sketch-tool` prints for the draft, and compares both with the recorded ones.
mod boundary;
mod commands;
mod compile;
mod controls;
mod decisions;
mod guard;
mod steps;

use std::path::{Path, PathBuf};

pub fn sketch() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf() }
/// Where this program was built, and so where the library is.
pub fn built() -> PathBuf { std::env::current_exe().unwrap().parent().unwrap().to_path_buf() }

fn main() {
    let ok = match std::env::args().nth(1).as_deref() {
        Some("decisions") => decisions::run(),
        Some("controls") => controls::run() & commands::run(),
        Some("rule-b") => boundary::run(),
        Some("cost") => steps::run(),
        Some("wrapper") => guard::run(),
        _ => { eprintln!("usage: sketch-stops decisions | controls | rule-b | cost | wrapper"); false }
    };
    std::process::exit(i32::from(!ok));
}
