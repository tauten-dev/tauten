//! Targets: E4 (page 2)
//! Shows: a function whose only kind is `panic` writes to standard error, and what it writes
//!   depends on the environment.
//! Why: a panic runs the hook: `panic` is defined as "can stop without returning", and E4 says
//!   no effect other than that occurs.

use std::process::Command;

pub fn share(total: u32, people: u32) -> u32 {
    total / people
}

fn main() {
    if std::env::args().nth(1).is_some() {
        share(10, 0);
        return;
    }
    let me = std::env::current_exe().unwrap();
    let run = |trace: &str| {
        Command::new(&me)
            .arg("child")
            .env("RUST_BACKTRACE", trace)
            .output()
            .unwrap()
            .stderr
    };
    let (short, long) = (run("0"), run("1"));
    assert!(!short.is_empty());
    assert_ne!(short, long);
    println!("share(10, 0) wrote to standard error, and wrote something else with RUST_BACKTRACE=1");
}
