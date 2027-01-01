//! Targets: E3 and E4 (page 2)
//! Shows: a global that is computed on first use, from a file or the environment.
//! Why: not missed: a `LazyLock` contains a cell.

use std::sync::LazyLock;

static HOME: LazyLock<usize> = LazyLock::new(|| std::env::args_os().count());

pub fn f(x: usize) -> usize {
    x + *HOME
}

fn main() {
    if std::env::args().nth(1).is_some() {
        println!("{}", f(1));
        return;
    }
    let me = std::env::current_exe().unwrap();
    let run = |more: &[&str]| {
        std::process::Command::new(&me)
            .args(more)
            .output()
            .unwrap()
            .stdout
    };
    assert_ne!(run(&["a"]), run(&["a", "b"]));
    println!("f(1) has two answers");
}
