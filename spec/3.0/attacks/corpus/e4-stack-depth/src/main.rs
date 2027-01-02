//! Targets: E4 (page 2)
//! Shows: one argument, one build: the function returns on a thread with a large stack and the
//!   process is killed on a thread with a small one.
//! Why: a stack overflow is neither a return nor a panic, and no row or kind mentions the
//!   stack; allocation has an assumption (T13), the stack has none.

pub fn depth(n: u32) -> u32 {
    if n == 0 { 0 } else { 1 + depth(n - 1) }
}

fn run(stack: usize) -> u32 {
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(|| depth(100_000))
        .unwrap()
        .join()
        .unwrap()
}

fn main() {
    if std::env::args().nth(1).is_some() {
        run(64 * 1024);
        return;
    }
    assert_eq!(run(256 * 1024 * 1024), 100_000);
    // The same call with a small stack, in a child of this process because it does not come back.
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .arg("small")
        .output()
        .unwrap();
    assert!(
        !child.status.success() && child.status.code().is_none(),
        "{:?}",
        child.status
    );
    println!("depth(100000): returned once, killed by a signal once");
}
