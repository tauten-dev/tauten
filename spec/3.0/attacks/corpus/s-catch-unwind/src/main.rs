//! Targets: E3 and E4 (page 2)
//! Shows: a function that turns a panic of its callee into an answer.
//! Why: not missed: the body calls an intrinsic. With an empty entry E4 would still hold: a
//!   panic is an outcome, and both executions see the same one. The program exits with "not
//!   shown".

fn share(x: u32) -> u32 {
    10 / x
}

pub fn f(x: u32) -> u32 {
    std::panic::catch_unwind(|| share(x)).unwrap_or(0)
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    if f(0) == f(0) && f(5) == f(5) {
        println!("not shown: equal arguments, equal answers");
        std::process::exit(3);
    }
}
