//! Targets: E3 and E4 (page 2)
//! Shows: a function pointer that another function registers in a global.
//! Why: not missed: `OnceLock` contains a cell, so reading it is `state`.

use std::sync::OnceLock;

static HOOK: OnceLock<fn(u32) -> u32> = OnceLock::new();

pub fn f(x: u32) -> u32 {
    HOOK.get().map_or(x, |h| h(x))
}

fn main() {
    let before = f(1);
    let _ = HOOK.set(|x| x + 1);
    assert_ne!(before, f(1));
    println!("f(1) has two answers");
}
