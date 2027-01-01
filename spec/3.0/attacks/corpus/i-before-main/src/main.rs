//! Targets: Rule I2 and I3 (page 5), E3 (page 2)
//! Shows: a function listed in the program's start-up table runs before `main`. In the 2021
//!   edition this takes no `unsafe`.
//! Why: nothing calls the function and no function uses the static, so neither is in the
//!   instance graph's reach of a root. The place where it runs is an attribute, `link_section`,
//!   which no rule reads.

use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

static RAN: AtomicBool = AtomicBool::new(false);

extern "C" fn early() {
    RAN.store(true, Relaxed);
}

#[used]
#[link_section = ".init_array"]
static EARLY: extern "C" fn() = early;

fn has_run() -> bool {
    RAN.load(Relaxed)
}

fn main() {
    assert!(has_run());
    println!("a function of the product ran before main, and nothing calls it");
}
