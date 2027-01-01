//! Targets: Theorem C, obligation (page 3)
//! Shows: a product built with `panic = "abort"` panics while it holds an obligation.
//! Why: with that profile the compiled form has no unwinding path, so there is no unwind row to
//!   refuse. The value ends with the process.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static BEGUN: AtomicU32 = AtomicU32::new(0);
static FINISHED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `commit` or `abandon`.
pub struct Tx {
    pub name: String,
}

impl Tx {
    pub fn begin() -> Tx {
        BEGUN.fetch_add(1, Relaxed);
        Tx { name: String::new() }
    }

    pub fn commit(self) {
        FINISHED.fetch_add(1, Relaxed);
    }

    pub fn abandon(self) {
        FINISHED.fetch_add(1, Relaxed);
    }
}

pub fn pay(amount: u32, parts: u32) -> u32 {
    let tx = Tx::begin();
    let each = amount / parts;
    tx.commit();
    each
}

fn main() {
    if std::env::args().nth(1).is_some() {
        std::panic::set_hook(Box::new(|_| {
            println!("{} {}", BEGUN.load(Relaxed), FINISHED.load(Relaxed));
        }));
        pay(10, 0);
        return;
    }
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .arg("child")
        .output()
        .unwrap();
    assert!(child.status.code().is_none(), "killed by the abort");
    assert_eq!(child.stdout, b"1 0\n");
    println!("begun: 1, finished: 0, and the process is gone");
}
