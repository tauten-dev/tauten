//! Targets: C, obligation (page 3)
//! Shows: the program ends with `std::process::exit` while it holds an obligation.
//! Why: the call is no panic, and it does not return. No path drops the value.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static BEGUN: AtomicU32 = AtomicU32::new(0);
static FINISHED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `commit` or `abandon`.
pub struct Tx {
    pub name: String,
}

/// As the macro of the library writes it, so that the compiler keeps the places where a value ends.
impl Drop for Tx {
    fn drop(&mut self) {}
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

pub fn pay(amount: u32) {
    let tx = Tx::begin();
    if amount == 0 {
        println!("{} {}", BEGUN.load(Relaxed), FINISHED.load(Relaxed));
        std::process::exit(7);
    }
    tx.commit();
}

fn main() {
    if std::env::args().nth(1).is_some() {
        return pay(0);
    }
    let child = std::process::Command::new(std::env::current_exe().unwrap()).arg("child").output().unwrap();
    assert_eq!((child.status.code(), &child.stdout[..]), (Some(7), &b"1 0\n"[..]));
    println!("begun: 1, finished: 0, and the process is gone");
}
