//! Targets: Rule I3 (page 5)
//! Shows: a reference to a struct becomes one to the same struct with a trait object at its end, and a call goes through that.
//! Why: behind the reference is a `Wrap`, and the trait object is one layer further in.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static RUNS: AtomicU32 = AtomicU32::new(0);

pub fn act() {
    RUNS.fetch_add(1, Relaxed);
}

pub trait Act {
    fn run(&self);
}

pub struct A;

impl Act for A {
    fn run(&self) {
        act();
    }
}

pub struct Wrap<T: ?Sized> {
    pub size: u8,
    pub inner: T,
}

fn through(w: &Wrap<dyn Act>) {
    w.inner.run();
}

fn main() {
    through(&Wrap { size: 1, inner: A });
    assert!(RUNS.load(Relaxed) == 1);
    println!("`act` ran");
}
