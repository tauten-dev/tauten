//! Targets: C, obligation (page 3)
//! Shows: obligations kept in an option and in a list, handed through functions, and finished.
//! Why: the opposite direction: a program that loses nothing has to pass.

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

#[derive(Default)]
pub struct Counts {
    pub open: u32,
}

/// Takes the one that is there, and leaves another.
pub fn renew(current: &mut Tx) {
    std::mem::replace(current, Tx::begin()).commit();
}

pub fn same<X>(x: X) -> X {
    x
}

pub fn keep(list: &mut Vec<Tx>, tx: Tx, counts: &mut Counts) {
    list.push(same(tx));
    counts.open = 1;
}

pub fn finish_last(list: &mut Vec<Tx>) -> bool {
    match list.pop() {
        Some(tx) => {
            tx.commit();
            true
        }
        None => false,
    }
}

pub fn finish(slot: &mut Option<Tx>) {
    if slot.is_some()
        && let Some(tx) = slot.take()
    {
        tx.abandon();
    }
}

pub fn one(finish: bool) {
    let mut tx = Tx::begin();
    let other = Tx::begin();
    renew(&mut tx);
    other.commit();
    if finish { tx.commit() } else { tx.abandon() }
}

pub fn list() -> Vec<Tx> {
    Vec::new()
}

fn main() {
    one(true);
    one(false);
    assert_eq!(BEGUN.load(Relaxed), 6);
    assert_eq!(FINISHED.load(Relaxed), 6);
    println!("every value is finished, and the first rule refuses the program");
}
