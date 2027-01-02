//! Targets: C, obligation (page 3)
//! Shows: functions of the standard library after which an obligation never ends, or ends unfinished, one in each function.
//! Why: each is refused by name, and a line that is lost has to be noticed.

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

pub fn dropped() {
    drop(Tx::begin());
}
pub fn forgotten() {
    std::mem::forget(Tx::begin());
}
pub fn kept_from_dropping() {
    let _tx = std::mem::ManuallyDrop::new(Tx::begin());
}
pub fn perhaps() {
    let _tx = std::mem::MaybeUninit::new(Tx::begin());
}
pub fn leaked() {
    Box::leak(Box::new(Tx::begin()));
}
pub fn an_address() {
    let _ = Box::into_raw(Box::new(Tx::begin()));
}
pub fn counted() {
    let _tx = std::rc::Rc::new(Tx::begin());
}
pub fn counted_by_threads() {
    let _tx = std::sync::Arc::new(Tx::begin());
}

fn main() {
    dropped();
    forgotten();
    kept_from_dropping();
    perhaps();
    leaked();
    an_address();
    counted();
    counted_by_threads();
    assert_eq!((BEGUN.load(Relaxed), FINISHED.load(Relaxed)), (8, 0));
    println!("begun: 8, finished: 0");
}
