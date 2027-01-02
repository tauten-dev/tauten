//! Targets: C, obligation (page 3)
//! Shows: an obligation is put into the owned side of a `Cow`, and ends there without a finisher.
//! Why: the type `Cow<'_, Name>` names `Name`, which owns nothing. Its field is a `<Name as ToOwned>::Owned`, and that is a `Tx`.

use std::borrow::{Borrow, Cow};
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static ENDED: AtomicU32 = AtomicU32::new(0);
static FINISHED: AtomicU32 = AtomicU32::new(0);

/// An obligation: every value must end in `commit`.
pub struct Tx(Name);

/// As the macro of the library writes it, so that the compiler keeps the places where a value ends.
impl Drop for Tx {
    fn drop(&mut self) {
        ENDED.fetch_add(1, Relaxed);
    }
}

impl Tx {
    pub fn commit(self) {
        FINISHED.fetch_add(1, Relaxed);
    }
}

/// What a `Tx` can be borrowed as.
pub struct Name;

impl Borrow<Name> for Tx {
    fn borrow(&self) -> &Name {
        &self.0
    }
}

impl ToOwned for Name {
    type Owned = Tx;
    fn to_owned(&self) -> Tx {
        Tx(Name)
    }
}

pub fn lose() {
    let _kept: Cow<'static, Name> = Cow::Owned(Tx(Name));
}

fn main() {
    lose();
    assert!(ENDED.load(Relaxed) == 1 && FINISHED.load(Relaxed) == 0);
    println!("one obligation was made, and it ended without a finisher");
}
