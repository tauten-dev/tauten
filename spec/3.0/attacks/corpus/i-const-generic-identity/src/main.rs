//! Targets: Identity of instances (page 1, 1.1)
//! Shows: `read::<true>()` changes a global and `read::<false>()` does not; the design gives
//!   both one identity.
//! Why: `Inst` is a definition with its type arguments. The argument here is a constant, which
//!   the tuple has no place for.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static READS: AtomicU32 = AtomicU32::new(0);

pub fn read<const COUNTED: bool>() -> u32 {
    if COUNTED { READS.fetch_add(1, Relaxed) } else { 0 }
}

fn main() {
    assert_eq!((read::<false>(), read::<false>()), (0, 0));
    assert_ne!(read::<true>(), read::<true>());
    println!("one key, two functions: one pure, one counting");
}
