//! A counter with interchangeable synchronization primitives.
#[cfg(loom)]
pub use loom::sync;
#[cfg(not(loom))]
pub use std::sync;

use sync::atomic::{AtomicUsize, Ordering};

/// Add one completion.
pub fn complete(count: &AtomicUsize) {
    #[cfg(not(feature = "fault"))]
    count.fetch_add(1, Ordering::SeqCst);
    #[cfg(feature = "fault")]
    count.store(count.load(Ordering::SeqCst) + 1, Ordering::SeqCst);
}
