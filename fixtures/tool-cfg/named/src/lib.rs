//! A project-named cfg can select the same synchronization shim.
#[cfg(queue_loom)]
pub use loom::sync;
#[cfg(not(queue_loom))]
pub use std::sync;

#[cfg(all(test, queue_loom))]
mod tests {
    #[test]
    fn empty() {
        loom::model(|| {
            let count = super::sync::atomic::AtomicUsize::new(0);
            assert_eq!(count.into_inner(), 0);
        });
    }
}
