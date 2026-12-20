//! Both increments must be visible after joining.
#![cfg(loom)]

use queue::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

#[test]
fn two_completions() {
    loom::model(|| {
        let count = Arc::new(AtomicUsize::new(0));
        let other = Arc::clone(&count);
        let worker = loom::thread::spawn(move || queue::complete(&other));
        queue::complete(&count);
        worker.join().unwrap();
        assert_eq!(count.load(Ordering::SeqCst), 2, "lost completion");
    });
}
