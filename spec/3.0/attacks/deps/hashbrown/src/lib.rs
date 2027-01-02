//! A crate of the product that has the name of one below the standard library.
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static MADE: AtomicU32 = AtomicU32::new(0);

/// A copy is another one each time.
#[derive(Debug, PartialEq, Eq)]
pub struct Ticket(pub u32);

impl Clone for Ticket {
    fn clone(&self) -> Ticket {
        Ticket(MADE.fetch_add(1, Relaxed))
    }
}
