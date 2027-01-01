//! Targets: Rule NV (page 4)
//! Shows: a function that reports "missing" for every failure, with an error type of three
//!   variants.
//! Why: all errors are one class, so the two that never occur are owed nothing.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpenError {
    Missing,
    Locked,
    Corrupt,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Entry {
    Present,
    Absent,
    Busy,
    Broken,
}

pub fn open(entry: Entry) -> Result<(), OpenError> {
    if entry == Entry::Present {
        Ok(())
    } else {
        Err(OpenError::Missing)
    }
}

fn law(entry: Entry, out: &Result<(), OpenError>) -> bool {
    out.is_ok() == (entry == Entry::Present)
}

fn main() {
    for e in [Entry::Present, Entry::Absent, Entry::Busy, Entry::Broken] {
        assert!(law(e, &open(e)));
        assert!(!matches!(open(e), Err(OpenError::Locked | OpenError::Corrupt)));
    }
    println!("two of three errors never occur; both classes, Ok and Err, have a case");
}
