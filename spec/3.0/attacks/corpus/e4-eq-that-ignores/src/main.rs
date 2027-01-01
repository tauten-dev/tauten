//! Targets: E4 (page 2)
//! Shows: two names that the product's own `==` calls equal, two answers. `Cow` of the standard
//!   library does the same with its variant.
//! Why: "equal as data" is not defined. If it means the type's `==`, which is what a law
//!   written in Rust compares with, this breaks E4; if it means structure, no law can state it.

use std::borrow::Cow;

pub struct HeaderName {
    pub bytes: [u8; 4],
}

impl PartialEq for HeaderName {
    fn eq(&self, other: &Self) -> bool {
        self.bytes.eq_ignore_ascii_case(&other.bytes)
    }
}

pub fn initial(name: &HeaderName) -> u8 {
    name.bytes[0]
}

pub fn is_borrowed(text: &Cow<'_, [u8]>) -> bool {
    matches!(text, Cow::Borrowed(_))
}

fn main() {
    let (a, b) = (HeaderName { bytes: *b"Host" }, HeaderName { bytes: *b"host" });
    assert!(a == b);
    assert_ne!(initial(&a), initial(&b));
    let (c, d) = (Cow::Borrowed(&b"x"[..]), Cow::Owned(b"x".to_vec()));
    assert!(c == d);
    assert_ne!(is_borrowed(&c), is_borrowed(&d));
    println!("equal header names, two first bytes; equal texts, two answers");
}
