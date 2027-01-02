//! Hashes, and sets of them as lists that rise strictly.

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Hash256(pub [u8; 32]);
/// A text, by its hash. Who makes one keeps the text beside it, for the reader.
pub type Name = Hash256;

/// A set of hashes, as a list that rises strictly. So equal sets are equal lists. Only [`Hashes::checked`] makes one.
#[derive(Clone, PartialEq, Eq)]
pub struct Hashes(Vec<Hash256>);
impl Hashes {
    /// Nothing for a list that is not sorted, or that has a member twice.
    pub fn checked(list: Vec<Hash256>) -> Option<Hashes> {
        if rising(&list) { Some(Hashes(list)) } else { None }
    }
    pub fn list(&self) -> &[Hash256] {
        &self.0
    }
}

fn rising(list: &[Hash256]) -> bool {
    let mut i = 1;
    while i < list.len() {
        if !before(&list[i - 1], &list[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The first byte that differs decides.
fn before(a: &Hash256, b: &Hash256) -> bool {
    let mut i = 0;
    while i < 32 {
        if a.0[i] < b.0[i] {
            return true;
        }
        if b.0[i] < a.0[i] {
            return false;
        }
        i += 1;
    }
    false
}

/// Is every member of `a` a member of `b`?
pub(crate) fn within(a: &[Hash256], b: &[Hash256]) -> bool {
    for x in a {
        if !holds(b, x) {
            return false;
        }
    }
    true
}

fn holds(list: &[Hash256], x: &Hash256) -> bool {
    for y in list {
        if *y == *x {
            return true;
        }
    }
    false
}
