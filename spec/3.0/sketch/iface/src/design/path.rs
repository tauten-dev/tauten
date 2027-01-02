//! A path below a root, and literals over text.
use crate::Refused;
use tauten_iface_macros::Data;

/// A path of one or more entries below a root, or `.` for the root itself. Never absolute, never above the root.
/// It says nothing of symbolic links: an entry on the way that is a link is followed by the system.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
#[crate::refined(is_path)]
pub struct RelPath(String);

pub const fn is_path(text: &str) -> bool {
    let b = text.as_bytes();
    if b.len() == 1 && b[0] == b'.' { return true }
    let (mut i, mut from) = (0, 0);
    while i <= b.len() {
        if i == b.len() || b[i] == b'/' {
            let n = i - from;
            if n == 0 || (n == 1 && b[from] == b'.') || (n == 2 && b[from] == b'.' && b[from + 1] == b'.') { return false }
            from = i + 1;
        } else if b[i] == 0 { return false }
        i += 1;
    }
    true
}

impl RelPath {
    pub fn root() -> RelPath { RelPath(".".into()) }
    pub fn child(&self, entry: &str) -> Result<RelPath, Refused> {
        if entry == "." || entry.contains('/') { return Err(Refused) }
        RelPath::try_new(if self.0 == "." { entry.into() } else { format!("{}/{entry}", self.0) })
    }
    /// The directory that holds this entry. The root's is the root.
    pub fn parent(&self) -> RelPath { RelPath(self.0.rsplit_once('/').map_or(".", |(dir, _)| dir).into()) }
    /// The name beside this one under which publication writes first.
    pub(super) fn beside(&self, n: u32) -> RelPath { RelPath(format!("{}.tauten-{n}", self.0)) }
}

/// `text!(KeyId, "ann")`: a value of a type that `refined` made over text, from a literal. The predicate is evaluated
/// while the product compiles, so a bad literal is a compiler error and no branch for it is written.
#[macro_export]
macro_rules! text {
    ($type:ty, $literal:literal) => {{
        const { assert!(<$type>::holds($literal), "the literal is not in the type") };
        match <$type>::try_new($literal) { Ok(value) => value, Err(_) => unreachable!() }
    }};
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_path_stays_below_its_root() {
        for good in [".", "a", "a/b.c", "..a", "a/...", "é"] { assert!(is_path(good), "{good}"); }
        for bad in ["", "/", "/a", "a/", "a//b", "..", "a/..", "../a", "./a", "a/.", "a\0"] { assert!(!is_path(bad), "{bad}"); }
        let (a, root) = (RelPath::try_new("a/b").unwrap(), RelPath::root());
        assert_eq!((a.parent().get(), a.parent().parent().get(), root.parent().get()), ("a", ".", "."));
        assert_eq!((root.child("x").unwrap().get(), a.child("x").unwrap().get()), ("x", "a/b/x"));
        for bad in ["..", ".", "", "x/y"] { assert!(a.child(bad).is_err() && root.child(bad).is_err(), "{bad}"); }
    }
}
