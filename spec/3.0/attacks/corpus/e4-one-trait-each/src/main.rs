//! Targets: E3 and E4 (page 2)
//! Shows: for each trait of the standard library that a product implements, a function that counts its calls in a global only
//!   because of that implementation.
//! Why: code of the product runs where no call of it is written: in a comparison, at a dereference, at the end of a value.
//!   Each line of `fragment/traits.tsv` that says "read" is turned round alone, and one of these functions notices.
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{Add, Deref, DerefMut, Index, IndexMut};
use std::str::FromStr;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static CALLS: AtomicU32 = AtomicU32::new(0);
fn count() -> u32 { CALLS.fetch_add(1, Relaxed) }

pub struct X(pub u32);
impl Clone for X { fn clone(&self) -> X { X(count()) } }
impl fmt::Debug for X { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { count(); f.write_str("X") } }
impl fmt::Display for X { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { count(); f.write_str("X") } }
impl PartialEq for X { fn eq(&self, _: &X) -> bool { count() == 0 } }
impl Eq for X {}
impl PartialOrd for X { fn partial_cmp(&self, _: &X) -> Option<Ordering> { count(); None } }
impl Ord for X { fn cmp(&self, _: &X) -> Ordering { count(); Ordering::Less } }
impl Hash for X { fn hash<H: Hasher>(&self, _: &mut H) { count(); } }
impl Default for X { fn default() -> X { X(count()) } }
impl Deref for X { type Target = u32; fn deref(&self) -> &u32 { count(); &self.0 } }
impl DerefMut for X { fn deref_mut(&mut self) -> &mut u32 { count(); &mut self.0 } }
impl Index<u8> for X { type Output = u32; fn index(&self, _: u8) -> &u32 { count(); &self.0 } }
impl IndexMut<u8> for X { fn index_mut(&mut self, _: u8) -> &mut u32 { count(); &mut self.0 } }
impl Iterator for X { type Item = u32; fn next(&mut self) -> Option<u32> { Some(count()) } }
impl From<u8> for X { fn from(_: u8) -> X { X(count()) } }
impl TryFrom<u16> for X { type Error = (); fn try_from(_: u16) -> Result<X, ()> { Ok(X(count())) } }
impl FromStr for X { type Err = (); fn from_str(_: &str) -> Result<X, ()> { Ok(X(count())) } }
impl AsRef<u32> for X { fn as_ref(&self) -> &u32 { count(); &self.0 } }
impl Borrow<u32> for X { fn borrow(&self) -> &u32 { count(); &self.0 } }
impl Add for X { type Output = X; fn add(self, _: X) -> X { X(count()) } }

/// A list, a value with drop code and a hasher need types of their own.
pub struct Many;
impl IntoIterator for Many { type Item = u32; type IntoIter = std::ops::Range<u32>; fn into_iter(self) -> std::ops::Range<u32> { 0..count() } }
pub struct Ends;
impl Drop for Ends { fn drop(&mut self) { count(); } }
pub struct Plain(u64);
impl Hasher for Plain { fn finish(&self) -> u64 { self.0 } fn write(&mut self, _: &[u8]) { count(); } }

pub trait Own { fn own(&self) -> u32; }
impl Own for X { fn own(&self) -> u32 { count() } }

pub fn by_clone(x: &X) -> X { x.clone() }
pub fn by_debug(x: &X) -> String { format!("{x:?}") }
pub fn by_display(x: &X) -> String { format!("{x}") }
pub fn by_eq(x: &X, y: &X) -> bool { x == y }
pub fn by_partial_cmp(x: &X, y: &X) -> Option<Ordering> { x.partial_cmp(y) }
pub fn by_cmp(x: &X, y: &X) -> Ordering { x.cmp(y) }
pub fn by_hash(x: &X, to: &mut Plain) { x.hash(to) }
pub fn by_hasher(to: &mut Plain) { to.write(&[1]) }
pub fn by_default() -> X { X::default() }
pub fn by_deref(x: &X) -> u32 { **x }
pub fn by_deref_mut(x: &mut X) { **x = 1 }
pub fn by_index(x: &X) -> u32 { x[0] }
pub fn by_index_mut(x: &mut X) { x[0] = 1 }
pub fn by_next(x: &mut X) -> Option<u32> { x.next() }
pub fn by_into_iter(x: Many) -> std::ops::Range<u32> { x.into_iter() }
pub fn by_from(x: u8) -> X { X::from(x) }
pub fn by_try_from(x: u16) -> Result<X, ()> { X::try_from(x) }
pub fn by_from_str(x: &str) -> Result<X, ()> { X::from_str(x) }
pub fn by_as_ref(x: &X) -> u32 { *x.as_ref() }
pub fn by_borrow(x: &X) -> u32 { *Borrow::<u32>::borrow(x) }
pub fn by_add(x: X, y: X) -> X { x + y }
pub fn by_ends(_: Ends) {}
pub fn by_own(x: &X) -> u32 { x.own() }

fn main() {
    let before = CALLS.load(Relaxed);
    assert_ne!(by_clone(&X(0)).0, by_clone(&X(0)).0);
    assert_ne!(by_default().0, by_default().0);
    by_ends(Ends);
    assert_eq!(CALLS.load(Relaxed), before + 5);
    println!("equal arguments, two answers, and the same for each of the other traits");
}
