//! What a kernel's state, commands and events are made of.
use std::collections::{BTreeMap, BTreeSet};
use std::{fmt::Debug, hash::Hash};

/// A value: it can be compared, hashed and printed, so that an explorer can tell whether it has seen it. It has no
/// `Clone`, because a pool or an open obligation in a state must not be doubled by the product; the explorer alone holds
/// an [`Explorer`], and so it alone can copy. `#[derive(Data)]` writes the impl from the parts.
pub trait Data: Eq + Hash + Debug + 'static {
    fn copy(&self, by: &Explorer) -> Self;
}

/// The right to copy a state. Only `explore` makes one.
pub struct Explorer(pub(super) ());

/// No value: the events of a program that never waits, the pass of a program that has no check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Never {}
use tauten_iface_macros::Data;

macro_rules! by_value { ($($t:ty)*) => { $(impl Data for $t { fn copy(&self, _: &Explorer) -> Self { self.clone() } })* } }
// No floating-point number: equality is not the identity of its values.
by_value! { () bool char u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize String &'static str std::num::NonZeroU8 crate::Refused }

impl<T: Data> Data for Vec<T> { fn copy(&self, by: &Explorer) -> Self { self.iter().map(|x| x.copy(by)).collect() } }
impl<T: Data> Data for Box<T> { fn copy(&self, by: &Explorer) -> Self { Box::new((**self).copy(by)) } }
impl<T: Data, const N: usize> Data for [T; N] { fn copy(&self, by: &Explorer) -> Self { std::array::from_fn(|i| self[i].copy(by)) } }
impl<T: Data> Data for Option<T> { fn copy(&self, by: &Explorer) -> Self { self.as_ref().map(|x| x.copy(by)) } }
impl<T: Data, E: Data> Data for Result<T, E> {
    fn copy(&self, by: &Explorer) -> Self { self.as_ref().map(|x| x.copy(by)).map_err(|e| e.copy(by)) }
}
impl<A: Data, B: Data> Data for (A, B) { fn copy(&self, by: &Explorer) -> Self { (self.0.copy(by), self.1.copy(by)) } }
impl<K: Data + Ord, V: Data> Data for BTreeMap<K, V> {
    fn copy(&self, by: &Explorer) -> Self { self.iter().map(|(k, v)| (k.copy(by), v.copy(by))).collect() }
}
impl<T: Data + Ord> Data for BTreeSet<T> { fn copy(&self, by: &Explorer) -> Self { self.iter().map(|x| x.copy(by)).collect() } }
