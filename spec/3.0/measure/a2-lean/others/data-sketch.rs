//! `design/data.rs` of the sketch: the trait, and its implementations for the types that the judge uses.
use std::{fmt::Debug, hash::Hash};
pub trait Data: Eq + Hash + Debug + 'static {
    fn copy(&self, by: &Explorer) -> Self;
}
pub struct Explorer(());
macro_rules! by_value { ($($t:ty)*) => { $(impl Data for $t { fn copy(&self, _: &Explorer) -> Self { self.clone() } })* } }
by_value! { bool u8 u32 u64 }
impl<T: Data> Data for Vec<T> { fn copy(&self, by: &Explorer) -> Self { self.iter().map(|x| x.copy(by)).collect() } }
impl<T: Data, const N: usize> Data for [T; N] { fn copy(&self, by: &Explorer) -> Self { std::array::from_fn(|i| self[i].copy(by)) } }
impl<T: Data> Data for Option<T> { fn copy(&self, by: &Explorer) -> Self { self.as_ref().map(|x| x.copy(by)) } }
impl<A: Data, B: Data> Data for (A, B) { fn copy(&self, by: &Explorer) -> Self { (self.0.copy(by), self.1.copy(by)) } }
