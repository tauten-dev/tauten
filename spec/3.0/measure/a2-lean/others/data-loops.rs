//! The same with a loop for the `Vec`, a `match` for the `Option`, and the two arrays by value.
use std::{fmt::Debug, hash::Hash};
pub trait Data: Eq + Hash + Debug + 'static {
    fn copy(&self, by: &Explorer) -> Self;
}
pub struct Explorer(());
macro_rules! by_value { ($($t:ty)*) => { $(impl Data for $t { fn copy(&self, _: &Explorer) -> Self { *self } })* } }
by_value! { bool u8 u32 u64 [u8; 32] [u8; 16] }
impl<T: Data> Data for Vec<T> {
    fn copy(&self, by: &Explorer) -> Self {
        let mut out = Vec::new();
        let all: &[T] = self;
        for x in all { out.push(x.copy(by)); }
        out
    }
}
impl<T: Data> Data for Option<T> { fn copy(&self, by: &Explorer) -> Self { match self { Some(x) => Some(x.copy(by)), None => None } } }
impl<A: Data, B: Data> Data for (A, B) { fn copy(&self, by: &Explorer) -> Self { (self.0.copy(by), self.1.copy(by)) } }
