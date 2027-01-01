//! A pool, as a state can hold it. What its operations promise about later calls is on wiki page 4.
use super::{Data, Explorer};
use std::marker::PhantomData;

/// Gives each pool its own number. The loop makes the one issuer of a program and lends it to `Kernel::init`; no
/// product can make one.
pub struct Issuer(u32);
impl Issuer { pub(super) fn of_the_loop() -> Issuer { Issuer(0) } }

/// It has no `Clone`: two copies would both accept a handle that only one of them issued.
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Pool<X> { id: u32, slots: Vec<(u32, Option<X>)> }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Handle<X> { pool: u32, index: usize, generation: u32, of: PhantomData<fn() -> X> }

impl<X> Pool<X> {
    pub fn new(issuer: &mut Issuer) -> Self { issuer.0 += 1; Pool { id: issuer.0, slots: vec![] } }
    pub fn insert(&mut self, x: X) -> Handle<X> {
        // A slot that has used its last number is never used again.
        let free = self.slots.iter().position(|(generation, held)| held.is_none() && *generation < u32::MAX);
        let index = free.unwrap_or_else(|| { self.slots.push((0, None)); self.slots.len() - 1 });
        self.slots[index].1 = Some(x);
        Handle { pool: self.id, index, generation: self.slots[index].0, of: PhantomData }
    }
    pub fn get(&self, h: &Handle<X>) -> Option<&X> {
        self.slots.get(h.index).filter(|s| h.pool == self.id && s.0 == h.generation).and_then(|s| s.1.as_ref())
    }
    pub fn remove(&mut self, h: &Handle<X>) -> Option<X> {
        let slot = self.slots.get_mut(h.index).filter(|s| h.pool == self.id && s.0 == h.generation)?;
        let held = slot.1.take()?;
        slot.0 = slot.0.saturating_add(1);
        Some(held)
    }
}
impl<X: Data> Data for Pool<X> {
    fn copy(&self, by: &Explorer) -> Self { Pool { id: self.id, slots: self.slots.iter().map(|(g, x)| (*g, x.copy(by))).collect() } }
}
impl<X: Data> Data for Handle<X> {
    fn copy(&self, _: &Explorer) -> Self { Handle { of: PhantomData, ..*self } }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_handle_is_good_in_its_pool_until_it_is_removed() {
        let mut issuer = Issuer::of_the_loop();
        let (mut a, mut b) = (Pool::new(&mut issuer), Pool::new(&mut issuer));
        let (x, y) = (a.insert(1), b.insert(2));
        assert_eq!((a.get(&x), b.get(&x), b.get(&y)), (Some(&1), None, Some(&2)));
        assert_eq!((a.remove(&x), a.remove(&x)), (Some(1), None));
        let again = a.insert(3);
        assert_eq!((a.get(&x), a.get(&again)), (None, Some(&3)));
    }
}
