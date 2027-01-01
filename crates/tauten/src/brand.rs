//! Zero-cost generative lifetime branding [`Brand<'id>`] (`#216`, Sovel `A03`/`A97`).
//!
//! Prevents mixing indices or handles created for one container/session with a
//! different container/session at compile time via an invariant existential
//! lifetime `'id` (`PhantomData<fn(&'id ()) -> &'id ()>`).
//!
//! An id belongs to the scope of one [`with_brand`] call, not to one container:
//!
//! - Ids of two scopes do not mix:
//!
//!   ```compile_fail,E0521
//!   use tauten::brand::{BrandedVec, with_brand};
//!   with_brand(|a| with_brand(|b| {
//!       let id = BrandedVec::new(a).push(1);
//!       let mut other = BrandedVec::new(b);
//!       other.push(2);
//!       other.get(id);
//!   }));
//!   ```
//! - Two containers with the same brand accept each other's ids, and so do a
//!   [`BrandedVec`] and its clone. Use one brand per container.
//! - [`Brand::tag`] makes an id from any value, so [`BrandedVec::get`] can panic.

use std::marker::PhantomData;

/// Zero-sized generative brand token with an invariant lifetime `'id`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Brand<'id> {
    _invariant: PhantomData<fn(&'id ()) -> &'id ()>,
}

/// An identifier or index permanently branded to one [`Brand<'id>`] scope.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Id<'id, T> {
    raw: T,
    _brand: Brand<'id>,
}

impl<'id, T: Clone> Clone for Id<'id, T> {
    fn clone(&self) -> Self {
        Self {
            raw: self.raw.clone(),
            _brand: self._brand,
        }
    }
}

impl<'id, T: Copy> Copy for Id<'id, T> {}

impl<'id> Brand<'id> {
    /// Mint a branded [`Id<'id, T>`] tied to this brand's lifetime `'id`.
    #[inline]
    pub const fn tag<T>(self, raw: T) -> Id<'id, T> {
        Id { raw, _brand: self }
    }
}

impl<'id, T> Id<'id, T> {
    /// Inspect the underlying value without losing brand safety on the ID itself.
    #[inline]
    pub const fn get(&self) -> &T {
        &self.raw
    }

    #[inline]
    pub fn into_inner(self) -> T {
        self.raw
    }
}

/// Run `f` with a fresh, unforgeable generative [`Brand<'id>`].
///
/// Two calls to `with_brand` produce distinct invariant lifetimes `'id1` and
/// `'id2`, so an `Id<'id1, usize>` cannot be passed where an `Id<'id2, usize>`
/// is expected (`Sovel A03/A97`).
#[inline]
pub fn with_brand<R>(f: impl for<'id> FnOnce(Brand<'id>) -> R) -> R {
    f(Brand {
        _invariant: PhantomData,
    })
}

/// A simple branded vector demonstrating zero-cost cross-instance ID isolation.
#[derive(Debug, Clone)]
pub struct BrandedVec<'id, T> {
    items: Vec<T>,
    brand: Brand<'id>,
}

impl<'id, T> BrandedVec<'id, T> {
    pub const fn new(brand: Brand<'id>) -> Self {
        Self {
            items: Vec::new(),
            brand,
        }
    }

    pub fn push(&mut self, value: T) -> Id<'id, usize> {
        let idx = self.items.len();
        self.items.push(value);
        self.brand.tag(idx)
    }

    pub fn get(&self, id: Id<'id, usize>) -> &T {
        &self.items[id.raw]
    }

    pub fn get_mut(&mut self, id: Id<'id, usize>) -> &mut T {
        &mut self.items[id.raw]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn branded_vec_roundtrip() {
        let sum = with_brand(|b| {
            let mut v = BrandedVec::new(b);
            let i0 = v.push(10);
            let i1 = v.push(32);
            *v.get_mut(i0) += 1;
            *v.get(i0) + *v.get(i1)
        });
        assert_eq!(sum, 43);
    }
}
