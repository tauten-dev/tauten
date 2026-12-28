//! Lean-proved generational arena [`Pool<T>`] (`#216`, Sovel `A05`/`A06`/`A07`).
//!
//! All slot-lifecycle transitions (`alloc_slot`, `free_slot`, `is_live`,
//! `valid_pair`) are executed by the Charon/Aeneas-extracted, Lean-proved
//! `tauten-pool-kernel`:
//! - **A06 (non-wrapping generations)**: removing a slot at `u64::MAX` retires
//!   it permanently instead of wrapping to `0` and forging a stale handle.
//! - **A05 (disjoint `edit_pair`)**: `edit_pair(a, b)` uses Lean-proved
//!   `valid_pair` + safe `slice::split_at_mut` (zero `unsafe`!).
//! - **A07 (container borrow stability)**: `&mut self` is held for the lifetime
//!   of returned `&mut T` references, preventing structural mutation while
//!   elements are borrowed.

use std::marker::PhantomData;

use tauten_pool_kernel::{
    AllocAction, RawHandle, SlotMeta, alloc_slot, free_slot, is_live, valid_pair,
};

/// Typed generational handle into a [`Pool<T>`].
#[derive(Debug)]
pub struct Handle<T> {
    raw: RawHandle,
    _marker: PhantomData<fn() -> T>,
}

impl<T> Clone for Handle<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Handle<T> {}

impl<T> PartialEq for Handle<T> {
    fn eq(&self, other: &Self) -> bool {
        self.raw == other.raw
    }
}

impl<T> Eq for Handle<T> {}

impl<T> Handle<T> {
    pub const fn index(self) -> usize {
        self.raw.index
    }

    pub const fn generation(self) -> u64 {
        self.raw.generation
    }
}

/// Safe generational arena backed by Lean-proved `tauten-pool-kernel`.
#[derive(Debug, Clone)]
pub struct Pool<T> {
    meta: Vec<SlotMeta>,
    values: Vec<Option<T>>,
    len: usize,
}

impl<T> Default for Pool<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Pool<T> {
    pub const fn new() -> Self {
        Self {
            meta: Vec::new(),
            values: Vec::new(),
            len: 0,
        }
    }

    pub const fn len(&self) -> usize {
        self.len
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Insert `value`, returning a generational [`Handle<T>`].
    pub fn insert(&mut self, value: T) -> Handle<T> {
        let raw = match alloc_slot(&mut self.meta) {
            AllocAction::Reuse(h) => {
                self.values[h.index] = Some(value);
                h
            }
            AllocAction::Push(h) => {
                self.values.push(Some(value));
                h
            }
        };
        self.len += 1;
        Handle {
            raw,
            _marker: PhantomData,
        }
    }

    /// Check whether `handle` currently points to a live entry.
    pub fn contains(&self, handle: Handle<T>) -> bool {
        is_live(&self.meta, handle.raw)
    }

    /// Borrow a live entry immutably. Returns `None` for stale handles.
    pub fn get(&self, handle: Handle<T>) -> Option<&T> {
        if !is_live(&self.meta, handle.raw) {
            return None;
        }
        self.values.get(handle.raw.index)?.as_ref()
    }

    /// Borrow a live entry mutably. Returns `None` for stale handles.
    pub fn get_mut(&mut self, handle: Handle<T>) -> Option<&mut T> {
        if !is_live(&self.meta, handle.raw) {
            return None;
        }
        self.values.get_mut(handle.raw.index)?.as_mut()
    }

    /// Remove a live entry, invalidating `handle` immediately and advancing the
    /// slot generation without wrapping (`A06`).
    pub fn remove(&mut self, handle: Handle<T>) -> Option<T> {
        if !free_slot(&mut self.meta, handle.raw) {
            return None;
        }
        self.len -= 1;
        self.values[handle.raw.index].take()
    }

    /// Borrow two distinct live entries mutably at the same time (`Sovel A05`),
    /// using Lean-proved `valid_pair` and 100% safe `split_at_mut`.
    /// Returns `None` if either handle is stale or if `a` and `b` alias the
    /// same slot.
    pub fn edit_pair(&mut self, a: Handle<T>, b: Handle<T>) -> Option<(&mut T, &mut T)> {
        if !valid_pair(&self.meta, a.raw, b.raw) {
            return None;
        }
        let ia = a.raw.index;
        let ib = b.raw.index;
        if ia < ib {
            let (left, right) = self.values.split_at_mut(ib);
            Some((left[ia].as_mut()?, right[0].as_mut()?))
        } else {
            let (left, right) = self.values.split_at_mut(ia);
            Some((right[0].as_mut()?, left[ib].as_mut()?))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pool_insert_remove_stale_and_edit_pair() {
        let mut pool = Pool::new();
        let h1 = pool.insert(10u32);
        let h2 = pool.insert(20u32);
        assert_eq!(pool.len(), 2);

        // Disjoint edit_pair works in both orders and rejects aliasing (A05).
        assert!(pool.edit_pair(h1, h1).is_none());
        let (a, b) = pool.edit_pair(h1, h2).unwrap();
        *a += 5;
        *b += 7;
        let (b2, a2) = pool.edit_pair(h2, h1).unwrap();
        assert_eq!((*a2, *b2), (15, 27));

        // Removing h1 invalidates h1 even after slot reuse (A06).
        assert_eq!(pool.remove(h1), Some(15));
        assert!(pool.get(h1).is_none());
        assert!(pool.edit_pair(h1, h2).is_none());
        let h3 = pool.insert(99);
        assert_eq!(h3.index(), h1.index());
        assert_eq!(h3.generation(), h1.generation() + 1);
        assert!(pool.get(h1).is_none());
        assert_eq!(pool.get(h3), Some(&99));
    }
}
