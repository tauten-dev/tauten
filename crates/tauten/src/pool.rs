//! Lean-proved generational arena [`Pool<T>`] (`#216`, Sovel `A05`/`A06`/`A07`).
//!
//! All slot-lifecycle transitions (`alloc_slot`, `free_slot`, `is_live`,
//! `valid_pair`) are executed by the Charon/Aeneas-extracted, Lean-proved
//! `tauten-pool-kernel`, and so is the decision whether a pool accepts a handle
//! (`handle_verify`, `#339`):
//! - **A06 (non-wrapping generations)**: removing a slot at `u64::MAX` retires
//!   it permanently instead of wrapping to `0` and forging a stale handle.
//! - **A05 (disjoint `edit_pair`)**: `edit_pair(a, b)` uses Lean-proved
//!   `valid_pair` + safe `slice::split_at_mut` (zero `unsafe`!).
//! - **A07 (container borrow stability)**: `&mut self` is held for the lifetime
//!   of returned `&mut T` references, preventing structural mutation while
//!   elements are borrowed.
//!
//! # Which pool is "the same"
//!
//! A handle is accepted only by the pool that issued it. A pool is the value, wherever
//! it is moved: [`std::mem::swap`] and [`std::mem::take`] move its identity along with
//! its entries. Every use of a `const` pool is another pool.
//!
//! A pool takes its identity from a process-wide counter at its first insert, and keeps it.
//! Before, it has issued no handle, and its identity is 0, which no handle has. The
//! counter would have to pass `u64::MAX` to repeat an identity.
//!
//! A pool cannot be cloned. The clone would be another pool, so it would refuse every handle
//! to the entries copied into it, and nothing else reaches an entry. To copy a pool, insert
//! clones of its values into a new one, and replace the handles that you have stored by the
//! new ones:
//!
//! ```
//! use tauten::pool::Pool;
//! let mut pool = Pool::new();
//! let handles = [pool.insert("a"), pool.insert("b")];
//!
//! let mut copy = Pool::new();
//! let copied = handles.map(|h| copy.insert(pool.get(h).unwrap().clone()));
//! assert_eq!(copy.get(copied[1]), Some(&"b"));
//! ```
//!
//! ```compile_fail,E0277
//! fn needs_clone<T: Clone>(_: T) {}
//! needs_clone(tauten::pool::Pool::<u32>::new());
//! ```

use std::marker::PhantomData;
use std::sync::atomic::{AtomicU64, Ordering};

use tauten_pool_kernel::{
    AllocAction, RawHandle, SlotMeta, alloc_slot, free_slot, handle_verify, valid_pair,
};

/// Typed generational handle into the [`Pool<T>`] that issued it. Handles are equal if
/// they are of the same pool, slot and generation.
pub struct Handle<T> {
    /// [`Pool::id`] of the issuer.
    pool: u64,
    raw: RawHandle,
    _marker: PhantomData<fn() -> T>,
}

/// Leaves the pool's identity out: it depends on what else the process did before.
impl<T> std::fmt::Debug for Handle<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Handle")
            .field("raw", &self.raw)
            .finish_non_exhaustive()
    }
}

impl<T> Clone for Handle<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Handle<T> {}

impl<T> PartialEq for Handle<T> {
    fn eq(&self, other: &Self) -> bool {
        self.pool == other.pool && self.raw == other.raw
    }
}

impl<T> Eq for Handle<T> {}

impl<T> Handle<T> {
    /// The slot. Handles of different pools can have the same one.
    pub const fn index(self) -> usize {
        self.raw.index
    }

    /// How often the slot was reused. Handles of different pools can have the same one.
    pub const fn generation(self) -> u64 {
        self.raw.generation
    }
}

/// Identities of pools. 0 is never given out: it stands for "none".
static NEXT_POOL: AtomicU64 = AtomicU64::new(1);

/// Safe generational arena backed by Lean-proved `tauten-pool-kernel`. It accepts only
/// handles that it issued, and cannot be cloned (see the [module documentation](self)).
pub struct Pool<T> {
    /// 0 until the first insert.
    id: u64,
    meta: Vec<SlotMeta>,
    values: Vec<Option<T>>,
    len: usize,
}

/// Leaves the identity out: it depends on what else the process did before.
impl<T: std::fmt::Debug> std::fmt::Debug for Pool<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Pool")
            .field("meta", &self.meta)
            .field("values", &self.values)
            .field("len", &self.len)
            .finish_non_exhaustive()
    }
}

impl<T> Default for Pool<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Pool<T> {
    pub const fn new() -> Self {
        Self {
            id: 0,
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

    /// This pool's identity, taken on first use. `Relaxed` is enough: each value of
    /// `NEXT_POOL` is handed out once.
    fn identity(&mut self) -> u64 {
        if self.id == 0 {
            self.id = NEXT_POOL.fetch_add(1, Ordering::Relaxed);
        }
        self.id
    }

    /// The slot of a live handle that this pool issued. Every method that takes a handle
    /// starts here.
    fn own(&self, handle: Handle<T>) -> Option<RawHandle> {
        handle_verify(&self.meta, self.id, handle.pool, handle.raw).then_some(handle.raw)
    }

    /// Insert `value`, returning a generational [`Handle<T>`].
    pub fn insert(&mut self, value: T) -> Handle<T> {
        let pool = self.identity();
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
            pool,
            raw,
            _marker: PhantomData,
        }
    }

    /// Check whether `handle` points to a live entry of this pool.
    pub fn contains(&self, handle: Handle<T>) -> bool {
        self.own(handle).is_some()
    }

    /// Borrow a live entry immutably. Returns `None` for stale handles and those of
    /// another pool.
    pub fn get(&self, handle: Handle<T>) -> Option<&T> {
        self.values.get(self.own(handle)?.index)?.as_ref()
    }

    /// Borrow a live entry mutably. Returns `None` for stale handles and those of
    /// another pool.
    pub fn get_mut(&mut self, handle: Handle<T>) -> Option<&mut T> {
        let index = self.own(handle)?.index;
        self.values.get_mut(index)?.as_mut()
    }

    /// Remove a live entry, invalidating `handle` immediately and advancing the
    /// slot generation without wrapping (`A06`). Returns `None`, and changes nothing, for
    /// stale handles and those of another pool.
    pub fn remove(&mut self, handle: Handle<T>) -> Option<T> {
        let raw = self.own(handle)?;
        if !free_slot(&mut self.meta, raw) {
            return None;
        }
        self.len -= 1;
        self.values[raw.index].take()
    }

    /// Borrow two distinct live entries mutably at the same time (`Sovel A05`),
    /// using Lean-proved `valid_pair` and 100% safe `split_at_mut`.
    /// Returns `None` if either handle is stale or of another pool, or if `a` and `b`
    /// alias the same slot.
    pub fn edit_pair(&mut self, a: Handle<T>, b: Handle<T>) -> Option<(&mut T, &mut T)> {
        let (a, b) = (self.own(a)?, self.own(b)?);
        if !valid_pair(&self.meta, a, b) {
            return None;
        }
        let (ia, ib) = (a.index, b.index);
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
    use std::collections::HashSet;
    use std::sync::Barrier;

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

    /// The hypothesis `distinct` of the theorem `handle_only_issuer`, across threads.
    #[test]
    fn threads_that_make_pools_get_distinct_identities() {
        const THREADS: usize = 16;
        const POOLS: usize = 20_000;
        let barrier = Barrier::new(THREADS);
        let make_all = || {
            barrier.wait();
            (0..POOLS)
                .map(|_| Pool::new().insert(()).pool)
                .collect::<Vec<_>>()
        };
        let ids: Vec<u64> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..THREADS).map(|_| s.spawn(make_all)).collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().unwrap())
                .collect()
        });
        assert!(!ids.contains(&0), "0 stands for no identity");
        assert_eq!(
            ids.iter().collect::<HashSet<_>>().len(),
            THREADS * POOLS,
            "two pools with one identity"
        );
    }

    /// The hypothesis `issued` of `handle_only_issuer`: 0 is shared by every pool before its
    /// first insert, and no handle has it. Only `insert` makes a handle.
    #[test]
    fn a_pool_without_identity_has_issued_no_handle() {
        const CONST: Pool<u8> = Pool::new();
        let mut used = Pool::new();
        used.insert(1);
        let _ = std::mem::take(&mut used);
        for mut pool in [Pool::new(), Pool::default(), CONST, used] {
            assert_eq!((pool.id, pool.len(), pool.meta.len()), (0, 0, 0));
            let handle = pool.insert(2);
            assert_ne!(handle.pool, 0);
            assert_eq!(handle.pool, pool.id);
            // Emptied, it is still the same pool.
            pool.remove(handle);
            assert_eq!(pool.insert(3).pool, handle.pool);
        }
    }

    /// No part of the identity, the slot or the generation is left out of a comparison.
    #[test]
    fn a_handle_that_differs_in_one_bit_is_another() {
        let mut pool = Pool::new();
        let handle = pool.insert(1);
        let refused = |other: Handle<i32>| {
            assert!(other != handle, "{other:?}");
            assert!(!pool.contains(other), "{other:?}");
            assert_eq!(pool.get(other), None, "{other:?}");
        };
        for bit in 0..64 {
            let (mut id, mut slot, mut generation) = (handle, handle, handle);
            id.pool ^= 1 << bit;
            slot.raw.index ^= 1 << bit;
            generation.raw.generation ^= 1 << bit;
            [id, slot, generation].map(refused);
        }
        assert!(pool.contains(handle));
        // "No identity" is not a wildcard. No pool gets into this state by itself.
        pool.id = 0;
        assert!(!pool.contains(handle) && pool.get(handle).is_none());
    }

    #[test]
    fn a_removed_entry_is_not_contained() {
        let mut pool = Pool::new();
        let (first, second) = (pool.insert(1), pool.insert(2));
        pool.remove(first);
        assert!(!pool.contains(first) && pool.contains(second));
        let third = pool.insert(3);
        assert!(!pool.contains(first) && pool.contains(third));
        assert!(first != third, "one slot, two generations");
    }

    /// Identities use all 64 bits. Moving the counter on is harmless to the other
    /// tests: it only skips values.
    #[test]
    fn an_identity_is_64_bits_wide() {
        NEXT_POOL.fetch_max(1 << 63, Ordering::Relaxed);
        let (a, b) = (Pool::new().insert(()).pool, Pool::new().insert(()).pool);
        assert!(a >= 1 << 63 && b >= 1 << 63, "{a:#x} {b:#x}");
        assert_ne!(a, b);
    }

    #[test]
    fn a_pool_keeps_its_identity_through_every_change() {
        let mut pool = Pool::new();
        let first = pool.insert(1);
        let second = pool.insert(2);
        assert_eq!(pool.remove(first), Some(1));
        let third = pool.insert(3);
        assert_eq!((first.pool, first.pool), (second.pool, third.pool));
        assert_eq!((pool.get(second), pool.get(third)), (Some(&2), Some(&3)));
    }
}
