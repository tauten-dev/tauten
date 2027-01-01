//! Pure `no_std` + `alloc` generational slot-table kernel for
//! `tauten::pool::Pool<T>` (`#216`, Sovel `A05`/`A06`/`A07`), and the decisions
//! whether a pool accepts a handle (`#339`) and whether
//! `tauten::stamped::StateCell` accepts a stamp (`#273`).
//!
//! Extracted with Charon + Aeneas and proved in `proofs/V2Proofs/Pool.lean`:
//! - Non-wrapping `u64` generation counters: once a slot reaches `u64::MAX`,
//!   removing it permanently retires the slot instead of wrapping to `0` (`A06`).
//! - Stale handle rejection: removing a live slot immediately invalidates its
//!   handle (`is_live` becomes `false`).
//! - Disjoint pair check (`valid_pair`): returns `true` iff both handles are
//!   currently live AND refer to distinct slot indices (`A05` for `edit_pair`).
//!
//! in `proofs/V2Proofs/Handle.lean`:
//! - `handle_verify` accepts a handle iff its pool matches and it is live.
//!
//! and in `proofs/V2Proofs/Stamp.lean`:
//! - `stamp_verify` accepts a stamp iff both its cell and its revision match.

#![no_std]

extern crate alloc;

use alloc::vec::Vec;

/// Opaque generational handle (slot index + generation stamp).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RawHandle {
    pub index: usize,
    pub generation: u64,
}

/// Lifecycle state of one slot in the pool metadata table.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotState {
    Free,
    Occupied,
    Retired,
}

/// Metadata for a single generational slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlotMeta {
    pub state: SlotState,
    pub generation: u64,
}

/// Action returned by `alloc_slot` telling the generic `Pool<T>` wrapper
/// whether to overwrite an existing recycled slot or push a new element.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocAction {
    Reuse(RawHandle),
    Push(RawHandle),
}

/// Find the first `Free` slot index, or `slots.len()` if none is free.
#[must_use]
pub fn find_free(slots: &[SlotMeta]) -> usize {
    let mut i: usize = 0;
    while i < slots.len() {
        if let Some(meta) = slots.get(i)
            && matches!(meta.state, SlotState::Free)
        {
            return i;
        }
        i = i.saturating_add(1);
    }
    slots.len()
}

/// Check whether `handle` refers to a currently `Occupied` slot with matching
/// generation. Returns `false` for out-of-bounds, `Free`, `Retired`, or
/// mismatched generation handles.
#[must_use]
pub fn is_live(slots: &[SlotMeta], handle: RawHandle) -> bool {
    match slots.get(handle.index) {
        Some(meta) => {
            matches!(meta.state, SlotState::Occupied) && meta.generation == handle.generation
        }
        None => false,
    }
}

/// Allocate a slot in `slots`: reuses the first `Free` slot (keeping its
/// current non-wrapping generation) or pushes a new `Occupied` slot at
/// generation `0`. Never reuses a `Retired` slot (`A06`).
pub fn alloc_slot(slots: &mut Vec<SlotMeta>) -> AllocAction {
    let free_idx = find_free(slots);
    match slots.get_mut(free_idx) {
        Some(slot) => {
            slot.state = SlotState::Occupied;
            AllocAction::Reuse(RawHandle {
                index: free_idx,
                generation: slot.generation,
            })
        }
        None => {
            let idx = slots.len();
            slots.push(SlotMeta {
                state: SlotState::Occupied,
                generation: 0,
            });
            AllocAction::Push(RawHandle {
                index: idx,
                generation: 0,
            })
        }
    }
}

/// Free a live handle. Returns `true` iff `handle` was live and freed.
///
/// Generation advances strictly by `+1` without wrapping: if `generation == u64::MAX`,
/// the slot transitions permanently to `SlotState::Retired` (`A06`).
pub fn free_slot(slots: &mut [SlotMeta], handle: RawHandle) -> bool {
    match slots.get_mut(handle.index) {
        Some(slot) => {
            if matches!(slot.state, SlotState::Occupied) && slot.generation == handle.generation {
                if slot.generation == u64::MAX {
                    slot.state = SlotState::Retired;
                } else {
                    slot.generation = slot.generation.saturating_add(1);
                    slot.state = SlotState::Free;
                }
                true
            } else {
                false
            }
        }
        None => false,
    }
}

/// Whether `a` and `b` are both currently live AND refer to distinct slot
/// indices — the exact safety precondition for `Pool::edit_pair(a, b)` (`A05`).
#[must_use]
pub fn valid_pair(slots: &[SlotMeta], a: RawHandle, b: RawHandle) -> bool {
    if a.index == b.index {
        return false;
    }
    is_live(slots, a) && is_live(slots, b)
}

/// Whether a pool with identity `pool` and slots `slots` accepts `handle`, which the
/// pool `handle_pool` issued.
#[must_use]
pub fn handle_verify(slots: &[SlotMeta], pool: u64, handle_pool: u64, handle: RawHandle) -> bool {
    pool == handle_pool && is_live(slots, handle)
}

/// Whether a cell with identity `expected_cell`, now at `expected_rev`, accepts
/// a stamp that the cell `stamp_cell` issued at `stamp_rev`.
#[must_use]
pub const fn stamp_verify(
    expected_cell: u64,
    expected_rev: u64,
    stamp_cell: u64,
    stamp_rev: u64,
) -> bool {
    expected_cell == stamp_cell && expected_rev == stamp_rev
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alloc_free_stale_and_retire_at_u64_max() {
        let mut slots = Vec::new();
        let AllocAction::Push(h0) = alloc_slot(&mut slots) else {
            panic!("expected Push");
        };
        assert!(is_live(&slots, h0));
        assert!(free_slot(&mut slots, h0));
        assert!(!is_live(&slots, h0));
        assert!(!free_slot(&mut slots, h0));

        // Reuse increments generation so old handle remains invalid.
        let AllocAction::Reuse(h1) = alloc_slot(&mut slots) else {
            panic!("expected Reuse");
        };
        assert_eq!(h1.index, h0.index);
        assert_eq!(h1.generation, 1);
        assert!(!is_live(&slots, h0));
        assert!(is_live(&slots, h1));

        // Exhausted generation retires slot permanently (A06).
        slots[0].generation = u64::MAX;
        let h_max = RawHandle {
            index: 0,
            generation: u64::MAX,
        };
        assert!(free_slot(&mut slots, h_max));
        assert_eq!(slots[0].state, SlotState::Retired);
        let AllocAction::Push(h_new) = alloc_slot(&mut slots) else {
            panic!("retired slot must never be reused");
        };
        assert_eq!(h_new.index, 1);
    }

    #[test]
    fn valid_pair_rejects_same_index_and_stale() {
        let mut slots = Vec::new();
        let AllocAction::Push(a) = alloc_slot(&mut slots) else {
            panic!();
        };
        let AllocAction::Push(b) = alloc_slot(&mut slots) else {
            panic!();
        };
        assert!(valid_pair(&slots, a, b));
        assert!(!valid_pair(&slots, a, a));
        assert!(free_slot(&mut slots, b));
        assert!(!valid_pair(&slots, a, b));
    }

    #[test]
    fn handle_needs_the_same_pool_and_a_live_slot() {
        let mut slots = Vec::new();
        let AllocAction::Push(h) = alloc_slot(&mut slots) else {
            panic!();
        };
        assert!(handle_verify(&slots, 3, 3, h));
        assert!(!handle_verify(&slots, 3, 4, h));
        assert!(!handle_verify(&slots, 4, 3, h));
        assert!(!handle_verify(&slots, 3, 3 + (1 << 32), h));
        assert!(free_slot(&mut slots, h));
        assert!(!handle_verify(&slots, 3, 3, h));
    }

    #[test]
    fn stamp_needs_the_same_cell_and_revision() {
        assert!(stamp_verify(1, 7, 1, 7));
        assert!(!stamp_verify(1, 7, 2, 7));
        assert!(!stamp_verify(1, 7, 1, 6));
        assert!(!stamp_verify(1, 7, 1, 8));
        assert!(!stamp_verify(1, 7, 7, 1));
    }
}
