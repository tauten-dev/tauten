import V2Proofs.Pool

/-!
# A handle is accepted only by the pool that issued it (`#339`)

Proved over the Charon/Aeneas extraction of `handle_verify` in
`crates/tauten-pool-kernel`, through which every method of `tauten::pool::Pool` that takes
a handle goes:
* `handle_verify_iff`: `true` iff the pools are equal and the slot is occupied at the
  generation of the handle.
* `handle_other_pool_refused`: another pool's handle is refused, whatever the slots are.
* `handle_only_issuer`: a handle is accepted exactly by the pool that issued it, while the
  slot is occupied at its generation, if no two pools share an identity other than 0 and
  the issuer's is not 0. Every pool has 0 before its first insert.

In the last one, identities are an input and both conditions are hypotheses. What `Pool` does
to meet them is not extracted (`proofs/TRUST.md`).
-/

open Aeneas Aeneas.Std Result
open tauten_pool_kernel

namespace V2Proofs.Handle

theorem handle_verify_iff (slots : Slice SlotMeta) (pool handle_pool : Std.U64)
    (handle : RawHandle) :
    handle_verify slots pool handle_pool handle ⦃ r =>
      r = true ↔ pool = handle_pool ∧
        ∃ m, slots.val[handle.index.val]? = some m ∧
          m.state = SlotState.Occupied ∧ m.generation = handle.generation ⦄ := by
  unfold handle_verify
  by_cases h : pool = handle_pool
  · simpa [h] using V2Proofs.Pool.is_live_iff slots handle
  · simp [h, WP.spec_ok]

theorem handle_other_pool_refused (slots : Slice SlotMeta) (pool handle_pool : Std.U64)
    (handle : RawHandle) (h : pool ≠ handle_pool) :
    handle_verify slots pool handle_pool handle = ok false := by
  simp [handle_verify, h]

theorem handle_only_issuer {Pool : Type} (identity : Pool → Std.U64)
    (distinct : ∀ a b, identity a = identity b → identity a ≠ 0#u64 → a = b)
    (issuer target : Pool) (issued : identity issuer ≠ 0#u64) (slots : Slice SlotMeta) (handle : RawHandle) :
    handle_verify slots (identity target) (identity issuer) handle ⦃ r =>
      r = true ↔ target = issuer ∧
        ∃ m, slots.val[handle.index.val]? = some m ∧
          m.state = SlotState.Occupied ∧ m.generation = handle.generation ⦄ := by
  apply WP.spec_mono (handle_verify_iff slots (identity target) (identity issuer) handle)
  intro r hr
  rw [hr]
  constructor
  · rintro ⟨h, live⟩
    exact ⟨distinct _ _ h (h ▸ issued), live⟩
  · rintro ⟨rfl, live⟩
    exact ⟨rfl, live⟩

end V2Proofs.Handle
