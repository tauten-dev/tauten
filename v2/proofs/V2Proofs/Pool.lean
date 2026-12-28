import Extracted.TautenPoolKernel

/-!
# Soundness and Non-Wrapping Safety of `tauten-pool-kernel` (`#216`, Sovel `A05`/`A06`/`A07`)

Proved over the Charon/Aeneas extraction of `v2/crates/tauten-pool-kernel`,
using only Lean's standard three axioms (`propext`, `Classical.choice`,
`Quot.sound`; no `sorry`, no `bv_decide`, no `native_decide`):
* `find_free_spec`: returns either an in-bounds `SlotState.Free` index (never
  `Occupied` or `Retired`) or `slots.length` when no slot is free.
* `is_live_iff`: returns `true` iff `handle.index < slots.length`, the slot is
  `Occupied`, and its generation equals `handle.generation`.
* `alloc_slot_spec`: when `slots.length < Usize.max`, succeeds, never reuses a
  `Retired` or `Occupied` slot, leaves all other slots untouched, and makes the
  returned handle immediately live.
* `free_slot_spec`: preserves length, returns `true` iff the handle was live,
  invalidates the handle (`is_live` becomes `false`), strictly advances
  generation by `+1` without wrapping below `U64.max`, and transitions to
  `SlotState.Retired` at `U64.max` (`Sovel A06`).
* `valid_pair_iff`: returns `true` iff `a.index ≠ b.index` and both handles are
  currently live (`Sovel A05` disjoint mutable borrow precondition for `edit_pair`).
-/

open Aeneas Aeneas.Std Result
open tauten_pool_kernel

namespace V2Proofs.Pool

private theorem usize_sat_add_one (i : Std.Usize) (h : i.val < Usize.max) :
    (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
  have hlt : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalar.max_def]
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    omega
  show (BitVec.ofNat _ (min (UScalar.max .Usize) (i.val + 1))).toNat = i.val + 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · simp only [UScalar.max_USize_eq]; omega
  · simp only [UScalar.max_USize_eq] at hlt ⊢; omega

private theorem u64_sat_add_one (g : Std.U64) (h : g.val < U64.max) :
    (core.num.U64.saturating_add g 1#u64).val = g.val + 1 := by
  have hlt : UScalar.max .U64 < 2 ^ UScalarTy.U64.numBits := by
    rw [UScalar.max_def]
    have := Nat.two_pow_pos UScalarTy.U64.numBits
    omega
  have hmax : UScalar.max .U64 = U64.max := by
    simp [U64.max, UScalar.max_def, UScalarTy.numBits, U64.numBits]
  show (BitVec.ofNat _ (min (UScalar.max .U64) (g.val + 1))).toNat = g.val + 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · rw [hmax]; omega
  · rw [hmax] at hlt; omega

private theorem list_set_opt_same {α : Type} (l : List α) (n : Nat) (x : α) (h : l[n]? = some x) :
    l.set_opt n (some x) = l := by
  induction l generalizing n with
  | nil => simp at h
  | cons hd tl ih =>
    cases n with
    | zero => simp at h; simp [h]
    | succ n => simp at h; simp [ih n h]

private theorem get_ok {α : Type} (xs : Slice α) (i : Std.Usize) (h : i.val < xs.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) xs i = ok (some xs.val[i.val]) := by
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem h]

private theorem list_set_opt_none {α : Type} (l : List α) (n : Nat) : l.set_opt n none = l := by
  induction l generalizing n with
  | nil => simp
  | cons hd tl ih => cases n <;> simp [ih]

private theorem list_set_opt_some_eq_set {α : Type} (l : List α) (n : Nat) (x : α) :
    l.set_opt n (some x) = l.set n x := by
  induction l generalizing n with
  | nil => simp
  | cons hd tl ih => cases n <;> simp [ih]

/-! ## `find_free` -/

theorem find_free_loop_spec (slots : Slice SlotMeta) (i : Std.Usize) (hi : i.val ≤ slots.val.length) :
    find_free_loop slots i ⦃ r =>
      r.val ≤ slots.val.length ∧
      (∀ (hlt : r.val < slots.val.length), slots.val[r.val].state = SlotState.Free) ∧
      (r.val = slots.val.length → ∀ j (hj : j < slots.val.length), i.val ≤ j →
        slots.val[j].state ≠ SlotState.Free) ⦄ := by
  unfold find_free_loop
  apply loop.spec_decr_nat
    (fun k : Std.Usize => slots.val.length - k.val)
    (fun k : Std.Usize =>
      k.val ≤ slots.val.length ∧
      ∀ j (hj : j < slots.val.length), i.val ≤ j → j < k.val →
        slots.val[j].state ≠ SlotState.Free)
  · rintro k ⟨hk, hprev⟩
    unfold find_free_loop.body
    dsimp only at hk hprev ⊢
    split
    · rename_i hlt
      have hlt' : k.val < slots.val.length := by scalar_tac
      have hk2 := usize_sat_add_one k (by scalar_tac)
      simp only [get_ok slots k hlt', bind_ok]
      cases hst : slots.val[k.val].state
      · -- Free: done k
        simp only [bind_ok, ite_true, WP.spec_ok]
        exact ⟨by omega, fun _ => hst, fun heq => by omega⟩
      · -- Occupied: continue
        simp only [bind_ok, Bool.false_eq_true, ite_false, lift, WP.spec_ok]
        refine ⟨⟨by omega, fun j hj hlo hhi => ?_⟩, by omega⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [hst]; intro h; cases h
        · exact hprev j hj hlo (by omega)
      · -- Retired: continue
        simp only [bind_ok, Bool.false_eq_true, ite_false, lift, WP.spec_ok]
        refine ⟨⟨by omega, fun j hj hlo hhi => ?_⟩, by omega⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [hst]; intro h; cases h
        · exact hprev j hj hlo (by omega)
    · rename_i hge
      simp only [WP.spec_ok]
      have heq : k.val = slots.val.length := by scalar_tac
      refine ⟨by scalar_tac, fun hlt => by scalar_tac, fun _ j hj hlo => hprev j hj hlo (by omega)⟩
  · exact ⟨hi, fun j _ hlo hhi => by omega⟩

theorem find_free_spec (slots : Slice SlotMeta) :
    find_free slots ⦃ r =>
      r.val ≤ slots.val.length ∧
      (∀ (hlt : r.val < slots.val.length), slots.val[r.val].state = SlotState.Free) ∧
      (r.val = slots.val.length → ∀ s ∈ slots.val, s.state ≠ SlotState.Free) ⦄ := by
  unfold find_free
  apply WP.spec_mono (find_free_loop_spec slots 0#usize (by simp))
  rintro r ⟨hle, hfree, hnone⟩
  refine ⟨hle, hfree, fun heq s hs => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  exact hnone heq j hj (Nat.zero_le j)

/-! ## `is_live` -/

theorem is_live_iff (slots : Slice SlotMeta) (handle : RawHandle) :
    is_live slots handle ⦃ r =>
      r = true ↔
        ∃ m, slots.val[handle.index.val]? = some m ∧
          m.state = SlotState.Occupied ∧ m.generation = handle.generation ⦄ := by
  unfold is_live
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
  cases hget : slots.val[handle.index.val]? with
  | none =>
    simp [WP.spec_ok]
  | some m =>
    cases hst : m.state
    · simp [hst, bind_ok, WP.spec_ok]
    · simp only [hst, bind_ok, ite_true, WP.spec_ok, decide_eq_true_eq]
      constructor
      · intro hgen; exact ⟨m, rfl, hst, hgen⟩
      · rintro ⟨m', hm', _, hgen⟩; cases hm'; exact hgen
    · simp [hst, bind_ok, WP.spec_ok]

/-! ## `alloc_slot` -/

theorem alloc_slot_spec (slots : alloc.vec.Vec SlotMeta) (hcap : slots.val.length < Usize.max) :
    alloc_slot slots ⦃ r =>
      match r.1 with
      | AllocAction.Reuse h =>
        r.2.val.length = slots.val.length ∧
        h.index.val < slots.val.length ∧
        (∃ old, slots.val[h.index.val]? = some old ∧
          old.state = SlotState.Free ∧ h.generation = old.generation) ∧
        r.2.val[h.index.val]? = some { state := SlotState.Occupied, generation := h.generation } ∧
        ∀ k, k ≠ h.index.val → r.2.val[k]? = slots.val[k]?
      | AllocAction.Push h =>
        r.2.val.length = slots.val.length + 1 ∧
        h.index.val = slots.val.length ∧
        h.generation = 0#u64 ∧
        (∀ s ∈ slots.val, s.state ≠ SlotState.Free) ∧
        r.2.val[h.index.val]? = some { state := SlotState.Occupied, generation := 0#u64 } ∧
        ∀ k, k < slots.val.length → r.2.val[k]? = slots.val[k]? ⦄ := by
  unfold alloc_slot
  apply WP.spec_bind (find_free_spec (alloc.vec.Vec.deref slots))
  intro free_idx ⟨hle, hfree, hnone⟩
  have hderef : (alloc.vec.Vec.deref slots).val = slots.val := by
    simp [alloc.vec.Vec.deref]
  rw [hderef] at hle hfree hnone
  simp only [lift, alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, bind_ok]
  change (match slots.val[free_idx.val]? with
    | none => do
      let slots2 ← alloc.vec.Vec.push
        ({ slice := slots.slice.set_opt free_idx none } : alloc.vec.Vec SlotMeta)
        ({ state := SlotState.Occupied, generation := 0#u64 } : SlotMeta)
      ok (AllocAction.Push { index := alloc.vec.Vec.len ({ slice := slots.slice.set_opt free_idx none } : alloc.vec.Vec SlotMeta), generation := 0#u64 }, slots2)
    | some slot =>
      ok (AllocAction.Reuse { index := free_idx, generation := slot.generation },
        ({ slice := slots.slice.set_opt free_idx (some { slot with state := SlotState.Occupied }) } : alloc.vec.Vec SlotMeta))) ⦃ _ ⦄
  cases hget : slots.val[free_idx.val]? with
  | none =>
    have heq : free_idx.val = slots.val.length := by
      have hge : slots.val.length ≤ free_idx.val := by
        by_contra hlt
        rw [List.getElem?_eq_getElem (by omega)] at hget
        simp at hget
      omega
    have hnone' := hnone heq
    have hset : ({ slice := slots.slice.set_opt free_idx none } : alloc.vec.Vec SlotMeta).val = slots.val := by
      show (slots.slice.set_opt free_idx none).val = slots.val
      rw [Slice.set_opt_val_eq, list_set_opt_none]; rfl
    have hlen_lt : ({ slice := slots.slice.set_opt free_idx none } : alloc.vec.Vec SlotMeta).val.length < Usize.max := by
      rw [hset]; exact hcap
    apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ hlen_lt)
    intro slots2 hslots2
    rw [WP.spec_ok]
    rw [hset] at hslots2
    have hlen_val : (alloc.vec.Vec.len ({ slice := slots.slice.set_opt free_idx none } : alloc.vec.Vec SlotMeta)).val = slots.val.length := by
      simpa [alloc.vec.Vec.len] using congrArg List.length hset
    refine ⟨by simp [hslots2], hlen_val, rfl, hnone', ?_, ?_⟩
    · rw [hlen_val, hslots2, List.getElem?_append_right (by omega)]
      simp
    · intro k hk
      rw [hslots2, List.getElem?_append_left hk]
  | some slot =>
    have hlt : free_idx.val < slots.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget; simp at hget
    have hst_free : slot.state = SlotState.Free := by
      have h1 := hfree hlt
      rw [List.getElem?_eq_getElem hlt] at hget
      cases hget
      exact h1
    rw [WP.spec_ok]
    have hval : ({ slice := slots.slice.set_opt free_idx (some { slot with state := SlotState.Occupied }) } : alloc.vec.Vec SlotMeta).val =
        slots.val.set free_idx.val { state := SlotState.Occupied, generation := slot.generation } := by
      show (slots.slice.set_opt free_idx (some { slot with state := SlotState.Occupied })).val = _
      rw [Slice.set_opt_val_eq, list_set_opt_some_eq_set]
      rfl
    dsimp only
    rw [hval]
    refine ⟨by simp, hlt, ⟨slot, hget, hst_free, rfl⟩, ?_, ?_⟩
    · rw [List.getElem?_set_self hlt]
    · intro k hkne
      rw [List.getElem?_set_ne (Ne.symm hkne)]

/-! ## `free_slot` -/

theorem free_slot_spec (slots : Slice SlotMeta) (handle : RawHandle) :
    free_slot slots handle ⦃ r =>
      r.2.val.length = slots.val.length ∧
      (r.1 = true ↔
        ∃ m, slots.val[handle.index.val]? = some m ∧
          m.state = SlotState.Occupied ∧ m.generation = handle.generation) ∧
      (r.1 = true →
        (handle.generation = core.num.U64.MAX →
          r.2.val[handle.index.val]? = some { state := SlotState.Retired, generation := handle.generation }) ∧
        (handle.generation ≠ core.num.U64.MAX →
          ∃ g', r.2.val[handle.index.val]? = some { state := SlotState.Free, generation := g' } ∧
            g'.val = handle.generation.val + 1) ∧
        ∀ k, k ≠ handle.index.val → r.2.val[k]? = slots.val[k]?) ∧
      (r.1 = false → r.2.val = slots.val) ⦄ := by
  unfold free_slot
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
    Slice.getElem?_Usize_eq, bind_ok]
  cases hget : slots.val[handle.index.val]? with
  | none =>
    refine (WP.spec_ok _).mpr ?_
    simp only [Slice.set_opt_val_eq, list_set_opt_none]
    refine ⟨trivial, by simp, by simp, fun _ => trivial⟩
  | some slot =>
    have hlt : handle.index.val < slots.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget; simp at hget
    change (do
      let (ss, b) ←
        match slot.state with
        | SlotState.Free => ok (SlotState.Free, false)
        | SlotState.Occupied => ok (SlotState.Occupied, true)
        | SlotState.Retired => ok (SlotState.Retired, false)
      if b = true then
        if slot.generation = handle.generation then
          if slot.generation = core.num.U64.MAX then
            ok (true, slots.set_opt handle.index (some { slot with state := SlotState.Retired }))
          else do
            let i ← lift (core.num.U64.saturating_add slot.generation 1#u64)
            ok (true, slots.set_opt handle.index (some { state := SlotState.Free, generation := i }))
        else ok (false, slots.set_opt handle.index (some { slot with state := ss }))
      else ok (false, slots.set_opt handle.index (some { slot with state := ss }))) ⦃ _ ⦄
    cases hst : slot.state
    · -- Free
      simp only [bind_ok]
      refine (WP.spec_ok _).mpr ?_
      have hs : ({ slot with state := SlotState.Free } : SlotMeta) = slot := by
        cases slot; simp_all
      simp only [Slice.set_opt_val_eq, hs, list_set_opt_same _ _ _ hget]
      refine ⟨trivial, ?_, by simp, fun _ => trivial⟩
      simp [hst]
    · -- Occupied
      simp only [bind_ok]
      change (if slot.generation = handle.generation then
        if slot.generation = core.num.U64.MAX then
          ok (true, slots.set_opt handle.index (some { slot with state := SlotState.Retired }))
        else do
          let i ← lift (core.num.U64.saturating_add slot.generation 1#u64)
          ok (true, slots.set_opt handle.index (some { state := SlotState.Free, generation := i }))
      else ok (false, slots.set_opt handle.index (some { slot with state := SlotState.Occupied }))) ⦃ _ ⦄
      by_cases hgen : slot.generation = handle.generation
      · simp only [hgen, ite_true]
        by_cases hmax : handle.generation = core.num.U64.MAX
        · -- Retire permanently at u64::MAX (Sovel A06)!
          simp only [hmax, ite_true, WP.spec_ok]
          simp only [Slice.set_opt_val_eq, list_set_opt_some_eq_set]
          refine ⟨by simp, ?_, ?_, by simp⟩
          · simp [hst, hgen, hmax]
          · intro _
            refine ⟨fun _ => ?_, fun hne => absurd rfl hne, fun k hk => ?_⟩
            · rw [List.getElem?_set_self hlt]
            · rw [List.getElem?_set_ne (Ne.symm hk)]
        · -- Advance generation by +1 without wrapping and mark Free
          rw [ite_eq_right hmax]
          have hlt_max : handle.generation.val < U64.max := by
            have hle_max : handle.generation.val ≤ U64.max := by scalar_tac
            have hne_val : handle.generation.val ≠ U64.max := by
              intro heq
              apply hmax
              apply UScalar.eq_of_val_eq
              have hc : core.num.U64.MAX.val = U64.max := by
                simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
              omega
            omega
          have hg2 := u64_sat_add_one handle.generation hlt_max
          simp only [lift, bind_ok, WP.spec_ok]
          simp only [Slice.set_opt_val_eq, list_set_opt_some_eq_set]
          refine ⟨by simp, ?_, ?_, by simp⟩
          · simp [hst, hgen]
          · intro _
            refine ⟨fun hEqMax => absurd hEqMax hmax, fun _ => ?_, fun k hk => ?_⟩
            · exact ⟨core.num.U64.saturating_add handle.generation 1#u64,
                by rw [List.getElem?_set_self hlt], by rw [hg2]⟩
            · rw [List.getElem?_set_ne (Ne.symm hk)]
      · -- Generation mismatch -> no-op
        rw [ite_eq_right hgen, WP.spec_ok]
        have hs : ({ slot with state := SlotState.Occupied } : SlotMeta) = slot := by
          cases slot; simp_all
        simp only [Slice.set_opt_val_eq, hs, list_set_opt_same _ _ _ hget]
        refine ⟨trivial, ?_, by simp, fun _ => trivial⟩
        simp [hgen]
    · -- Retired -> permanently stays retired (Sovel A06)
      simp only [bind_ok]
      refine (WP.spec_ok _).mpr ?_
      have hs : ({ slot with state := SlotState.Retired } : SlotMeta) = slot := by
        cases slot; simp_all
      simp only [Slice.set_opt_val_eq, hs, list_set_opt_same _ _ _ hget]
      refine ⟨trivial, ?_, by simp, fun _ => trivial⟩
      simp [hst]

/-! ## `valid_pair` -/

theorem valid_pair_iff (slots : Slice SlotMeta) (a b : RawHandle) :
    valid_pair slots a b ⦃ r =>
      r = true ↔
        a.index ≠ b.index ∧
        (∃ ma, slots.val[a.index.val]? = some ma ∧
          ma.state = SlotState.Occupied ∧ ma.generation = a.generation) ∧
        (∃ mb, slots.val[b.index.val]? = some mb ∧
          mb.state = SlotState.Occupied ∧ mb.generation = b.generation) ⦄ := by
  unfold valid_pair
  by_cases hsame : a.index = b.index
  · simp [hsame, WP.spec_ok]
  · simp only [hsame, ite_false]
    apply WP.spec_bind (is_live_iff slots a)
    intro ba hba
    cases ba
    · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      constructor
      · intro h; cases h
      · rintro ⟨_, ha, _⟩; exact absurd (hba.mpr ha) (by decide)
    · simp only [ite_true]
      apply WP.spec_mono (is_live_iff slots b)
      intro bb hbb
      rw [hbb]
      exact ⟨fun hb => ⟨hsame, hba.mp rfl, hb⟩, fun ⟨_, _, hb⟩ => hb⟩

end V2Proofs.Pool
