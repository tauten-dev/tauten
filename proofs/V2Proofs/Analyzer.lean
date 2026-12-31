import Extracted.TautenAnalyzerKernel

/-!
# Soundness and Totality of `tauten-analyzer-kernel` (`#212`)

Proved over the Charon/Aeneas extraction of `v2/crates/tauten-analyzer-kernel`,
using only Lean's standard three axioms (`propext`, `Classical.choice`,
`Quot.sound`; no `sorry`, no `bv_decide`, no `native_decide`):
* `mask_at_spec`: safe OOB-defaulting mask lookup.
* `apply_edge_spec`: preserves length, is bitwise-monotone, merges `edge.to`
  into `edge.from`, and returns `false` only when `edge` is already closed.
* `propagate_pass_spec`: preserves length, is bitwise-monotone on every node,
  and when it returns `false` every in-bounds edge `(from, to)` is closed
  (`subMask (at0 effects e.to) (at0 effects e.from)`).
* `copy_masks_spec`: exact copy of `direct`.
* `propagate_spec`, `propagate_total`: totality, length preservation, and
  preservation of all direct effects.
* `forbidden_bits_spec`, `forbidden_bits_zero_iff`: `forbidden_bits p b = 0`
  iff every effect bit in `p` is permitted by `b` (`subMask p b`).
* `violations_spec`: per-node forbidden bitmask computation.
* `budget_clean_iff`: `true` iff every node has zero forbidden effect bits.
* `dep_allowed_iff`: `true` iff intra-component or explicitly allowed.

Trusted, not proved: `tauten-driver`'s MIR/`TyCtxt` fact-graph extraction.
-/

open Aeneas Aeneas.Std Result
open tauten_analyzer_kernel

namespace V2Proofs.Analyzer

/-- Safe mask lookup defaulting to `0#u32` outside the list. -/
def at0 (l : List Std.U32) (k : Nat) : Std.U32 := l[k]?.getD 0#u32

/-- Bitwise subset on 32-bit effect masks: every bit set in `a` is set in `b`. -/
def subMask (a b : Std.U32) : Prop := (a &&& b) = a

private theorem u32_and_bv (a b : Std.U32) : U32.bv (a &&& b) = a.bv &&& b.bv := rfl
private theorem u32_or_bv (a b : Std.U32) : U32.bv (a ||| b) = a.bv ||| b.bv := rfl
private theorem u32_not_bv (a : Std.U32) : U32.bv (~~~a) = ~~~a.bv := rfl
private theorem u32_zero_bv : U32.bv 0#u32 = 0#32 := rfl

private theorem u32_eq_of_bv_eq {a b : Std.U32} (h : U32.bv a = U32.bv b) : a = b := by
  cases a; cases b; cases h; rfl

theorem subMask_refl (a : Std.U32) : subMask a a := by
  unfold subMask
  apply u32_eq_of_bv_eq
  rw [u32_and_bv]
  exact BitVec.and_self

theorem subMask_trans {a b c : Std.U32} (h1 : subMask a b) (h2 : subMask b c) : subMask a c := by
  unfold subMask at *
  apply u32_eq_of_bv_eq
  have hb1 : a.bv &&& b.bv = a.bv := by rw [← u32_and_bv, h1]
  have hb2 : b.bv &&& c.bv = b.bv := by rw [← u32_and_bv, h2]
  rw [u32_and_bv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1i := congrArg (fun v : BitVec 32 => v[i]) hb1
  have h2i := congrArg (fun v : BitVec 32 => v[i]) hb2
  simp only [BitVec.getElem_and] at h1i h2i ⊢
  cases ha : a.bv[i] <;> cases hb : b.bv[i] <;> cases hc : c.bv[i] <;> simp_all

theorem subMask_or_left (a b : Std.U32) : subMask a (a ||| b) := by
  unfold subMask
  apply u32_eq_of_bv_eq
  rw [u32_and_bv, u32_or_bv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a.bv[i] <;> cases b.bv[i] <;> rfl

theorem subMask_or_right (a b : Std.U32) : subMask b (a ||| b) := by
  unfold subMask
  apply u32_eq_of_bv_eq
  rw [u32_and_bv, u32_or_bv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a.bv[i] <;> cases b.bv[i] <;> rfl

theorem or_eq_self_iff_subMask (a b : Std.U32) : (a ||| b) = a ↔ subMask b a := by
  unfold subMask
  constructor
  · intro h
    apply u32_eq_of_bv_eq
    have hb : a.bv ||| b.bv = a.bv := by rw [← u32_or_bv, h]
    rw [u32_and_bv]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hi' := congrArg (fun v : BitVec 32 => v[i]) hb
    simp only [BitVec.getElem_or] at hi'
    simp only [BitVec.getElem_and]
    cases ha : a.bv[i] <;> cases hb' : b.bv[i] <;> simp_all
  · intro h
    apply u32_eq_of_bv_eq
    have hb : b.bv &&& a.bv = b.bv := by rw [← u32_and_bv, h]
    rw [u32_or_bv]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hi' := congrArg (fun v : BitVec 32 => v[i]) hb
    simp only [BitVec.getElem_and] at hi'
    simp only [BitVec.getElem_or]
    cases ha : a.bv[i] <;> cases hb' : b.bv[i] <;> simp_all

theorem forbidden_zero_iff_subMask (p b : Std.U32) :
    (p &&& ~~~b) = 0#u32 ↔ subMask p b := by
  unfold subMask
  constructor
  · intro h
    apply u32_eq_of_bv_eq
    have hb : p.bv &&& ~~~b.bv = 0#32 := by rw [← u32_not_bv, ← u32_and_bv, h, u32_zero_bv]
    rw [u32_and_bv]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hi' := congrArg (fun v : BitVec 32 => v[i]) hb
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hi'
    simp only [BitVec.getElem_and]
    cases hp : p.bv[i] <;> cases hb' : b.bv[i] <;> simp_all
  · intro h
    apply u32_eq_of_bv_eq
    have hb : p.bv &&& b.bv = p.bv := by rw [← u32_and_bv, h]
    change (p.bv &&& ~~~b.bv) = (0#32)
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hi' := congrArg (fun v : BitVec 32 => v[i]) hb
    simp only [BitVec.getElem_and] at hi'
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases hp : p.bv[i] <;> cases hb' : b.bv[i] <;> simp_all

theorem usize_sat_add_one (i : Std.Usize) (h : i.val < Usize.max) :
    (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
  have hlt : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalar.max_def]
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    omega
  show (BitVec.ofNat _ (min (UScalar.max .Usize) (i.val + 1))).toNat = i.val + 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · simp only [UScalar.max_USize_eq]; omega
  · simp only [UScalar.max_USize_eq] at hlt ⊢; omega

theorem get_ok {α : Type} (xs : Slice α) (i : Std.Usize) (h : i.val < xs.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) xs i = ok (some xs.val[i.val]) := by
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem h]

theorem list_set_opt_none {α : Type} (l : List α) (n : Nat) : l.set_opt n none = l := by
  induction l generalizing n with
  | nil => simp
  | cons hd tl ih => cases n <;> simp [ih]

theorem list_set_opt_same {α : Type} (l : List α) (n : Nat) (x : α) (h : l[n]? = some x) :
    l.set_opt n (some x) = l := by
  induction l generalizing n with
  | nil => simp at h
  | cons hd tl ih =>
    cases n with
    | zero => simp at h; simp [h]
    | succ n => simp at h; simp [ih n h]

theorem list_set_opt_some_eq_set {α : Type} (l : List α) (n : Nat) (x : α) :
    l.set_opt n (some x) = l.set n x := by
  induction l generalizing n with
  | nil => simp
  | cons hd tl ih => cases n <;> simp [ih]

theorem at0_set (l : List Std.U32) (n : Nat) (x : Std.U32) (hn : n < l.length) (k : Nat) :
    at0 (l.set n x) k = if k = n then x else at0 l k := by
  unfold at0
  by_cases hkn : k = n
  · subst hkn
    rw [List.getElem?_set_self hn]
    simp
  · rw [List.getElem?_set_ne (Ne.symm hkn)]
    simp [hkn]

/-! ## `mask_at` -/

theorem mask_at_spec (masks : Slice Std.U32) (idx : Std.Usize) :
    mask_at masks idx = ok (at0 masks.val idx.val) := by
  unfold mask_at at0
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
  cases h : masks.val[idx.val]? <;> simp

/-! ## `apply_edge` -/

theorem apply_edge_spec (effects : Slice Std.U32) (edge : Edge) :
    apply_edge effects edge ⦃ r =>
      r.2.val.length = effects.val.length ∧
      (∀ k, subMask (at0 effects.val k) (at0 r.2.val k)) ∧
      (edge.from.val < effects.val.length →
        subMask (at0 effects.val edge.to.val) (at0 r.2.val edge.from.val)) ∧
      (r.1 = false → r.2.val = effects.val ∧
        (edge.from.val < effects.val.length →
          subMask (at0 effects.val edge.to.val) (at0 effects.val edge.from.val))) ⦄ := by
  unfold apply_edge
  simp only [mask_at_spec, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, bind_ok]
  set to_mask := at0 effects.val edge.to.val
  cases hfrom : effects.val[edge.from.val]? with
  | none =>
    refine (WP.spec_ok _).mpr ?_
    simp only [Slice.set_opt_val_eq, list_set_opt_none]
    have hge : ¬ edge.from.val < effects.val.length := by
      intro hlt; rw [List.getElem?_eq_getElem hlt] at hfrom; simp at hfrom
    refine ⟨trivial, fun k => subMask_refl _, fun hf => absurd hf hge, fun _ => ⟨trivial, fun hf => absurd hf hge⟩⟩
  | some slot =>
    have hlt : edge.from.val < effects.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hfrom; simp at hfrom
    have hslot : at0 effects.val edge.from.val = slot := by
      simp [at0, hfrom]
    change (do let merged ← lift (slot ||| to_mask)
               if (merged != slot) = true
               then ok (true, effects.set_opt edge.from (some merged))
               else ok (false, effects.set_opt edge.from (some slot))) ⦃ _ ⦄
    simp only [lift, bind_ok]
    by_cases hne : ((slot ||| to_mask) != slot) = true
    · simp only [hne, ite_true, WP.spec_ok]
      simp only [Slice.set_opt_val_eq, list_set_opt_some_eq_set]
      refine ⟨by simp, fun k => ?_, fun _ => ?_, by simp⟩
      · rw [at0_set _ _ _ hlt k]
        split
        · rename_i heq; subst heq; rw [hslot]; exact subMask_or_left slot to_mask
        · exact subMask_refl _
      · rw [at0_set _ _ _ hlt edge.from.val]
        simp [subMask_or_right]
    · rw [ite_eq_right hne, WP.spec_ok]
      simp only [Slice.set_opt_val_eq, list_set_opt_same _ _ _ hfrom]
      have heq : (slot ||| to_mask) = slot := by
        cases hcmp : ((slot ||| to_mask) == slot)
        · simp [bne, hcmp] at hne
        · exact eq_of_beq hcmp
      have hsub : subMask to_mask slot := (or_eq_self_iff_subMask slot to_mask).mp heq
      refine ⟨trivial, fun k => subMask_refl _, fun _ => ?_, fun _ => ⟨trivial, fun _ => ?_⟩⟩
      · rw [hslot]; exact hsub
      · rw [hslot]; exact hsub

/-! ## `propagate_pass` -/

theorem propagate_pass_loop_spec (effects : Slice Std.U32) (edges : Slice Edge)
    (changed : Bool) (i : Std.Usize) (hi : i.val ≤ edges.val.length) :
    propagate_pass_loop effects edges changed i ⦃ r =>
      r.2.val.length = effects.val.length ∧
      (∀ k, subMask (at0 effects.val k) (at0 r.2.val k)) ∧
      (r.1 = false → changed = false ∧ r.2.val = effects.val ∧
        ∀ j (hj : j < edges.val.length), i.val ≤ j →
          edges.val[j].from.val < effects.val.length →
          subMask (at0 effects.val edges.val[j].to.val) (at0 effects.val edges.val[j].from.val)) ⦄ := by
  unfold propagate_pass_loop
  apply loop.spec_decr_nat
    (fun p : Slice Std.U32 × Bool × Std.Usize => edges.val.length - p.2.2.val)
    (fun p : Slice Std.U32 × Bool × Std.Usize =>
      p.2.2.val ≤ edges.val.length ∧
      p.1.val.length = effects.val.length ∧
      (∀ k, subMask (at0 effects.val k) (at0 p.1.val k)) ∧
      (p.2.1 = false → changed = false ∧ p.1.val = effects.val ∧
        ∀ j (hj : j < edges.val.length), i.val ≤ j → j < p.2.2.val →
          edges.val[j].from.val < effects.val.length →
          subMask (at0 effects.val edges.val[j].to.val) (at0 effects.val edges.val[j].from.val)))
  · rintro ⟨cur, ch, k⟩ ⟨hk, hlen, hmono, hfp⟩
    unfold propagate_pass_loop.body
    dsimp only at hk hlen hmono hfp ⊢
    split
    · rename_i hlt
      have hlt' : k.val < edges.val.length := by scalar_tac
      have hk2 := usize_sat_add_one k (by scalar_tac)
      simp only [get_ok edges k hlt', bind_ok]
      have hstep :
          (do let (b, effects2) ← apply_edge cur edges.val[k.val]
              let b1 ← if b = true then ok true else ok ch
              ok (effects2, b1)) ⦃ p =>
            p.1.val.length = effects.val.length ∧
            (∀ m, subMask (at0 effects.val m) (at0 p.1.val m)) ∧
            (p.2 = false → changed = false ∧ p.1.val = effects.val ∧
              ∀ j (hj : j < edges.val.length), i.val ≤ j → j < k.val + 1 →
                edges.val[j].from.val < effects.val.length →
                subMask (at0 effects.val edges.val[j].to.val) (at0 effects.val edges.val[j].from.val)) ⦄ := by
        apply WP.spec_bind (apply_edge_spec cur edges.val[k.val])
        rintro ⟨b, cur1⟩ ⟨hlen1, hmono1, _, hfp1⟩
        dsimp only at hlen1 hmono1 hfp1
        cases b
        · change (do let b1 ← if false = true then ok true else ok ch
                     ok (cur1, b1)) ⦃ _ ⦄
          simp only [Bool.false_eq_true, ite_false, bind_ok, WP.spec_ok]
          refine ⟨by omega, fun m => subMask_trans (hmono m) (hmono1 m), fun hch => ?_⟩
          obtain ⟨hch0, hcur, hprev⟩ := hfp hch
          obtain ⟨hcur1, hedge⟩ := hfp1 rfl
          refine ⟨hch0, by rw [hcur1, hcur], fun j hj hlo hhi hf => ?_⟩
          by_cases hjk : j = k.val
          · subst hjk
            have := hedge (by rw [hcur]; exact hf)
            simpa [hcur] using this
          · exact hprev j hj hlo (by omega) hf
        · change (do let b1 ← if true = true then ok true else ok ch
                     ok (cur1, b1)) ⦃ _ ⦄
          simp only [ite_true, bind_ok, WP.spec_ok]
          exact ⟨by omega, fun m => subMask_trans (hmono m) (hmono1 m), by simp⟩
      apply WP.spec_bind hstep
      rintro ⟨eff1, ch1⟩ ⟨hlen1, hmono1, hfp1⟩
      change (do let i2 ← lift (core.num.Usize.saturating_add k 1#usize)
                 ok (ControlFlow.cont (eff1, ch1, i2))) ⦃ _ ⦄
      simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, hlen1, hmono1, fun hch => ?_⟩, by omega⟩
      obtain ⟨hch0, heff1, hall1⟩ := hfp1 hch
      exact ⟨hch0, heff1, fun j hj hlo hhi hf => hall1 j hj hlo (by omega) hf⟩
    · rename_i hge
      simp only [WP.spec_ok]
      have heq : k.val = edges.val.length := by scalar_tac
      refine ⟨hlen, hmono, fun hch => ?_⟩
      obtain ⟨hch0, hcur, hprev⟩ := hfp hch
      exact ⟨hch0, hcur, fun j hj hlo hf => hprev j hj hlo (by omega) hf⟩
  · dsimp only
    refine ⟨hi, rfl, fun k => subMask_refl _, fun hch => ⟨hch, rfl, fun j _ hlo hhi => by omega⟩⟩

/-- Every pass preserves length and is bitwise monotone; when a pass reports
`false` (fixed point reached), every in-bounds edge `(from, to)` is closed. -/
theorem propagate_pass_spec (effects : Slice Std.U32) (edges : Slice Edge) :
    propagate_pass effects edges ⦃ r =>
      r.2.val.length = effects.val.length ∧
      (∀ k, subMask (at0 effects.val k) (at0 r.2.val k)) ∧
      (r.1 = false → r.2.val = effects.val ∧
        ∀ e ∈ edges.val, e.from.val < effects.val.length →
          subMask (at0 effects.val e.to.val) (at0 effects.val e.from.val)) ⦄ := by
  unfold propagate_pass
  apply WP.spec_mono (propagate_pass_loop_spec effects edges false 0#usize (by simp))
  rintro ⟨b, eff⟩ ⟨hlen, hmono, hfp⟩
  refine ⟨hlen, hmono, fun hb => ?_⟩
  obtain ⟨_, heq, hall⟩ := hfp hb
  refine ⟨heq, fun e he hf => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  exact hall j hj (Nat.zero_le j) hf

/-! ## `copy_masks` and `propagate` -/

theorem copy_masks_spec (direct : Slice Std.U32) :
    copy_masks direct ⦃ r => r.val = direct.val ⦄ := by
  unfold copy_masks copy_masks_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec Std.U32 × Std.Usize => direct.val.length - p.2.val)
    (fun p : alloc.vec.Vec Std.U32 × Std.Usize =>
      p.2.val ≤ direct.val.length ∧ p.1.val = direct.val.take p.2.val)
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    unfold copy_masks_loop.body
    dsimp only at hi hout ⊢
    split
    · rename_i hlt
      have hlt' : i.val < direct.val.length := by scalar_tac
      simp only [get_ok direct i hlt', bind_ok]
      have hlen : out.val.length < Usize.max := by rw [hout]; simp; scalar_tac
      apply WP.spec_bind (alloc.vec.Vec.push_spec out direct.val[i.val] hlen)
      intro out1 hout1
      have hi2 := usize_sat_add_one i (by scalar_tac)
      simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hout1, hout, hi2, List.take_add_one, List.getElem?_eq_getElem hlt']
      simp
    · rename_i hge
      simp only [WP.spec_ok]
      have : i.val = direct.val.length := by scalar_tac
      rw [hout, this, List.take_length]
  · simp

/-- `propagate` never fails, preserves node count, and never drops any direct
effect bit of any node. -/
theorem propagate_spec (direct : Slice Std.U32) (edges : Slice Edge) :
    propagate direct edges ⦃ r =>
      r.val.length = direct.val.length ∧
      ∀ k, subMask (at0 direct.val k) (at0 r.val k) ⦄ := by
  unfold propagate
  apply WP.spec_bind (copy_masks_spec direct)
  intro eff0 heff0
  unfold propagate_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec Std.U32 × Std.Usize × Bool => direct.val.length - p.2.1.val)
    (fun p : alloc.vec.Vec Std.U32 × Std.Usize × Bool =>
      p.2.1.val ≤ direct.val.length ∧
      p.1.val.length = direct.val.length ∧
      ∀ k, subMask (at0 direct.val k) (at0 p.1.val k))
  · rintro ⟨eff, round, active⟩ ⟨hr, hlen, hmono⟩
    unfold propagate_loop.body
    dsimp only at hr hlen hmono ⊢
    split
    · rename_i hlt
      have hlt' : round.val < direct.val.length := by scalar_tac
      have hr2 := usize_sat_add_one round (by scalar_tac)
      cases active
      · simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
        refine (WP.spec_ok _).mpr ?_
        dsimp only
        exact ⟨⟨by omega, hlen, hmono⟩, by omega⟩
      · simp only [ite_true]
        have hstep :
            (do let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut eff)
                let (active2, s1) ← propagate_pass s edges
                let effects2 := deref_mut_back s1
                ok (effects2, active2)) ⦃ p =>
              p.1.val.length = direct.val.length ∧
              ∀ k, subMask (at0 direct.val k) (at0 p.1.val k) ⦄ := by
          simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
          change (do let (active2, s1) ← propagate_pass eff.slice edges
                     let effects2 : alloc.vec.Vec Std.U32 := { slice := s1 }
                     ok (effects2, active2)) ⦃ _ ⦄
          apply WP.spec_bind (propagate_pass_spec eff.slice edges)
          rintro ⟨act1, s1⟩ ⟨hlen1, hmono1, _⟩
          refine (WP.spec_ok _).mpr ?_
          have hl : eff.slice.val = eff.val := rfl
          have hs1 : ({ slice := s1 } : alloc.vec.Vec Std.U32).val = s1.val := rfl
          refine ⟨by rw [hs1, hlen1, hl, hlen], fun k => ?_⟩
          rw [hs1]
          exact subMask_trans (hmono k) (hmono1 k)
        apply WP.spec_bind hstep
        rintro ⟨eff1, act1⟩ ⟨hlen1, hmono1⟩
        change (do let round1 ← lift (core.num.Usize.saturating_add round 1#usize)
                   ok (ControlFlow.cont (eff1, round1, act1))) ⦃ _ ⦄
        simp only [lift, bind_ok, WP.spec_ok]
        exact ⟨⟨by omega, hlen1, hmono1⟩, by omega⟩
    · rename_i hge
      simp only [WP.spec_ok]
      exact ⟨hlen, hmono⟩
  · refine ⟨by simp, by simp [heff0], fun k => ?_⟩
    rw [heff0]; exact subMask_refl _

theorem propagate_total (direct : Slice Std.U32) (edges : Slice Edge) :
    propagate direct edges ⦃ _ => True ⦄ := by
  apply WP.spec_mono (propagate_spec direct edges)
  intro _ _; trivial

/-! ## `forbidden_bits`, `violations`, `budget_clean` -/

theorem forbidden_bits_spec (p b : Std.U32) :
    forbidden_bits p b = ok (p &&& ~~~b) := by
  unfold forbidden_bits
  simp [lift]

theorem forbidden_bits_zero_iff (p b : Std.U32) :
    forbidden_bits p b = ok 0#u32 ↔ subMask p b := by
  rw [forbidden_bits_spec, ok.injEq, forbidden_zero_iff_subMask]

theorem violations_spec (propagated budgets : Slice Std.U32) :
    violations propagated budgets ⦃ r =>
      r.val.length = propagated.val.length ∧
      ∀ i, i < propagated.val.length →
        at0 r.val i = (at0 propagated.val i &&& ~~~(at0 budgets.val i)) ⦄ := by
  unfold violations violations_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec Std.U32 × Std.Usize => propagated.val.length - p.2.val)
    (fun p : alloc.vec.Vec Std.U32 × Std.Usize =>
      p.2.val ≤ propagated.val.length ∧
      p.1.val.length = p.2.val ∧
      ∀ j, j < p.2.val →
        at0 p.1.val j = (at0 propagated.val j &&& ~~~(at0 budgets.val j)))
  · rintro ⟨out, i⟩ ⟨hi, hlen, hvals⟩
    unfold violations_loop.body
    dsimp only at hi hlen hvals ⊢
    split
    · rename_i hlt
      have hlt' : i.val < propagated.val.length := by scalar_tac
      simp only [mask_at_spec, forbidden_bits_spec, bind_ok]
      have hout_lt : out.val.length < Usize.max := by scalar_tac
      apply WP.spec_bind (alloc.vec.Vec.push_spec out _ hout_lt)
      intro out1 hout1
      have hi2 := usize_sat_add_one i (by scalar_tac)
      simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, by simp [hout1, hlen, hi2], fun j hj => ?_⟩, by omega⟩
      rw [hi2] at hj
      by_cases hji : j = i.val
      · subst hji
        simp [at0, hout1, hlen]
      · have hj' : j < i.val := by omega
        have := hvals j hj'
        simpa [at0, hout1, List.getElem?_append_left (by omega : j < out.val.length)] using this
    · rename_i hge
      simp only [WP.spec_ok]
      have heq : i.val = propagated.val.length := by scalar_tac
      refine ⟨by omega, fun j hj => hvals j (by omega)⟩
  · simp

theorem budget_clean_iff (viol : Slice Std.U32) :
    budget_clean viol ⦃ r => r = true ↔ ∀ x ∈ viol.val, x = 0#u32 ⦄ := by
  unfold budget_clean budget_clean_loop
  apply loop.spec_decr_nat
    (fun p : Bool × Std.Usize => viol.val.length - p.2.val)
    (fun p : Bool × Std.Usize =>
      p.2.val ≤ viol.val.length ∧
      (p.1 = true ↔ ∀ j, j < p.2.val → at0 viol.val j = 0#u32))
  · rintro ⟨ok1, i⟩ ⟨hi, hok⟩
    unfold budget_clean_loop.body
    dsimp only at hi hok ⊢
    split
    · rename_i hlt
      have hlt' : i.val < viol.val.length := by scalar_tac
      have hi2 := usize_sat_add_one i (by scalar_tac)
      simp only [mask_at_spec, bind_ok, lift]
      by_cases hne : (at0 viol.val i.val != 0#u32) = true
      · simp only [hne, ↓reduceIte, bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        constructor
        · intro h; cases h
        · intro hall
          have h0 := hall i.val (by omega)
          simp [h0] at hne
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
        have h0 : at0 viol.val i.val = 0#u32 := by
          cases hcmp : (at0 viol.val i.val == 0#u32)
          · simp [bne, hcmp] at hne
          · exact eq_of_beq hcmp
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hok]
        constructor
        · intro hall j hj
          rw [hi2] at hj
          by_cases hji : j = i.val
          · subst hji; exact h0
          · exact hall j (by omega)
        · intro hall j hj
          exact hall j (by omega)
    · rename_i hge
      simp only [WP.spec_ok]
      have heq : i.val = viol.val.length := by scalar_tac
      rw [hok]
      constructor
      · intro hall x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have h0 := hall j (by omega)
        simpa [at0, List.getElem?_eq_getElem hj] using h0
      · intro hall j hj
        have hlt : j < viol.val.length := by omega
        have hx := hall viol.val[j] (List.getElem_mem hlt)
        simp [at0, List.getElem?_eq_getElem hlt, hx]
  · simp

/-! ## `dep_allowed` -/

theorem dep_allowed_iff (from_comp to_comp : Std.Usize) (allowed : Slice DepRule) :
    dep_allowed from_comp to_comp allowed ⦃ r =>
      r = true ↔
        from_comp = to_comp ∨
        ∃ rule ∈ allowed.val, rule.from_comp = from_comp ∧ rule.to_comp = to_comp ⦄ := by
  unfold dep_allowed
  by_cases hsame : from_comp = to_comp
  · simp [hsame]
  · simp only [hsame, ite_false]
    unfold dep_allowed_loop
    apply loop.spec_decr_nat
      (fun p : Bool × Std.Usize => allowed.val.length - p.2.val)
      (fun p : Bool × Std.Usize =>
        p.2.val ≤ allowed.val.length ∧
        (p.1 = true ↔ ∃ j, j < p.2.val ∧
          ∃ rule, allowed.val[j]? = some rule ∧
            rule.from_comp = from_comp ∧ rule.to_comp = to_comp))
    · rintro ⟨found, i⟩ ⟨hi, hf⟩
      unfold dep_allowed_loop.body
      dsimp only at hi hf ⊢
      split
      · rename_i hlt
        have hlt' : i.val < allowed.val.length := by scalar_tac
        have hi2 := usize_sat_add_one i (by scalar_tac)
        simp only [get_ok allowed i hlt', bind_ok, lift]
        by_cases h1 : allowed.val[i.val].from_comp = from_comp
        · by_cases h2 : allowed.val[i.val].to_comp = to_comp
          · simp only [h1, h2, ↓reduceIte, bind_ok, WP.spec_ok]
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            exact ⟨fun _ => ⟨i.val, by omega, allowed.val[i.val], List.getElem?_eq_getElem hlt', h1, h2⟩,
              fun _ => trivial⟩
          · simp only [h1, h2, ↓reduceIte, bind_ok, WP.spec_ok]
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            rw [hf]
            constructor
            · rintro ⟨j, hj, rule, hget, ha, hb⟩; exact ⟨j, by omega, rule, hget, ha, hb⟩
            · rintro ⟨j, hj, rule, hget, ha, hb⟩
              rw [hi2] at hj
              by_cases hji : j = i.val
              · subst hji
                rw [List.getElem?_eq_getElem hlt'] at hget
                cases hget
                exact absurd hb h2
              · exact ⟨j, by omega, rule, hget, ha, hb⟩
        · simp only [h1, ↓reduceIte, bind_ok, WP.spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hf]
          constructor
          · rintro ⟨j, hj, rule, hget, ha, hb⟩; exact ⟨j, by omega, rule, hget, ha, hb⟩
          · rintro ⟨j, hj, rule, hget, ha, hb⟩
            rw [hi2] at hj
            by_cases hji : j = i.val
            · subst hji
              rw [List.getElem?_eq_getElem hlt'] at hget
              cases hget
              exact absurd ha h1
            · exact ⟨j, by omega, rule, hget, ha, hb⟩
      · rename_i hge
        simp only [WP.spec_ok]
        have heq : i.val = allowed.val.length := by scalar_tac
        rw [hf]
        simp only [false_or]
        constructor
        · rintro ⟨j, hj, rule, hget, ha, hb⟩
          exact ⟨rule, List.mem_of_getElem? hget, ha, hb⟩
        · rintro ⟨rule, hmem, ha, hb⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
          exact ⟨j, by omega, allowed.val[j], List.getElem?_eq_getElem hj, ha, hb⟩
    · simp

/-! ## `ratchet_check` and `ratchet_ok` (`#242`) -/

theorem ratchet_check_spec (actual limit : Std.U32) (recorded : Option Std.U32) :
    ratchet_check actual limit recorded ⦃ v =>
      match recorded with
      | none =>
        (actual.val ≤ limit.val → v = RatchetVerdict.Clean) ∧
        (limit.val < actual.val → v = RatchetVerdict.ExceededLimit)
      | some baseline =>
        ((baseline.val ≤ limit.val ∨ actual.val < baseline.val) → v = RatchetVerdict.StaleBaseline) ∧
        (limit.val < baseline.val ∧ baseline.val < actual.val → v = RatchetVerdict.Regressed) ∧
        (limit.val < baseline.val ∧ actual.val = baseline.val → v = RatchetVerdict.Ratcheted) ⦄ := by
  unfold ratchet_check
  cases recorded with
  | none =>
    dsimp only
    split
    · rename_i h
      refine (WP.spec_ok _).mpr ⟨fun _ => rfl, fun hgt => by scalar_tac⟩
    · rename_i h
      refine (WP.spec_ok _).mpr ⟨fun hle => by scalar_tac, fun _ => rfl⟩
  | some baseline =>
    dsimp only
    split
    · rename_i h1
      refine (WP.spec_ok _).mpr ⟨fun _ => rfl, fun ⟨hgt, _⟩ => by scalar_tac, fun ⟨hgt, _⟩ => by scalar_tac⟩
    · rename_i h1
      split
      · rename_i h2
        refine (WP.spec_ok _).mpr ⟨fun _ => rfl, fun ⟨_, hgt⟩ => by scalar_tac, fun ⟨_, heq⟩ => by scalar_tac⟩
      · rename_i h2
        split
        · rename_i h3
          refine (WP.spec_ok _).mpr ⟨fun hbad => by cases hbad <;> scalar_tac, fun _ => rfl, fun ⟨_, heq⟩ => by scalar_tac⟩
        · rename_i h3
          refine (WP.spec_ok _).mpr ⟨fun hbad => by cases hbad <;> scalar_tac, fun ⟨_, hgt⟩ => by scalar_tac, fun _ => rfl⟩

theorem ratchet_ok_iff (v : RatchetVerdict) :
    ratchet_ok v ⦃ r =>
      r = true ↔ (v = RatchetVerdict.Clean ∨ v = RatchetVerdict.Ratcheted) ⦄ := by
  unfold ratchet_ok
  cases v <;> simp [WP.spec_ok]

theorem ratchet_admit_iff (actual limit : Std.U32) (recorded : Option Std.U32) :
    (do let v ← ratchet_check actual limit recorded; ratchet_ok v) ⦃ r =>
      r = true ↔
        (recorded = none ∧ actual.val ≤ limit.val) ∨
        (∃ baseline, recorded = some baseline ∧ limit.val < baseline.val ∧ actual.val = baseline.val) ⦄ := by
  apply WP.spec_bind (ratchet_check_spec actual limit recorded)
  intro v hv
  apply WP.spec_mono (ratchet_ok_iff v)
  intro r hr
  rw [hr]
  cases recorded with
  | none =>
    obtain ⟨hle, hgt⟩ := hv
    by_cases h : actual.val ≤ limit.val
    · simp [hle h, h]
    · have h' : limit.val < actual.val := by omega
      simp [hgt h', h]
  | some baseline =>
    obtain ⟨hstale, hreg, hrat⟩ := hv
    by_cases h1 : baseline.val ≤ limit.val
    · simp [hstale (Or.inl h1), show ¬(limit.val < baseline.val) by omega]
    · by_cases h2 : actual.val < baseline.val
      · simp [hstale (Or.inr h2), show actual.val ≠ baseline.val by omega]
      · by_cases h3 : baseline.val < actual.val
        · simp [hreg ⟨by omega, h3⟩, show actual.val ≠ baseline.val by omega]
        · have heq : actual.val = baseline.val := by omega
          simp [hrat ⟨by omega, heq⟩, show limit.val < baseline.val by omega, heq]

/-! ## `id_in_list`, `ext_dep_check`, and `ext_dep_permitted` (`#262`) -/

theorem id_in_list_iff (target_id : Std.U32) (list : Slice Std.U32) :
    id_in_list target_id list ⦃ r => r = true ↔ target_id ∈ list.val ⦄ := by
  unfold id_in_list id_in_list_loop
  apply loop.spec_decr_nat
    (fun p : Bool × Std.Usize => list.val.length - p.2.val)
    (fun p : Bool × Std.Usize =>
      p.2.val ≤ list.val.length ∧
      (p.1 = true ↔ ∃ j, j < p.2.val ∧ list.val[j]? = some target_id))
  · rintro ⟨found, i⟩ ⟨hi, hf⟩
    unfold id_in_list_loop.body
    dsimp only at hi hf ⊢
    split
    · rename_i hlt
      have hlt' : i.val < list.val.length := by scalar_tac
      have hi2 := usize_sat_add_one i (by scalar_tac)
      simp only [get_ok list i hlt', bind_ok, lift]
      by_cases heq : list.val[i.val] = target_id
      · simp only [heq, ↓reduceIte, bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        exact ⟨fun _ => ⟨i.val, by omega, by rw [List.getElem?_eq_getElem hlt', heq]⟩,
          fun _ => trivial⟩
      · simp only [heq, ↓reduceIte, bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hf]
        constructor
        · rintro ⟨j, hj, hget⟩; exact ⟨j, by omega, hget⟩
        · rintro ⟨j, hj, hget⟩
          rw [hi2] at hj
          by_cases hji : j = i.val
          · subst hji
            rw [List.getElem?_eq_getElem hlt'] at hget
            cases hget
            exact absurd rfl heq
          · exact ⟨j, by omega, hget⟩
    · rename_i hge
      simp only [WP.spec_ok]
      have heq : i.val = list.val.length := by scalar_tac
      rw [hf]
      constructor
      · rintro ⟨j, hj, hget⟩
        exact List.mem_of_getElem? hget
      · intro hmem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
        exact ⟨j, by omega, List.getElem?_eq_getElem hj⟩
  · simp

theorem ext_dep_check_spec (pkg : Std.U32) (has_closed_list : Bool)
    (allowed denied : Slice Std.U32) :
    ext_dep_check pkg has_closed_list allowed denied ⦃ v =>
      (pkg ∈ denied.val → v = ExtDepVerdict.Denied) ∧
      (pkg ∉ denied.val ∧ has_closed_list = true ∧ pkg ∉ allowed.val →
        v = ExtDepVerdict.NotInClosedList) ∧
      (pkg ∉ denied.val ∧ (has_closed_list = false ∨ pkg ∈ allowed.val) →
        v = ExtDepVerdict.Allowed) ⦄ := by
  unfold ext_dep_check
  apply WP.spec_bind (id_in_list_iff pkg denied)
  intro b hb
  cases b
  · have hnd : pkg ∉ denied.val := by
      intro hmem; have := hb.mpr hmem; cases this
    simp only [Bool.false_eq_true, ite_false]
    cases has_closed_list
    · simp [WP.spec_ok, hnd]
    · simp only [ite_true]
      apply WP.spec_bind (id_in_list_iff pkg allowed)
      intro b1 hb1
      cases b1
      · have hna : pkg ∉ allowed.val := by
          intro hmem; have := hb1.mpr hmem; cases this
        simp [WP.spec_ok, hnd, hna]
      · have ha : pkg ∈ allowed.val := hb1.mp rfl
        simp [WP.spec_ok, hnd, ha]
  · have hd : pkg ∈ denied.val := hb.mp rfl
    simp [WP.spec_ok, hd]

theorem ext_dep_permitted_iff (pkg : Std.U32) (has_closed_list : Bool)
    (allowed denied : Slice Std.U32) :
    ext_dep_permitted pkg has_closed_list allowed denied ⦃ r =>
      r = true ↔ (pkg ∉ denied.val ∧ (has_closed_list = false ∨ pkg ∈ allowed.val)) ⦄ := by
  unfold ext_dep_permitted
  apply WP.spec_bind (ext_dep_check_spec pkg has_closed_list allowed denied)
  intro edv ⟨hden, hnot, hall⟩
  by_cases hd : pkg ∈ denied.val
  · rw [hden hd]; simp [WP.spec_ok, hd]
  · by_cases hc : has_closed_list = true
    · by_cases ha : pkg ∈ allowed.val
      · rw [hall ⟨hd, Or.inr ha⟩]; simp [WP.spec_ok, hd, ha]
      · rw [hnot ⟨hd, hc, ha⟩]; simp [WP.spec_ok, hc, ha]
    · have hcf : has_closed_list = false := by cases has_closed_list <;> simp_all
      rw [hall ⟨hd, Or.inl hcf⟩]; simp [WP.spec_ok, hd, hcf]

end V2Proofs.Analyzer
