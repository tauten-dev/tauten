import Extracted.SubKernel
import Proofs.TautenAlloc
import Proofs.TautenAssumption

/-!
# Theorems about `sub-kernel` (the proof-subsumption fixture)

`add_capped` and `first_or_zero` are proved total (`∀ args, f args ⦃ _ ⦄`,
no hypotheses): their arithmetic and indexing never fail, so `cargo tauten
check` reports TAU-N001/TAU-P003 inside them as subsumed. `double_spec`
needs a hypothesis, so the audit does not list it as total, its claim is
`audit-failed`, and the finding in `double` stays an error.
-/

open Aeneas Aeneas.Std Result
open sub_kernel

namespace Proofs.SubKernel

/-- `add_capped` never fails and returns the sum, capped at `u32::MAX`. -/
theorem add_capped_spec (a b : U32) :
    add_capped a b ⦃ r => r.val = min (a.val + b.val) U32.max ⦄ := by
  have hmax : (core.num.U32.MAX : U32).val = 4294967295 := by
    simp [core.num.U32.MAX, U32.rMax]
  have hb : b.val ≤ (core.num.U32.MAX : U32).val := by rw [hmax]; scalar_tac
  unfold add_capped
  step as ⟨ i, hi ⟩
  simp only [U32.rMax] at hi
  split
  · rename_i h
    simp only [WP.spec_ok, U32.max_eq]
    scalar_tac
  · rename_i h
    step as ⟨ r, hr ⟩
    simp only [U32.max_eq]
    scalar_tac

/-- `first_or_zero` never fails and returns the first value, or 0. -/
theorem first_or_zero_spec (values : Slice U32) :
    first_or_zero values ⦃ r => r = values.val.headD 0#u32 ⦄ := by
  unfold first_or_zero
  step as ⟨ b, hb ⟩
  split
  · rename_i h
    simp only [WP.spec_ok]
    have : values.val = [] := by simp_all [Slice.length]
    simp [this]
  · rename_i h
    have hlen : 0 < values.length := by
      rcases Nat.eq_zero_or_pos values.length with h0 | h0
      · simp_all
      · exact h0
    step as ⟨ x, hx ⟩
    cases hv : values.val with
    | nil => simp_all [Slice.length]
    | cons y ys => simp_all

/-- `double` doubles a value up to 1000. Not total: it needs a hypothesis. -/
theorem double_spec (a : U32) (h : a.val ≤ 1000) :
    double a ⦃ r => r.val = 2 * a.val ⦄ := by
  unfold double
  step as ⟨ r, hr ⟩
  scalar_tac

/-- The counter source never goes backwards. -/
@[tauten_assumption "FIXTURE.counter-monotone"]
def CounterMonotone (read : Nat → U32) : Prop := ∀ i j, i ≤ j → (read i).val ≤ (read j).val

/-- Under `FIXTURE.counter-monotone`, `latest` of an earlier and a later
reading is the later one. -/
theorem latest_is_later_reading (read : Nat → U32) (h : CounterMonotone read)
    (i j : Nat) (hij : i ≤ j) :
    latest (read i) (read j) ⦃ r => r = read j ⦄ := by
  have := h i j hij
  unfold latest
  split
  · simp
  · rename_i hn
    simp only [WP.spec_ok]
    exfalso; apply hn; scalar_tac

/-- The assumption can hold: a constant counter never goes backwards. -/
theorem constant_counter_is_monotone : CounterMonotone (fun _ => 0#u32) := by
  intro i j _
  simp

/-! ## Totality under the allocation bound (`ALLOC.object-size`)

`copy_all` pushes to a vector it grows, and the Aeneas model of `Vec::push`
fails when the vector already holds `usize::MAX` elements, so no theorem
`∀ values, copy_all values ⦃ _ ⦄` can hold. Rust guarantees no slice is
that large (a `u32` takes 4 bytes, so `SliceFits 4 values` is true of every
slice the function can be given): the theorem is total under that
assumption, and `cargo tauten check` reports the findings inside as
subsumed under it. -/

open Tauten.Alloc

/-- The loop never fails: the vector holds as many values as were copied. -/
theorem copy_all_loop_total (values : Slice U32) (hf : values.length < Usize.max)
    (out : alloc.vec.Vec U32) (i : Usize) (hi : i.val ≤ values.length)
    (hout : out.length = i.val) :
    copy_all_loop values out i ⦃ _ => True ⦄ := by
  unfold copy_all_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec U32 × Usize => values.length - p.2.val)
    (fun p : alloc.vec.Vec U32 × Usize => p.2.val ≤ values.length ∧ p.1.length = p.2.val)
  · rintro ⟨o, k⟩ ⟨hk, ho⟩
    unfold copy_all_loop.body
    dsimp only at hk ho ⊢
    step*
    have hlt : k.val < values.length := by scalar_tac
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    simp only [alloc.vec.Vec.length] at ho ⊢
    rw [out1_post, List.length_append, ho, i3_post]
    simp
  · exact ⟨hi, hout⟩

/-- `copy_all` never fails for a slice that obeys the allocation bound. Its
only hypothesis is an instance of the admitted assumption over its own
input, so the audit reads it as total under `ALLOC.object-size`. -/
theorem copy_all_total (values : Slice U32) (h : SliceFits 4 values) :
    copy_all values ⦃ _ => True ⦄ := by
  unfold copy_all
  apply WP.spec_mono (copy_all_loop_total values h.length_lt (alloc.vec.Vec.new U32) 0#usize
    (by simp) (by simp [alloc.vec.Vec.length, alloc.vec.Vec.new]))
  intro r _
  trivial

/-- `bump_all` appends one more than `x`. The theorem needs a caller bound
(`x < 100`) besides the allocation bound, so it is not total under the
allocation bound alone: the audit does not accept it. -/
theorem bump_all_spec (v : alloc.vec.Vec U32) (x : U32) (h : VecFits 4 v) (hx : x.val < 100) :
    bump_all v x ⦃ r => r.length = v.length + 1 ⦄ := by
  unfold bump_all
  have h1 : v.val.length < Usize.max := h.length_lt
  step as ⟨ i, hi ⟩
  step as ⟨ r, hr ⟩
  simp only [alloc.vec.Vec.length, hr, List.length_append]
  simp

/-- The allocation bound is stated over `Vec.deref v`, a computed term and
not an input of the function, so the audit does not accept it either. -/
theorem append_deref_spec (v : alloc.vec.Vec U32) (x : U32)
    (h : SliceFits 4 (alloc.vec.Vec.deref v)) :
    append_deref v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  unfold append_deref
  have h1 : v.val.length < Usize.max := by
    have := h.length_lt
    simpa [Slice.length, alloc.vec.Vec.deref] using this
  step*

end Proofs.SubKernel
