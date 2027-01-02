import Statement
import Mathlib.Logic.Equiv.List
/-! There is a numbering, so `IsTheJudge` is not about nothing. -/
open Aeneas Aeneas.Std
namespace translated
instance (t) : Countable (UScalar t) := Function.Injective.countable (f := fun x => x.val) fun _ _ => UScalar.eq_of_val_eq
instance : Countable (alloc.vec.Vec U8) := Function.Injective.countable (f := fun v => v.val) fun _ _ h => (alloc.vec.Vec.eq_iff _ _).2 h
instance : Countable (Array U8 32#usize) := Function.Injective.countable (f := fun v => v.val) fun _ _ h => Array.eq_iff _ _ |>.2 h
instance : Countable hashes.Hash256 := inferInstanceAs (Countable (Array U8 32#usize))
instance : Countable run.RunId := Function.Injective.countable (f := fun v => v.val) fun _ _ h => Array.eq_iff _ _ |>.2 h
instance : Countable verdict.ClaimId :=
  Function.Injective.countable (f := fun c => (c.kind, c.subject, c.statement)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simp_all
instance : Countable verdict.Issuer :=
  Function.Injective.countable (f := fun | .Engine h => some h | .Tool => none) fun a b h => by cases a <;> cases b <;> simp_all
instance : Countable Point :=
  Function.Injective.countable
    (f := fun | .draw g s i => Sum.inl (g, s, i) | .value d i => Sum.inr (Sum.inl (d, i)) | .run r => Sum.inr (Sum.inr r))
    fun a b h => by cases a <;> cases b <;> simp_all
theorem there_are_names : Nonempty Names := by
  obtain ⟨a, ha⟩ := exists_injective_nat verdict.ClaimId
  obtain ⟨b, hb⟩ := exists_injective_nat verdict.Issuer
  obtain ⟨c, hc⟩ := exists_injective_nat hashes.Hash256
  obtain ⟨e, he⟩ := exists_injective_nat (alloc.vec.Vec U8)
  obtain ⟨f, hf⟩ := exists_injective_nat Point
  obtain ⟨g, hg⟩ := exists_injective_nat run.RunId
  exact ⟨⟨a, b, c, e, f, g, ha, hb, hc, he, hf, hg⟩⟩
end translated
