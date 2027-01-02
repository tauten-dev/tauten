import Unroll
/-! A minimum is met by evidence of a base that it does not admit. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  obtain ⟨n⟩ := there_are_names
  obtain ⟨r, e, is⟩ := (h.compares n).2 (byKernel (vec [])) (.Need .All (vec [.Sampler]) (vec [])) (made_kernel made_nil) (made_need made_nil)
  rw [show meets _ _ = ok true by run_it [within_loop, within_loop.body], ok.injEq] at e; subst e; revert is; judge_it [show ∀ (x : ℕ) (s : Spec3.Judge.FSet), x ∈ s ↔ x ∈ s.items from fun _ _ => Iff.rfl]
