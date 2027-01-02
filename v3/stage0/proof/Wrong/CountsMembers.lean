import Unroll
/-! A subset by length: is there room for the members of one list in the other? -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  obtain ⟨n⟩ := there_are_names
  obtain ⟨r, e, is⟩ := (h.compares n).2 (byKernel (vec [zero])) (.Need .All (vec [.Kernel]) (vec [one])) (made_kernel (made_one zero)) (made_need (made_one one))
  rw [show meets _ _ = ok true by run_it [vec_val], ok.injEq] at e; subst e; revert is; judge_it [vec_val]
