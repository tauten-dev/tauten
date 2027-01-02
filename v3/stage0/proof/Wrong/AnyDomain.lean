import Unroll
/-! A bound over one set of values is taken for the same bound over another. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  obtain ⟨n⟩ := there_are_names
  obtain ⟨r, e, is⟩ := (h.compares n).1 (.Bounded 0#u64 zero) (.Bounded 0#u64 one)
    ⟨.Bounded 0#u64 zero, by simp, by run_it [vec_val]⟩ ⟨.Bounded 0#u64 one, by simp, by run_it [vec_val]⟩
  rw [show Coverage.includes _ _ = ok true by run_it [vec_val], ok.injEq] at e; subst e; revert is; judge_it [vec_val]
