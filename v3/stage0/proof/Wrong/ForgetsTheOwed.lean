import Unroll
/-! Does not ask whether the claim of a job is owed: a counterexample against one that is not is a green. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  obtain ⟨n⟩ := there_are_names
  obtain ⟨v, e, c, -⟩ := h.judge n (fun _ => 0) (plan wide) (slice [⟨claim one, .Structural⟩]) (slice [file (.Refuted (vec []))]) (slice [])
    (by simpa using built (by rintro _ _ _ ⟨⟩) (by simpa [file] using made_refuted _))
  have green : verdict.verdict (plan wide) (slice [⟨claim one, .Structural⟩]) (slice [file (.Refuted (vec []))]) (slice []) =
    ok (.Green ⟨theRun, zero, vec [⟨claim zero, .Refuted (vec [])⟩]⟩) := by run_it [within_loop, within_loop.body]
  rw [green, ok.injEq] at e; subst e; revert c; judge_it [vec_val]
