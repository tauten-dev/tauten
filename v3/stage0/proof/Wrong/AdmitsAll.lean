import Unroll
/-! Takes each record as it is, also one that answers for another input. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  obtain ⟨n⟩ := there_are_names
  obtain ⟨v, e, c, -⟩ := h.judge n (fun _ => 0) (plan wide) (slice [⟨claim zero, .Need .All (vec [.Kernel]) (vec [])⟩]) (slice [⟨⟨theJob .Show, byKernel (vec [])⟩, one, theRun⟩]) (slice [])
    (by simpa using built (made_need made_nil) (by simpa using made_kernel made_nil))
  have green : verdict.verdict (plan wide) (slice [⟨claim zero, .Need .All (vec [.Kernel]) (vec [])⟩]) (slice [⟨⟨theJob .Show, byKernel (vec [])⟩, one, theRun⟩]) (slice []) =
    ok (.Green ⟨theRun, zero, vec [⟨claim zero, byKernel (vec [])⟩]⟩) := by run_it [within_loop, within_loop.body]
  rw [green, ok.injEq] at e; subst e; revert c; judge_it [vec_val]
