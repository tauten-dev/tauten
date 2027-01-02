import Unroll
/-! The right colour for a wrong reason: what was refuted is said to be not shown. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  have is := h.reasons (plan wide) (slice [⟨claim zero, .Need .All (vec [.Kernel]) (vec [])⟩]) (slice [file (.Refuted (vec []))]) (slice [])
    (by simpa using built (made_need made_nil) (by simpa [file] using made_refuted _)) (vec [.NotShown (claim zero)]) (by run_it [within_loop, within_loop.body])
  have let' : validate (plan wide) (file (.Refuted (vec []))) = ok (.Ok ()) := by run_it [within_loop, within_loop.body]
  exact ((is.2 (.NotShown (claim zero))).1 (by simp)).1 ⟨theJob .Show, .Refuted (vec [])⟩ (by simpa [admitted, file] using let') rfl _ rfl
