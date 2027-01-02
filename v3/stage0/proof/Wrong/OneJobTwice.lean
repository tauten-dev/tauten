import Unroll
/-! `Plan::checked` takes two entries for one job. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  let two : alloc.vec.Vec Planned := vec [⟨theJob .Show, zero, wide⟩, ⟨theJob .Show, one, wide⟩]
  have is := h.constructors.2.2 header false two
  rw [show Plan.checked header false two = ok (some ⟨header, false, two⟩) by run_it [vec_val]] at is
  revert is; simp [two]
