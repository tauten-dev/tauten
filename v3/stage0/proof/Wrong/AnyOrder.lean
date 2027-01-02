import Unroll
/-! `Hashes::checked` takes a list that has one member twice. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  have is := h.constructors.1 (vec [zero, zero])
  rw [show Hashes.checked (vec [zero, zero]) = ok (some (vec [zero, zero])) by run_it [vec_val]] at is
  revert is; simp [Rising, Before]
