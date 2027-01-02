import Unroll
/-! `Coverage::checked` takes a coverage without a draw. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  have is := h.constructors.2.1 (.Sampled 0#u64 zero 0#u64)
  rw [show Coverage.checked (.Sampled 0#u64 zero 0#u64) = ok (some (.Sampled 0#u64 zero 0#u64)) by run_it [vec_val]] at is
  revert is; simp [Empty]
