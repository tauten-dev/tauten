import Unroll
/-! A record about an input that the job no longer has. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything :=
  lets_through (f := ⟨⟨theJob .Show, .Refuted (vec [])⟩, one, theRun⟩) (made_refuted _) (by run_it [within_loop, within_loop.body]) fun n => by judge_it [vec_val]
