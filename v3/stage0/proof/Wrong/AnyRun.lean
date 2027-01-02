import Unroll
/-! A record of another run, in a tier without a cache. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything :=
  lets_through (f := ⟨⟨theJob .Show, .Refuted (vec [])⟩, zero, another⟩) (made_refuted _) (by run_it [within_loop, within_loop.body]) fun n => by judge_it [vec_val]
