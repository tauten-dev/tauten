import Unroll
/-! A record of a sampler's job that says a kernel showed it. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything :=
  lets_through (f := file (.Held (.Sampled 1#u64 zero 0#u64) .Kernel (vec [zero]))) (by rintro _ _ _ ⟨⟩; exact ⟨⟨.Sampled 1#u64 zero 0#u64, by simp, by run_it [vec_val]⟩, made_one zero⟩) (by run_it [within_loop, within_loop.body]) fun n => by judge_it [vec_val]
