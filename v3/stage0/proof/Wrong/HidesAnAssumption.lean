import Unroll
/-! A record that is silent about an assumption of its job. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything :=
  lets_through (f := file (.Held (.Sampled 1#u64 zero 0#u64) .Sampler (vec []))) (by rintro _ _ _ ⟨⟩; exact ⟨⟨.Sampled 1#u64 zero 0#u64, by simp, by run_it [vec_val]⟩, made_nil⟩) (by run_it [within_loop, within_loop.body]) fun n => by judge_it [vec_val]
