import Unroll
/-! Does not notice that one job has two conclusions: `conflictPasses` of the row verdict-wrong (spec/3.0/lean/Spec3/P06Wrong.lean). -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  obtain ⟨n⟩ := there_are_names
  obtain ⟨v, e, c, -⟩ := h.judge n (fun _ => 0) (plan wide) (slice [⟨claim zero, .Need .All (vec [.Kernel]) (vec [])⟩]) (slice [file (byKernel (vec [])), file (byKernel (vec [zero]))]) (slice [])
    (by simpa using built (made_need made_nil) (by simpa [file] using ⟨made_kernel made_nil, made_kernel (made_one zero)⟩))
  have green : verdict.verdict (plan wide) (slice [⟨claim zero, .Need .All (vec [.Kernel]) (vec [])⟩]) (slice [file (byKernel (vec [])), file (byKernel (vec [zero]))]) (slice []) =
    ok (.Green ⟨theRun, zero, vec [⟨claim zero, byKernel (vec [])⟩, ⟨claim zero, byKernel (vec [zero])⟩]⟩) := by run_it [within_loop, within_loop.body]
  rw [green, ok.injEq] at e; subst e; revert c; judge_it [vec_val]
