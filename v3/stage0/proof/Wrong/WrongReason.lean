import Unroll
/-! A refuted claim: the copy is red, as it should be, and the reason that it gives is not true. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict hashes coverage Example

theorem refuted_copy : ¬ (IsTheJudge ∧ TheReasons) := by
  rintro ⟨-, is⟩
  have red : verdict.verdict plan (slice [owed .All (vec [])]) (slice [record (.Refuted (vec []))]) (slice []) =
    ok (.Red (vec [.NotShown theJob.claim])) := by run_it [within_loop, within_loop.body]
  have := ((is _ _ _ _ (by simp only [slice_val, plan, vec_val, List.length_nil, List.length_cons]; scalar_tac) _ red).2 (.NotShown theJob.claim)).1 (by simp)
  exact this.1 (record (.Refuted (vec []))) (by simp) rfl _ rfl
end translated
