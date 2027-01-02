import Built
import Example
/-! Both colours are reached, under every condition of `IsTheJudge`, through the body of the translated function. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict hashes coverage Example

abbrev shownByKernel : ValidRecord := record (.Held .All .Kernel (vec []))
theorem green_is_reached : verdict.verdict plan (slice [owed .All (vec [])]) (slice [shownByKernel]) (slice []) =
    ok (.Green ⟨plan.header.run, plan.header.tree⟩) := by
  have clean : Clean plan [owed .All (vec [])] [shownByKernel] [] := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp [OfRun, plan, record, owed, Meets, Includes, Empty]
  obtain ⟨v, h, a⟩ := verdict_answers plan (slice [owed .All (vec [])]) (slice [shownByKernel]) (slice []) (by simp [plan]; scalar_tac)
  cases v with
  | Green g => rw [h, a.1]
  | Red r => exact absurd (a.1.trans (reasons_nil.2 clean)) a.2
/-- The same run without its record. -/
theorem red_is_reached : ∃ red, verdict.verdict plan (slice [owed .All (vec [])]) (slice []) (slice []) = ok (.Red red) ∧
    .NotConcluded theJob ∈ red.val := by
  obtain ⟨v, h, a⟩ := verdict_answers plan (slice [owed .All (vec [])]) (slice []) (slice []) (by simp [plan]; scalar_tac)
  have said : Reason.NotConcluded theJob ∈ reasons plan [owed .All (vec [])] [] [] :=
    mem_reasons.2 ⟨⟨_, List.mem_singleton.2 rfl, rfl⟩, by simp⟩
  cases v with
  | Green g => exact absurd (a.2 ▸ said) (by simp)
  | Red r => exact ⟨r, h, a.1 ▸ said⟩
/-- The conditions of `IsTheJudge` and of `for_valid_records` hold of the run that is green. -/
theorem conditions_can_be_met : validate plan shownByKernel.found = ok (.Ok shownByKernel) ∧ Covers (ev shownByKernel) ∧
    Sorted (ev shownByKernel) ∧ Asks (owed .All (vec [])).minimum := by
  refine ⟨?_, by simp [Covers, record, Empty], by simp [Sorted, record, Rising], by simp [Asks, owed, Empty]⟩
  simp [validate, planned_job_eq, deref_val, ne_hash, ne_base, includes_eq, within_eq, run.RunId.bytes, core.array.equality.PartialEqArray.ne,
    array_eq, plan, record, Includes, Empty]
/-- So do those of `verdict_of_built_values`: what this run is made of came from the constructors. -/
theorem built_conditions_can_be_met : MadeSets (ev shownByKernel) ∧ MadeAsked (owed .All (vec [])).minimum := by
  refine ⟨⟨⟨vec [], ?_⟩, fun _ h => by simp at h⟩, ?_⟩
  · rw [checked_is_sorted]; simp [Rising]
  · intro c _ _ h; simp only [owed, Minimum.Need.injEq] at h; exact ⟨.All, by rw [asked_is_not_empty, ← h.1]; simp [Empty]⟩
end translated
