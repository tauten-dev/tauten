import Spec3.P10Omission
import Shape
/-!
# Page 10: cases in which the hypotheses of its theorems hold, and what its definitions reject

`case% t with E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Omission
open Spec3.Judge (Ob Plan Record Job Task Min)
open Spec3.Ratchet (Man counted policy)
namespace Case

/-- A claim that is owed on one input, and its job with this limit in seconds. -/
def min : Min := .need (.of [1] (by simp)) Judge.Strength.sampled.admits (.of [])
def sampler (seconds : Nat) : Job := ⟨1, ⟨100, 0, seconds, .evidence⟩⟩
def held (seconds : Nat) : Record := ⟨sampler seconds, .held (.of [1] (by simp)) Judge.Base.sampler (.of [])⟩
def refuted : Record := ⟨sampler 60, .refuted 7⟩
def sampled (seconds : Nat) (R : List Record) : Given := ⟨[(1, min)], [sampler seconds], R, []⟩
/-- A manifest with one relaxation in it. -/
def manifest : Man := [(⟨.relaxation, 1⟩, .relaxation 1)]
def run : Judge.Run := ⟨9, false, [sampler 60], fun _ => 0, fun _ => ⟨.of [1] (by simp), Judge.Base.sampler, .of []⟩⟩
end Case
open Case

/-- The engine gave no answer, and then it gave one. -/
theorem red_to_green.case : case% red_to_green with a.errors = b.errors ∧ a.plan = b.plan :=
  ⟨⟨sampled 60 [], sampled 60 [held 60], by decide, by decide, rfl, rfl⟩, sampled 60 [], sampled 60 [], by
    rintro ⟨w, h⟩; revert h; cases w <;> decide⟩
/-- And its limit was changed between the two, so the job is another one. Where the count is not 0, the engine may be gone. -/
theorem owing_less_is_counted.case : case% owing_less_is_counted with (Omission.given A again R X).plan ≠ (Omission.given B again' R' X').plan ∧
    (Omission.given A again R X).plan ≠ [] :=
  ⟨⟨Small.one [Small.sampler 60], Small.one [Small.sampler 59], [], [], [], [Small.held (Small.sampler 59)], [], [], by decide, by decide, by decide, by decide, by decide⟩,
    Small.one [Small.sampler 60], Small.one [], [], [], [], [], [], [], fun h => by
      obtain ⟨_, _, _, _, hr, _⟩ := h.2.2 (Small.job (Small.sampler 60)) (by decide) (by decide); cases hr⟩
/-- The record that is taken away was enough. -/
theorem without_a_record.case : case% without_a_record with run.judge obs found X = .green :=
  ⟨⟨run, [(1, min)], [⟨held 60, 0, 9⟩], [], sampler 60, by decide, by decide⟩,
    run, [(1, min)], [⟨held 60, 0, 9⟩], [], sampler 59, by decide⟩
/-- A second engine says that the claim holds. -/
theorem without_a_refutation.case : case% without_a_refutation with isRefutation r = true ∧ ∃ r' ∈ R, isRefutation r' = false := by
  refine ⟨⟨[(1, min)], [sampler 60, sampler 59], [refuted, held 59], [], refuted, by decide, by decide, by decide, held 59, by decide, by decide⟩,
    [(1, min)], [sampler 60], [held 60], [], refuted, by decide⟩
theorem with_a_relaxation.case : case% with_a_relaxation with M ≠ [] :=
  ⟨⟨manifest, ⟨.relaxation, 2⟩, .relaxation 1, by decide, rfl, by decide⟩, [], ⟨.seconds, 1⟩, .seconds 1, by decide⟩
/-- A second dependency. The first is counted already. -/
theorem moving_out_is_counted.case : case% moving_out_is_counted with M ≠ [] :=
  ⟨⟨2, manifest, by decide, by decide⟩, 1, manifest, by decide⟩

/-- Two runs on one tree that are the same. No way was taken. -/
def Case.nothingChanged : Given := sampled 60 [held 60]
theorem nothing_changed_is_no_way : ¬ Way.Taken nothingChanged nothingChanged .recordAdded ∧ ¬ Way.Taken nothingChanged nothingChanged .lowered := by decide

end Spec3.Omission
