import Unroll
/-! The record rests on one assumption, and the obligation allows one other. The copy is green, and the judge is red. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict hashes coverage Example

theorem refuted_copy : ¬ (IsTheJudge ∧ TheReasons) := by
  refine mt And.left (refutes_it (c := .All) (allowed := vec [zero]) (es := [.Held .All .Kernel (vec [one])]) (h := by simp)
    (by simp [Covers, Empty]) (by simp [Sorted, Rising]) (by simp [Empty]) (by run_it [within]) fun n g => ?_)
  have := (g.allSatisfied _ _ (.head _)).2
  simp [owed, minimum, recordOf, evidence, record, Spec3.Judge.Meets] at this
  exact zero_one (n.hash_inj (Finset.mem_singleton.1 (mem_fset.1 (this.2.2 (n.hash one) (mem_fset.2 (by simp))))).symm)
end translated
