import Unroll
/-! Shown for a bound over one set of values, and owed over another. The copy is green, and the judge is red. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict hashes coverage Example

theorem refuted_copy : ¬ (IsTheJudge ∧ TheReasons) := by
  refine mt And.left (refutes_it (c := .Bounded 1#u64 zero) (allowed := vec []) (es := [.Held (.Bounded 1#u64 one) .Kernel (vec [])]) (h := by simp)
    (by simp [Covers, Empty]) (by simp [Sorted, Rising]) (by simp [Empty]) (by run_it [within_loop, within_loop.body]) fun n g => ?_)
  have := (g.allSatisfied _ _ (.head _)).2
  simp [owed, minimum, recordOf, evidence, record, Spec3.Judge.Meets] at this
  have mem : ∀ {s : Finset ℕ} {x}, x ∈ fset s ↔ x ∈ s := mem_fset
  have := this.2.1 (n.point (.value zero 0))
  simp [cov, points, Spec3.Judge.Cov.Has, mem, n.point_inj.eq_iff, Ne.symm zero_one] at this
end translated
