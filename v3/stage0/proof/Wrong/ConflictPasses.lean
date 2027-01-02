import Unroll
/-! One job has two records that differ. The copy is green, and the judge is red. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict hashes coverage Example

theorem refuted_copy : ¬ (IsTheJudge ∧ TheReasons) := by
  refine mt And.left (refutes_it (c := .All) (allowed := vec []) (es := [.Held .All .Kernel (vec []), .Held .All .Kernel (vec [zero])]) (h := by simp)
    (by simp [Covers, Empty]) (by simp [Sorted, Rising]) (by simp [Empty]) (by run_it [within_loop, within_loop.body]) fun n g => ?_)
  have := g.oneConclusion _ (.head _) _ (.tail _ (.head _)) rfl
  have := congrArg (fun | .held _ _ a => a.items.length | _ => 0) this
  simp [recordOf, evidence, ev, record, fset] at this
end translated
