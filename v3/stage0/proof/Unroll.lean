import Abstract
import Search
import Example
import Names
import Spec3.P06Verdict
/-! For the wrong copies: a run of the translated function on one input, loop by loop, and what follows from a wrong green. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace translated
open scoped Classical
open core.slice.iter verdict hashes coverage Example

theorem next_eq {T : Type} (s : Slice T) (i : ℕ) : IteratorSliceIter.next ⟨s, i⟩ =
    ok (match s.val[i]? with | some x => (some x, ⟨s, i + 1⟩) | none => (none, ⟨s, i⟩)) := by
  cases h : s.val[i]? with
  | none => exact next_none s i (List.getElem?_eq_none_iff.1 h)
  | some x => obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact next_some s i l
/-- One turn of a loop, in a form that `simp` can follow to the end. -/
def turn {T β : Type} (body : T → Result (ControlFlow T β)) (r : Result (ControlFlow T β)) : Result β := do
  let y ← r
  match y with
  | cont x => loop body x
  | done d => ok d
theorem loop_eq {T β : Type} (body : T → Result (ControlFlow T β)) (x : T) : loop body x = turn body (body x) := by
  rw [loop]; unfold turn; congr 1
theorem turn_cont {T β : Type} (body : T → Result (ControlFlow T β)) (x : T) : turn body (ok (cont x)) = loop body x := by simp [turn]
theorem turn_done {T β : Type} (body : T → Result (ControlFlow T β)) (d : β) : turn body (ok (done d)) = ok d := by simp [turn]
theorem push_nil {R : Type} (x : R) : alloc.vec.Vec.push (alloc.vec.Vec.new R) x = ok (vec [x]) := by
  obtain ⟨v, h, e⟩ := push_ok (alloc.vec.Vec.new R) x (by simp; scalar_tac)
  rw [h, ok.injEq]; exact (alloc.vec.Vec.eq_iff _ _).2 (by simpa using e)

/-- Runs the translated function on closed inputs. -/
syntax "run_it" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules | `(tactic| run_it [$more,*]) => `(tactic| simp [$more,*, verdict.verdict, verdict_loop0, verdict_loop1, verdict_loop2, verdict_loop3, verdict_loop0.body,
  verdict_loop1.body, verdict_loop2.body, verdict_loop3.body, planned, planned_loop, planned_loop.body, first_of, first_of_loop,
  first_of_loop.body, differs, differs_loop, differs_loop.body, nothing_asked, nothing_asked_loop, nothing_asked_loop.body, refuted, refuted_loop,
  refuted_loop.body, shown, shown_loop, shown_loop.body, meets, admits, admits_loop, admits_loop.body, within, holds, holds_loop, holds_loop.body,
  Coverage.includes, Coverage.is_empty, loop_eq, turn_cont, turn_done, next_eq, push_nil, slice_iter, deref_val, Slice.len, alloc.vec.Vec.is_empty,
  core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, plan, owed, record, theJob, zero_one, Ne.symm zero_one])

/-- One obligation of the example, and the records: a green of the copy, where the judge has red, refutes the statement. -/
theorem refutes_it {c : Coverage} {allowed : Hashes} {es : List Evidence} {h}
    (covers : ∀ e ∈ es, Covers e) (sorted : ∀ e ∈ es, Sorted e) (asks : ¬ Empty c)
    (green : verdict.verdict plan (slice [owed c allowed]) (slice (es.map record) h) (slice []) = ok (.Green ⟨plan.header.run, plan.header.tree⟩))
    (red : ∀ n : Names, ¬ Spec3.Judge.Green [obOf n (owed c allowed)] [jobOf n theJob] ((es.map record).map (recordOf n)) []) : ¬ IsTheJudge := by
  intro is
  obtain ⟨n⟩ := there_are_names
  have h' := h
  obtain ⟨v, e, col, -⟩ := is n (fun _ => 0) plan (slice [owed c allowed]) (slice (es.map record) h) (slice [])
    (by simp only [slice_val, plan, vec_val, List.length_nil, List.length_cons]; scalar_tac)
    (by simpa [record] using covers) (by simpa [record] using sorted) (by simpa [Asks, owed] using asks)
  rw [green, ok.injEq] at e; subst e
  have all : ∀ r ∈ (slice (es.map record) h).val, OfRun plan r := by simp [OfRun, record, plan]
  rw [ite_eq_left all] at col
  exact red n (by simpa [plan, slice_val] using (Spec3.Judge.judge_spec _ _ _ _).1 col.symm)
end translated
