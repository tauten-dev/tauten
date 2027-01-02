import Abstract
import Search
import Example
import Names
/-! A run of the translated functions on closed inputs, loop by loop, and the definition on the same ones: for the colours that are
reached, and for the wrong copies. Nothing here depends on the body of a translated function but by `run_it`. -/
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
theorem push_one {R : Type} (x y : R) : alloc.vec.Vec.push (vec [x]) y = ok (vec [x, y]) := by
  obtain ⟨v, h, e⟩ := push_ok (vec [x]) y (by simp; scalar_tac)
  rw [h, ok.injEq]; exact (alloc.vec.Vec.eq_iff _ _).2 (by simpa using e)

/-- Runs translated functions on closed inputs. -/
syntax "run_it" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules | `(tactic| run_it [$more,*]) => `(tactic| simp [$more,*, verdict.verdict, verdict_loop0, verdict_loop1, verdict_loop2, verdict_loop3, verdict_loop0.body,
  verdict_loop1.body, verdict_loop2.body, verdict_loop3.body, admit, admit_loop, admit_loop.body, validate, planned_job, planned_job_loop,
  planned_job_loop.body, lasting, lasting_loop, lasting_loop.body, owes, owes_loop, owes_loop.body, first_of, first_of_loop,
  first_of_loop.body, differs, differs_loop, differs_loop.body, nothing_asked, nothing_asked_loop, nothing_asked_loop.body, refuted, refuted_loop,
  refuted_loop.body, shown, shown_loop, shown_loop.body, meets, admits, admits_loop, admits_loop.body, within, holds, holds_loop, holds_loop.body,
  Coverage.includes, Coverage.checked, is_empty, Hashes.checked, rising, rising_loop, rising_loop.body, Plan.checked, distinct, distinct_loop,
  distinct_loop.body, twice, twice_loop, twice_loop.body, unchecked, unchecked_loop, unchecked_loop.body, owes_nothing, owes_nothing_loop,
  owes_nothing_loop.body, core.result.Result.is_ok, run.RunId.drawn,
  loop_eq, turn_cont, turn_done, next_eq, push_nil, push_one, slice_iter, deref_val, Slice.len, core.slice.Slice.is_empty, alloc.vec.Vec.is_empty,
  core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, plan, file, byKernel, header, wide, narrow, theJob, claim, zero_one, Ne.symm zero_one, two_runs])
/-- The definition on the same inputs. -/
syntax "judge_it" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules | `(tactic| judge_it [$more,*]) => `(tactic| simp [$more,*, Spec3.Judge.Run.judge, Spec3.Judge.judge, Spec3.Judge.Run.admit, Spec3.Judge.Run.valid,
  Spec3.Judge.evLe, Spec3.Judge.covLe, Spec3.Judge.FSet.sub, Spec3.Judge.Grant.ev, Spec3.Judge.agree, Spec3.Judge.concluded, Spec3.Judge.meets,
  Spec3.Judge.unchecked, Spec3.Ratchet.lasting, runOf, foundOf, recordOf, obOf, jobOf, purpose, minimum, evidence, grantOf, cov, points, fset, base, colour,
  Spec3.Judge.Base.rule, Spec3.Judge.Base.sampler, Spec3.Judge.Base.kernel, plan, file, byKernel, header, wide, narrow, theJob, claim,
  (Names.hash_inj _).eq_iff, (Names.run_inj _).eq_iff, (Names.claim_inj _).eq_iff, (Names.point_inj _).eq_iff, zero_one, Ne.symm zero_one, two_runs])

/-! What the examples are made of came from the constructors, also those of a wrong copy. -/
theorem made_nil : MadeSet (vec []) := ⟨vec [], by run_it [vec_val]⟩
theorem made_one (x) : MadeSet (vec [x]) := ⟨vec [x], by run_it [vec_val]⟩
theorem made_all : MadeCover .All := ⟨.All, by simp, by run_it [vec_val]⟩
theorem made_kernel {a} (h : MadeSet a) : MadeEvidence (byKernel a) := by rintro _ _ _ ⟨⟩; exact ⟨made_all, h⟩
theorem made_refuted (w) : MadeEvidence (.Refuted w) := by rintro _ _ _ ⟨⟩
theorem made_need {bases a} (h : MadeSet a) : MadeMinimum (.Need .All bases a) := by rintro _ _ _ ⟨⟩; exact ⟨made_all, h⟩
theorem made_wide (p) : MadePlan (plan wide p) := ⟨header, false, vec [⟨theJob p, zero, wide⟩], by simpa [wide] using ⟨made_all, made_nil⟩, by run_it [vec_val]⟩
theorem made_narrow : MadePlan (plan narrow) := ⟨header, false, vec [⟨theJob .Show, zero, narrow⟩],
  by simpa [narrow] using ⟨⟨.Sampled 1#u64 zero 0#u64, by simp, by run_it [vec_val]⟩, made_one zero⟩, by run_it [vec_val]⟩
theorem fits {T : Type} {l : List T} (h : l.length ≤ 2) : InMemory l := by
  have : 32 ≤ Usize.max := by scalar_tac
  unfold InMemory; omega
theorem built {p o} {fs : List Found} (ho : MadeMinimum o.minimum) (hf : ∀ f ∈ fs, MadeEvidence f.record.evidence) : Built (plan wide p) [o] fs [] :=
  ⟨made_wide p, by simpa using ho, hf, fits (by simp), fits (by simp [plan]), fits (by simp)⟩
/-- The function of a claim, which `UncheckedIsExact` asks for. -/
theorem there_is_an_about (n : Names) : ∃ about : ℕ → ℕ, ∀ c, about (n.claim c) = n.hash c.subject :=
  ⟨fun x => n.hash (@Function.invFun _ _ ⟨claim zero⟩ n.claim x).subject, fun c =>
    congrArg (fun c : ClaimId => n.hash c.subject) (@Function.leftInverse_invFun _ _ ⟨claim zero⟩ _ n.claim_inj c)⟩
/-- A copy of `validate` that lets a record through which the definition refuses. -/
theorem lets_through {f : Found} (made : MadeEvidence f.record.evidence) (through : validate (plan narrow) f = ok (.Ok ()))
    (not : ∀ n : Names, ¬ (runOf n (plan narrow)).valid (foundOf n f) = true) : ¬ Everything := fun h => by
  obtain ⟨n⟩ := there_are_names
  obtain ⟨r, e, i, -⟩ := h.validate n _ f made_narrow made
  rw [through, ok.injEq] at e; exact not n (i.1 e.symm)
end translated
