import Verdict
/-! The reasons for red are exactly those that are true of the inputs. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict

theorem find_job {rs : List ValidRecord} {j : Job} {f} (h : rs.find? (fun r => job r = j) = some f) : f ∈ rs ∧ job f = j :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
/-- A record that differs from the first one of its job, and two of them that differ, are the same. -/
theorem conflict_iff {rs : List ValidRecord} {j : Job} {f} (h : rs.find? (fun r => job r = j) = some f) :
    (∃ r ∈ rs, job r = j ∧ r.found.record ≠ f.found.record) ↔ ∃ r ∈ rs, ∃ r' ∈ rs, job r = j ∧ job r' = j ∧ ev r ≠ ev r' := by
  obtain ⟨mf, jf⟩ := find_job h
  have same : ∀ r, job r = j → (r.found.record = f.found.record ↔ ev r = ev f) := by
    intro r e
    have e : r.found.record.job = f.found.record.job := e.trans jf.symm
    exact ⟨fun h => congrArg Record.evidence h, fun h => record_ext e h⟩
  constructor
  · rintro ⟨r, hr, e, n⟩; exact ⟨r, hr, f, mf, e, jf, fun h => n ((same r e).2 h)⟩
  · rintro ⟨r, hr, r', hr', e, e', n⟩
    by_cases h : ev r = ev f
    · exact ⟨r', hr', e', fun h' => n (h.trans ((same r' e').1 h').symm)⟩
    · exact ⟨r, hr, e, fun h' => h ((same r e).1 h')⟩
theorem concluded_says {rs : List ValidRecord} {p : Planned} {x} : ofConcluded rs p = some x ↔
    (x = .NotConcluded p.job ∧ ∀ r ∈ rs, job r ≠ p.job) ∨
    (x = .Conflict p.job ∧ ∃ r ∈ rs, ∃ r' ∈ rs, job r = p.job ∧ job r' = p.job ∧ ev r ≠ ev r') := by
  unfold ofConcluded
  cases h : rs.find? (fun r => job r = p.job) with
  | none =>
    have h : ∀ r ∈ rs, job r ≠ p.job := by simpa using h
    have : ¬ ∃ r ∈ rs, ∃ r' ∈ rs, job r = p.job ∧ job r' = p.job ∧ ev r ≠ ev r' := fun ⟨r, hr, _, _, e, _⟩ => h r hr e
    simp only [this, and_false, or_false, Option.some.injEq]; exact ⟨fun e => ⟨e.symm, h⟩, fun e => e.1.symm⟩
  | some f =>
    have some : ¬ ∀ r ∈ rs, job r ≠ p.job := fun n => n f (find_job h).1 (find_job h).2
    simp only [conflict_iff h, some, and_false, false_or]
    split
    · rename_i c; simp only [c, and_true, Option.some.injEq]; exact eq_comm
    · rename_i c; simp only [c, and_false, reduceCtorEq]
theorem owed_says {rs : List ValidRecord} {o : Obligation} {x} : ofOwed rs o = some x ↔
    (x = .Refuted o.claim ∧ ∃ r ∈ rs, (job r).claim = o.claim ∧ ∃ w, ev r = .Refuted w) ∨
    (x = .NotShown o.claim ∧ (∀ r ∈ rs, (job r).claim = o.claim → ∀ w, ev r ≠ .Refuted w) ∧ o.minimum ≠ .Waived ∧ o.minimum ≠ .Structural ∧
      ∀ r ∈ rs, (job r).claim = o.claim → ¬ Meets (ev r) o.minimum) := by
  unfold ofOwed
  by_cases h : ∃ r ∈ rs, (job r).claim = o.claim ∧ ∃ w, ev r = .Refuted w
  · have : ¬ ∀ r ∈ rs, (job r).claim = o.claim → ∀ w, ev r ≠ .Refuted w := fun n => by obtain ⟨r, hr, e, w, h⟩ := h; exact n r hr e w h
    simp only [h, this, ite_true, and_true, false_and, and_false, or_false, Option.some.injEq]; exact eq_comm
  · have : ∀ r ∈ rs, (job r).claim = o.claim → ∀ w, ev r ≠ .Refuted w := fun r hr e w h' => h ⟨r, hr, e, w, h'⟩
    rw [ite_eq_right h]
    split
    · rename_i s
      simp only [h, and_false, false_or, reduceCtorEq, false_iff]
      rintro ⟨-, -, a, b, c⟩; rcases s with s | s | ⟨r, hr, e, s⟩
      exacts [a s, b s, c r hr e s]
    · rename_i s; push Not at s
      simp only [h, and_false, false_or, Option.some.injEq]; exact ⟨fun e => ⟨e.symm, this, s⟩, fun e => e.1.symm⟩

theorem mem_reasons {plan : Plan} {owed : List Obligation} {rs : List ValidRecord} {errors : List RunError} {x : Reason} :
    x ∈ reasons plan owed rs errors ↔ Says plan owed rs errors x := by
  have run : ∀ r, (if OfRun plan r then none else some (Reason.NotOfThisRun (job r))) = some x ↔ ¬ OfRun plan r ∧ .NotOfThisRun (job r) = x := by
    intro r; split <;> simp_all
  have asked : x ∈ (if ∀ o ∈ owed, ¬ o.minimum ≠ .Waived then [Reason.NothingAskedFor] else []) ↔
      x = .NothingAskedFor ∧ ∀ o ∈ owed, o.minimum = .Waived := by
    split <;> simp_all
  simp only [reasons, List.mem_append, List.mem_filterMap, run, asked, concluded_says, owed_says]
  cases x <;> simp only [Says, reduceCtorEq, Option.some.injEq, Reason.Error.injEq, Reason.NotOfThisRun.injEq, Reason.NotConcluded.injEq,
    Reason.Conflict.injEq, Reason.Refuted.injEq, Reason.NotShown.injEq, false_and, and_false, exists_false, or_false, false_or, true_and, exists_eq_right]
  all_goals grind

theorem verdict_says_why : TheReasons := by
  intro plan owed rs errors len red h
  obtain ⟨v, h', a⟩ := verdict_answers plan owed rs errors len
  rw [h, ok.injEq] at h'; subst h'
  exact ⟨a.2, fun x => a.1 ▸ mem_reasons⟩
#print axioms verdict_says_why
end translated
