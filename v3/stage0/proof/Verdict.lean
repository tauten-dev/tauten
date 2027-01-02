import Loops
/-! What the translated `verdict` answers, as a statement about lists. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace translated
open scoped Classical
set_option linter.unusedSimpArgs false
open core.slice.iter verdict hashes coverage

/-- The conditions of the Rust function, one for each loop. -/
structure Clean (plan : Plan) (owed : List Obligation) (rs : List ValidRecord) (errors : List RunError) : Prop where
  noError : errors = []
  ofRun : ∀ r ∈ rs, OfRun plan r
  concluded : ∀ p ∈ plan.jobs.val, ∃ f, rs.find? (fun r => job r = p.job) = some f ∧
    ¬ ∃ r ∈ rs, job r = p.job ∧ r.found.record ≠ f.found.record
  asked : ¬ ∀ o ∈ owed, ¬ o.minimum ≠ .Waived
  satisfied : ∀ o ∈ owed, (¬ ∃ r ∈ rs, (job r).claim = o.claim ∧ ∃ w, ev r = .Refuted w) ∧
    (o.minimum = .Waived ∨ o.minimum = .Structural ∨ ∃ r ∈ rs, (job r).claim = o.claim ∧ Meets (ev r) o.minimum)

noncomputable def ofConcluded (rs : List ValidRecord) (p : Planned) : Option Reason :=
  match rs.find? (fun r => job r = p.job) with
  | none => some (.NotConcluded p.job)
  | some f => if ∃ r ∈ rs, job r = p.job ∧ r.found.record ≠ f.found.record then some (.Conflict p.job) else none
noncomputable def ofOwed (rs : List ValidRecord) (o : Obligation) : Option Reason :=
  if ∃ r ∈ rs, (job r).claim = o.claim ∧ ∃ w, ev r = .Refuted w then some (.Refuted o.claim)
  else if o.minimum = .Waived ∨ o.minimum = .Structural ∨ ∃ r ∈ rs, (job r).claim = o.claim ∧ Meets (ev r) o.minimum then none
  else some (.NotShown o.claim)

/-- The reasons for red, loop by loop. -/
noncomputable def reasons (plan : Plan) (owed : List Obligation) (rs : List ValidRecord) (errors : List RunError) : List Reason :=
  errors.filterMap (fun e => some (.Error e)) ++ rs.filterMap (fun r => if OfRun plan r then none else some (.NotOfThisRun (job r))) ++
    plan.jobs.val.filterMap (ofConcluded rs) ++ (if ∀ o ∈ owed, ¬ o.minimum ≠ .Waived then [.NothingAskedFor] else []) ++
    owed.filterMap (ofOwed rs)

theorem ne_run (a b) : core.cmp.PartialEq.ne.trait_default run.RunId.Insts.CoreCmpPartialEqRunId a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]

section
variable (red : alloc.vec.Vec Reason)
theorem step1 (plan) (it it' : Iter ValidRecord) (x) (h : IteratorSliceIter.next it = ok (some x, it')) :
    verdict.verdict_loop1.body plan it red = pushed it' red ((if OfRun plan x then none else some (Reason.NotOfThisRun (job x)))) := by
  simp only [verdict_loop1.body, h, bind_ok, uncurry_apply_pair, ne_run, planned_eq, job_clone, OfRun, deref_val]
  by_cases h1 : x.by = plan.header.run
  · by_cases h2 : ∃ p ∈ plan.jobs.val, p.job = job x ∧ p.key = x.found.key <;> simp only [h1, h2, decide_eq_true_eq, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_true, or_false, false_or, true_or, reduceCtorEq, Bool.false_eq_true, bind_ok, bind_tc_ok, uncurry_apply_pair, pushed]
  · simp only [h1, decide_eq_true_eq, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_true, or_false, false_or, true_or, reduceCtorEq, Bool.false_eq_true, bind_ok, bind_tc_ok, uncurry_apply_pair, pushed]
theorem step2 (rs : Slice ValidRecord) (it it' : Iter Planned) (x) (h : IteratorSliceIter.next it = ok (some x, it')) :
    verdict.verdict_loop2.body rs it red = pushed it' red (ofConcluded rs.val x) := by
  simp only [verdict_loop2.body, h, bind_ok, uncurry_apply_pair, first_eq, differs_eq, job_clone, ofConcluded]
  generalize rs.val.find? (fun r => job r = x.job) = o
  cases o with
  | none => simp only [Option.map_none, pushed]
  | some f =>
    simp only [Option.map_some, decide_eq_true_eq]
    by_cases h : ∃ r ∈ rs.val, job r = x.job ∧ r.found.record ≠ f.found.record <;> simp only [h, ite_true, ite_false, pushed]
theorem step3 (rs : Slice ValidRecord) (it it' : Iter Obligation) (x) (h : IteratorSliceIter.next it = ok (some x, it')) :
    verdict.verdict_loop3.body rs it red = pushed it' red (ofOwed rs.val x) := by
  simp only [verdict_loop3.body, h, bind_ok, uncurry_apply_pair, refuted_eq, claim_clone, ofOwed]
  obtain ⟨c, m⟩ := x
  by_cases h1 : ∃ r ∈ rs.val, (job r).claim = c ∧ ∃ w, ev r = .Refuted w
  · simp only [h1, decide_eq_true_eq, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_true, or_false, false_or, true_or, reduceCtorEq, Bool.false_eq_true, bind_ok, bind_tc_ok, uncurry_apply_pair, pushed]
  cases m with
  | Need w bs al =>
    by_cases h2 : ∃ r ∈ rs.val, (job r).claim = c ∧ Meets (ev r) (.Need w bs al) <;> simp only [h1, shown_eq, h2, decide_eq_true_eq, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_true, or_false, false_or, true_or, reduceCtorEq, Bool.false_eq_true, bind_ok, bind_tc_ok, uncurry_apply_pair, pushed]
  | _ => simp only [h1, decide_eq_true_eq, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_true, or_false, false_or, true_or, reduceCtorEq, Bool.false_eq_true, bind_ok, bind_tc_ok, uncurry_apply_pair, pushed]
end

theorem verdict_answers (plan : Plan) (owed : Slice Obligation) (rs : Slice ValidRecord) (errors : Slice RunError)
    (len : errors.val.length + rs.val.length + plan.jobs.val.length + 1 + owed.val.length ≤ Usize.max) :
    ∃ v, verdict.verdict plan owed rs errors = ok v ∧ match v with
      | .Green g => g = ⟨plan.header.run, plan.header.tree⟩ ∧ reasons plan owed.val rs.val errors.val = []
      | .Red r => r.val = reasons plan owed.val rs.val errors.val ∧ r.val ≠ [] := by
  have fm {α β : Type} (l : List α) (g : α → Option β) := List.length_filterMap_le g l
  obtain ⟨red0, a0, b0⟩ := loop_push (fun (iter1, red1) => verdict.verdict_loop0.body iter1 red1) id (fun e => some (.Error e))
    (by intro it it' red h; simp [verdict_loop0.body, h]) (by intro it it' x red h; simp [verdict_loop0.body, h, pushed])
    errors 0 (alloc.vec.Vec.new Reason) (by simp)
  have l0 := fm errors.val (fun e => some (Reason.Error e))
  obtain ⟨red1, a1, b1⟩ := loop_push (fun (iter1, red1) => verdict.verdict_loop1.body plan iter1 red1) (fun r => (plan, r))
    (fun r => if OfRun plan r then none else some (.NotOfThisRun (job r)))
    (by intro it it' red h; simp [verdict_loop1.body, h])
    (fun it it' x red h => step1 red plan it it' x h)
    rs 0 red0 (by simp [b0]; simp at l0; omega)
  have l1 := fm rs.val (fun r => if OfRun plan r then none else some (Reason.NotOfThisRun (job r)))
  obtain ⟨red2, a2, b2⟩ := loop_push (fun (iter1, red1) => verdict.verdict_loop2.body rs iter1 red1) id (ofConcluded rs.val)
    (by intro it it' red h; simp [verdict_loop2.body, h])
    (fun it it' x red h => step2 red rs it it' x h)
    (alloc.vec.Vec.deref plan.jobs) 0 red1 (by simp [b1, b0, deref_val]; simp at l0; omega)
  have l2 := fm plan.jobs.val (ofConcluded rs.val)
  obtain ⟨red3, a3, b3⟩ : ∃ red3, (if (decide (∀ o ∈ owed.val, ¬ o.minimum ≠ .Waived)) = true then alloc.vec.Vec.push red2 Reason.NothingAskedFor else ok red2) = ok red3 ∧
      red3.val = red2.val ++ if ∀ o ∈ owed.val, ¬ o.minimum ≠ .Waived then [Reason.NothingAskedFor] else [] := by
    by_cases h : ∀ o ∈ owed.val, ¬ o.minimum ≠ .Waived
    · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
      exact push_ok red2 _ (by simp [b2, b1, b0, deref_val]; simp at l0; omega)
    · exact ⟨red2, by rw [ite_eq_right (by simpa using h)], by rw [ite_eq_right h, List.append_nil]⟩
  obtain ⟨red4, a4, b4⟩ := loop_push (fun (iter1, red1) => verdict.verdict_loop3.body rs iter1 red1) id (ofOwed rs.val)
    (by intro it it' red h; simp [verdict_loop3.body, h])
    (fun it it' x red h => step3 red rs it it' x h)
    owed 0 red3 (by
      have : (if ∀ o ∈ owed.val, ¬ o.minimum ≠ .Waived then [Reason.NothingAskedFor] else []).length ≤ 1 := by split <;> simp
      simp [b3, b2, b1, b0, deref_val] at this ⊢; simp at l0; omega)
  have run : verdict.verdict plan owed rs errors = (do
      let b1 ← alloc.vec.Vec.is_empty red4
      if b1 then ok (Verdict.Green { run := plan.header.run, tree := plan.header.tree }) else ok (Verdict.Red red4)) := by
    simp only [verdict.verdict, slice_iter, verdict_loop0, verdict_loop1, verdict_loop2, verdict_loop3, a0, a1, bind_ok, uncurry_apply_pair,
      nothing_eq, id]
    simp only [id] at a2 a4
    rw [a2, bind_ok, a3, bind_ok, a4, bind_ok]
  have all : red4.val = reasons plan owed.val rs.val errors.val := by
    rw [b4, b3, b2, b1, b0]; simp only [reasons, List.drop_zero, deref_val]; rfl
  rw [run]
  by_cases h : red4.val = []
  · exact ⟨.Green ⟨plan.header.run, plan.header.tree⟩, by simp [alloc.vec.Vec.is_empty, h], rfl, all ▸ h⟩
  · exact ⟨.Red red4, by simp [alloc.vec.Vec.is_empty, h], all, h⟩

/-- No reason, and the conditions hold, are the same. -/
theorem reasons_nil {plan : Plan} {owed : List Obligation} {rs : List ValidRecord} {errors : List RunError} :
    reasons plan owed rs errors = [] ↔ Clean plan owed rs errors := by
  simp only [reasons, List.append_eq_nil_iff, List.filterMap_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    refine ⟨List.eq_nil_iff_forall_not_mem.2 fun e he => by simpa using h0 e he, fun r hr => ?_, fun p hp => ?_, fun h => ?_, fun o ho => ?_⟩
    · by_contra n; simpa [n] using h1 r hr
    · have := h2 p hp
      unfold ofConcluded at this
      split at this
      · cases this
      · rename_i f hf; exact ⟨f, hf, by by_contra n; simp [n] at this⟩
    · rw [ite_eq_left h] at h3; cases h3
    · have := h4 o ho
      unfold ofOwed at this
      split at this
      · cases this
      · rename_i n; exact ⟨n, by by_contra n; rw [ite_eq_right n] at this; cases this⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨⟨⟨⟨by simp [h0], fun r hr => ite_eq_left (h1 r hr)⟩, fun p hp => ?_⟩, ite_eq_right h3⟩, fun o ho => ?_⟩
    · obtain ⟨f, hf, n⟩ := h2 p hp
      unfold ofConcluded; rw [hf]; exact ite_eq_right n
    · obtain ⟨n, s⟩ := h4 o ho
      unfold ofOwed; rw [ite_eq_right n, ite_eq_left s]
theorem record_ext : ∀ {a b : Record}, a.job = b.job → a.evidence = b.evidence → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
end translated
