import Validate
/-! What the translated `verdict` answers, as a statement about lists. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace translated
open scoped Classical
set_option linter.unusedSimpArgs false
open core.slice.iter verdict hashes coverage

/-- The conditions of the Rust function, one for each loop. -/
structure Clean (plan : Plan) (owed : List Obligation) (rs : List Record) (errors : List RunError) : Prop where
  noError : errors = []
  jobsOwed : ∀ p ∈ plan.jobs.val, ∃ o ∈ owed, o.claim = p.job.claim
  concluded : ∀ p ∈ plan.jobs.val, ∃ f, rs.find? (fun r => r.job = p.job) = some f ∧
    ¬ ∃ r ∈ rs, r.job = p.job ∧ r ≠ f
  asked : ¬ ∀ o ∈ owed, ¬ o.minimum ≠ .Waived
  satisfied : ∀ o ∈ owed, (¬ ∃ r ∈ rs, r.job.claim = o.claim ∧ ∃ w, r.evidence = .Refuted w) ∧
    (o.minimum = .Waived ∨ o.minimum = .Structural ∨ ∃ r ∈ rs, r.job.claim = o.claim ∧ Meets r.evidence o.minimum)

noncomputable def ofPlanned (owed : List Obligation) (p : Planned) : Option Reason :=
  if ∃ o ∈ owed, o.claim = p.job.claim then none else some (.NotOwed p.job)
noncomputable def ofConcluded (rs : List Record) (p : Planned) : Option Reason :=
  match rs.find? (fun r => r.job = p.job) with
  | none => some (.NotConcluded p.job)
  | some f => if ∃ r ∈ rs, r.job = p.job ∧ r ≠ f then some (.Conflict p.job) else none
noncomputable def ofOwed (rs : List Record) (o : Obligation) : Option Reason :=
  if ∃ r ∈ rs, r.job.claim = o.claim ∧ ∃ w, r.evidence = .Refuted w then some (.Refuted o.claim)
  else if o.minimum = .Waived ∨ o.minimum = .Structural ∨ ∃ r ∈ rs, r.job.claim = o.claim ∧ Meets r.evidence o.minimum then none
  else some (.NotShown o.claim)

/-- The reasons for red, loop by loop. -/
noncomputable def reasons (plan : Plan) (owed : List Obligation) (rs : List Record) (errors : List RunError) : List Reason :=
  errors.filterMap (fun e => some (.Error e)) ++ plan.jobs.val.filterMap (ofPlanned owed) ++
    plan.jobs.val.filterMap (ofConcluded rs) ++ (if ∀ o ∈ owed, ¬ o.minimum ≠ .Waived then [.NothingAskedFor] else []) ++
    owed.filterMap (ofOwed rs)

section
variable (red : alloc.vec.Vec Reason)
theorem step1 (owed : Slice Obligation) (it it' : Iter Planned) (x) (h : IteratorSliceIter.next it = ok (some x, it')) :
    verdict.verdict_loop1.body owed it red = pushed it' red (ofPlanned owed.val x) := by
  simp only [verdict_loop1.body, h, bind_ok, uncurry_apply_pair, owes_eq, job_clone, ofPlanned, decide_eq_true_eq]
  by_cases h : ∃ o ∈ owed.val, o.claim = x.job.claim <;> simp only [h, ite_true, ite_false, pushed]
theorem step2 (rs : Slice Record) (it it' : Iter Planned) (x) (h : IteratorSliceIter.next it = ok (some x, it')) :
    verdict.verdict_loop2.body rs it red = pushed it' red (ofConcluded rs.val x) := by
  simp only [verdict_loop2.body, h, bind_ok, uncurry_apply_pair, first_eq, differs_eq, job_clone, ofConcluded]
  generalize rs.val.find? (fun r => r.job = x.job) = o
  cases o with
  | none => simp only [Option.map_none, pushed]
  | some f =>
    simp only [Option.map_some, decide_eq_true_eq]
    by_cases h : ∃ r ∈ rs.val, r.job = x.job ∧ r ≠ f <;> simp only [h, ite_true, ite_false, pushed]
theorem step3 (rs : Slice Record) (it it' : Iter Obligation) (x) (h : IteratorSliceIter.next it = ok (some x, it')) :
    verdict.verdict_loop3.body rs it red = pushed it' red (ofOwed rs.val x) := by
  simp only [verdict_loop3.body, h, bind_ok, uncurry_apply_pair, refuted_eq, claim_clone, ofOwed]
  obtain ⟨c, m⟩ := x
  by_cases h1 : ∃ r ∈ rs.val, r.job.claim = c ∧ ∃ w, r.evidence = .Refuted w
  · simp only [h1, decide_eq_true_eq, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_true, or_false, false_or, true_or, reduceCtorEq, Bool.false_eq_true, bind_ok, bind_tc_ok, uncurry_apply_pair, pushed]
  cases m with
  | Need w bs al =>
    by_cases h2 : ∃ r ∈ rs.val, r.job.claim = c ∧ Meets r.evidence (.Need w bs al) <;> simp only [h1, shown_eq, h2, decide_eq_true_eq, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_true, or_false, false_or, true_or, reduceCtorEq, Bool.false_eq_true, bind_ok, bind_tc_ok, uncurry_apply_pair, pushed]
  | _ => simp only [h1, decide_eq_true_eq, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, or_true, or_false, false_or, true_or, reduceCtorEq, Bool.false_eq_true, bind_ok, bind_tc_ok, uncurry_apply_pair, pushed]
end

theorem verdict_answers (plan : Plan) (owed : Slice Obligation) (found : Slice Found) (errors : Slice RunError)
    (fit : InMemory errors.val ∧ InMemory plan.jobs.val ∧ InMemory owed.val) :
    ∃ v, verdict.verdict plan owed found errors = ok v ∧ match v with
      | .Green g => g.run = plan.header.run ∧ g.tree = plan.header.tree ∧ g.lasting.val = lastingOf (admittedOf plan found.val) ∧
          reasons plan owed.val (admittedOf plan found.val) errors.val = []
      | .Red r => r.val = reasons plan owed.val (admittedOf plan found.val) errors.val ∧ r.val ≠ [] := by
  have len : errors.val.length + plan.jobs.val.length + plan.jobs.val.length + 1 + owed.val.length ≤ Usize.max := by
    have : 16 ≤ Usize.max := by scalar_tac
    unfold InMemory at fit; omega
  have fm {α β : Type} (l : List α) (g : α → Option β) := List.length_filterMap_le g l
  obtain ⟨rs, ar, br⟩ := admit_eq plan found
  rw [← br, ← deref_val rs]
  generalize deref : alloc.vec.Vec.deref rs = records
  obtain ⟨red0, a0, b0⟩ := loop_push (fun (iter1, red1) => verdict.verdict_loop0.body iter1 red1) id (fun e => some (.Error e))
    (by intro it it' red h; simp [verdict_loop0.body, h]) (by intro it it' x red h; simp [verdict_loop0.body, h, pushed])
    errors 0 (alloc.vec.Vec.new Reason) (by simp)
  have l0 := fm errors.val (fun e => some (Reason.Error e))
  obtain ⟨red1, a1, b1⟩ := loop_push (fun (iter1, red1) => verdict.verdict_loop1.body owed iter1 red1) id (ofPlanned owed.val)
    (by intro it it' red h; simp [verdict_loop1.body, h])
    (fun it it' x red h => step1 red owed it it' x h)
    (alloc.vec.Vec.deref plan.jobs) 0 red0 (by simp [b0, deref_val]; simp at l0; omega)
  have l1 := fm plan.jobs.val (ofPlanned owed.val)
  obtain ⟨red2, a2, b2⟩ := loop_push (fun (iter1, red1) => verdict.verdict_loop2.body records iter1 red1) id (ofConcluded records.val)
    (by intro it it' red h; simp [verdict_loop2.body, h])
    (fun it it' x red h => step2 red records it it' x h)
    (alloc.vec.Vec.deref plan.jobs) 0 red1 (by simp [b1, b0, deref_val]; simp at l0; omega)
  have l2 := fm plan.jobs.val (ofConcluded records.val)
  obtain ⟨red3, a3, b3⟩ : ∃ red3, (if (decide (∀ o ∈ owed.val, ¬ o.minimum ≠ .Waived)) = true then alloc.vec.Vec.push red2 Reason.NothingAskedFor else ok red2) = ok red3 ∧
      red3.val = red2.val ++ if ∀ o ∈ owed.val, ¬ o.minimum ≠ .Waived then [Reason.NothingAskedFor] else [] := by
    by_cases h : ∀ o ∈ owed.val, ¬ o.minimum ≠ .Waived
    · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
      exact push_ok red2 _ (by simp [b2, b1, b0, deref_val]; simp at l0; omega)
    · exact ⟨red2, by rw [ite_eq_right (by simpa using h)], by rw [ite_eq_right h, List.append_nil]⟩
  obtain ⟨red4, a4, b4⟩ := loop_push (fun (iter1, red1) => verdict.verdict_loop3.body records iter1 red1) id (ofOwed records.val)
    (by intro it it' red h; simp [verdict_loop3.body, h])
    (fun it it' x red h => step3 red records it it' x h)
    owed 0 red3 (by
      have : (if ∀ o ∈ owed.val, ¬ o.minimum ≠ .Waived then [Reason.NothingAskedFor] else []).length ≤ 1 := by split <;> simp
      simp [b3, b2, b1, b0, deref_val] at this ⊢; simp at l0; omega)
  obtain ⟨last, al, bl⟩ := lasting_eq records
  have run : verdict.verdict plan owed found errors = (do
      let b1 ← alloc.vec.Vec.is_empty red4
      if b1 then ok (Verdict.Green { run := plan.header.run, tree := plan.header.tree, lasting := last }) else ok (Verdict.Red red4)) := by
    simp only [id] at a0 a1 a2 a4
    simp only [verdict.verdict, ar, deref, slice_iter, verdict_loop0, verdict_loop1, verdict_loop2, verdict_loop3, bind_ok, nothing_eq, al]
    rw [a0, bind_ok, a1, bind_ok, a2, bind_ok, a3, bind_ok, a4, bind_ok]
  have all : red4.val = reasons plan owed.val records.val errors.val := by
    rw [b4, b3, b2, b1, b0]; simp only [reasons, List.drop_zero, deref_val]; rfl
  rw [run]
  by_cases h : red4.val = []
  · exact ⟨.Green ⟨plan.header.run, plan.header.tree, last⟩, by simp [alloc.vec.Vec.is_empty, h], rfl, rfl, bl, all ▸ h⟩
  · exact ⟨.Red red4, by simp [alloc.vec.Vec.is_empty, h], all, h⟩

/-- No reason, and the conditions hold, are the same. -/
theorem reasons_nil {plan : Plan} {owed : List Obligation} {rs : List Record} {errors : List RunError} :
    reasons plan owed rs errors = [] ↔ Clean plan owed rs errors := by
  simp only [reasons, List.append_eq_nil_iff, List.filterMap_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    refine ⟨List.eq_nil_iff_forall_not_mem.2 fun e he => by simpa using h0 e he, fun r hr => ?_, fun p hp => ?_, fun h => ?_, fun o ho => ?_⟩
    · by_contra n; simpa [ofPlanned, n] using h1 r hr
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
    refine ⟨⟨⟨⟨by simp [h0], fun p hp => by simp [ofPlanned, h1 p hp]⟩, fun p hp => ?_⟩, ite_eq_right h3⟩, fun o ho => ?_⟩
    · obtain ⟨f, hf, n⟩ := h2 p hp
      unfold ofConcluded; rw [hf]; exact ite_eq_right n
    · obtain ⟨n, s⟩ := h4 o ho
      unfold ofOwed; rw [ite_eq_right n, ite_eq_left s]
theorem record_ext : ∀ {a b : Record}, a.job = b.job → a.evidence = b.evidence → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
end translated
