import Search
import Statement
/-! The helper functions of `verdict`, as statements about lists. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace translated
open scoped Classical
open core.slice.iter
open verdict hashes coverage
theorem no (d : Decidable False) : @decide False d = false := by cases d <;> simp_all
theorem yes {p : Prop} (d : Decidable p) (h : p) : @decide p d = true := by cases d <;> simp_all
theorem holds_eq (l : Slice Hash256) (x) : holds l x = ok (decide (x ∈ l.val)) := by
  simp only [holds, slice_iter, holds_loop]; rw [bind_ok]
  rw [loop_search _ (fun y => if y = x then some true else none) false]
  · exact congrArg ok ((first_true _ _).trans (by simp))
  · intro it it' h; simp [holds_loop.body, h]
  · intro it it' y h; simp only [holds_loop.body, h, bind_ok, hash_eq, decide_eq_true_eq]; grind
theorem admits_eq (l : Slice Base) (x) : admits l x = ok (decide (x ∈ l.val)) := by
  simp only [admits, slice_iter, admits_loop]; rw [bind_ok]
  rw [loop_search _ (fun y => if y = x then some true else none) false]
  · exact congrArg ok ((first_true _ _).trans (by simp))
  · intro it it' h; simp [admits_loop.body, h]
  · intro it it' y h; simp only [admits_loop.body, h, bind_ok, base_eq, decide_eq_true_eq]; grind
theorem within_eq (a b : Slice Hash256) : within a b = ok (decide (a.val ⊆ b.val)) := by
  simp only [within, slice_iter, within_loop]; rw [bind_ok]
  rw [loop_search _ (fun x => if x ∉ b.val then some false else none) true]
  · exact congrArg ok ((first_false _ _).trans (by simp [List.subset_def]))
  · intro it it' h; simp [within_loop.body, h]
  · intro it it' x h; simp only [within_loop.body, h, bind_ok, holds_eq, decide_eq_true_eq]; grind
theorem is_empty_eq (c) : is_empty c = ok (decide (Empty c)) := by
  cases c <;> simp [is_empty, Empty, UScalar.eq_equiv, core.slice.Slice.is_empty, deref_val] <;> first | exact no _ | grind
theorem includes_eq (a b) : Coverage.includes a b = ok (decide (Includes a b)) := by
  simp only [Coverage.includes]
  cases a <;> cases b <;> simp [Includes, within_eq, deref_val]
  all_goals first | exact no _ | exact yes _ trivial | exact (yes _ trivial).symm | grind | (split <;> simp_all)
theorem meets_eq (e m) : meets e m = ok (decide (Meets e m)) := by
  cases e <;> cases m <;> simp only [meets, list_val, includes_eq, bind_ok, Meets]
  case Held.Need =>
    simp only [admits_eq, within_eq, deref_val]
    rename_i c b _ w bs _
    by_cases h : Includes c w <;> by_cases h' : b ∈ bs.val <;> simp [h, h']
  all_goals exact congrArg ok (no _).symm

theorem ne_hash (a b) : core.cmp.PartialEq.ne.trait_default Hash256.Insts.CoreCmpPartialEqHash256 a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
theorem ne_base (a b) : core.cmp.PartialEq.ne.trait_default Base.Insts.CoreCmpPartialEqBase a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
theorem ne_run (a b) : core.cmp.PartialEq.ne.trait_default run.RunId.Insts.CoreCmpPartialEqRunId a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
theorem planned_job_eq (jobs : Slice Planned) (j) : planned_job jobs j = ok (jobs.val.find? fun p => p.job = j) := by
  simp only [planned_job, slice_iter, planned_job_loop]; rw [bind_ok]
  rw [loop_search _ (fun p => if p.job = j then some (some p) else none) none]
  · congr 1
    simp only [List.drop_zero]
    induction jobs.val with
    | nil => rfl
    | cons x l ih => by_cases h : x.job = j <;> simp [h] <;> simpa using ih
  · intro it it' h; simp [planned_job_loop.body, h]
  · intro it it' x h; simp only [planned_job_loop.body, h, bind_ok, job_eq, decide_eq_true_eq]; grind
theorem owes_eq (os : Slice Obligation) (c) : owes os c = ok (decide (∃ o ∈ os.val, o.claim = c)) := by
  simp only [owes, slice_iter, owes_loop]; rw [bind_ok]
  rw [loop_search _ (fun o => if o.claim = c then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [owes_loop.body, h]
  · intro it it' x h; simp only [owes_loop.body, h, bind_ok, claim_eq, decide_eq_true_eq]; grind
theorem owes_nothing_eq (f) (os : Slice Obligation) :
    owes_nothing f os = ok (decide (∀ o ∈ os.val, ¬ (o.claim.subject = f ∧ o.minimum ≠ .Waived))) := by
  simp only [owes_nothing, slice_iter, owes_nothing_loop]; rw [bind_ok]
  rw [loop_search _ (fun o => if o.claim.subject = f ∧ o.minimum ≠ .Waived then some false else none) true]
  · exact congrArg ok (first_false _ _)
  · intro it it' h; simp [owes_nothing_loop.body, h]
  · intro it it' x h
    simp [owes_nothing_loop.body, h, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
    grind
theorem twice_loop_eq (s : Slice Planned) (j) : ∀ n i once, s.val.length - i = n →
    twice_loop ⟨s, i⟩ j once = ok (decide (2 ≤ (if once then 1 else 0) + ((s.val.drop i).map (·.job)).count j)) := by
  intro n
  induction n with
  | zero =>
    intro i once h
    have h : s.val.length ≤ i := by omega
    rw [twice_loop, loop]; cases once <;> simp [twice_loop.body, next_none s i h, List.drop_eq_nil_of_le h]
  | succ n ih =>
    intro i once h
    have h : i < s.val.length := by omega
    have next := fun o => ih (i + 1) o (by omega)
    simp only [twice_loop] at next
    have body : twice_loop.body j ⟨s, i⟩ once = ok (if s.val[i].job = j then if once then done true else cont (⟨s, i + 1⟩, true) else cont (⟨s, i + 1⟩, once)) := by
      by_cases e : s.val[i].job = j <;> cases once <;> simp [twice_loop.body, next_some s i h, e]
    rw [twice_loop, loop, List.drop_eq_getElem_cons h]
    by_cases e : s.val[i].job = j <;> cases once <;>
      simp only [body, e, bind_ok, ite_true, ite_false, Bool.false_eq_true, next, List.map_cons, ok.injEq, decide_eq_decide] <;>
      simp only [List.count_cons, e, beq_self_eq_true, beq_iff_eq, ite_true, ite_false] <;> first | omega | (simp; omega)
theorem distinct_eq (l : Slice Planned) : distinct l = ok (decide (l.val.map (·.job)).Nodup) := by
  have t : ∀ j, twice l j = ok (decide (2 ≤ (l.val.map (·.job)).count j)) := fun j => by
    simp only [twice, slice_iter, bind_ok]; rw [twice_loop_eq l j _ 0 false rfl]; simp
  simp only [distinct, slice_iter, distinct_loop]; rw [bind_ok]
  rw [loop_search _ (fun p => if 2 ≤ (l.val.map (·.job)).count p.job then some false else none) true]
  · refine congrArg ok ((first_false _ _).trans (decide_eq_decide.2 ?_))
    rw [List.nodup_iff_count_le_one]
    refine ⟨fun h j => ?_, fun h p _ => by have := h p.job; omega⟩
    by_cases m : j ∈ l.val.map (·.job)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 m; have := h p (by simpa using hp); omega
    · rw [List.count_eq_zero_of_not_mem m]; omega
  · intro it it' h; simp [distinct_loop.body, h]
  · intro it it' x h; simp only [distinct_loop.body, h, bind_ok, t, decide_eq_true_eq]; grind
theorem first_eq (rs : Slice Record) (j) :
    first_of rs j = ok (rs.val.find? fun r => r.job = j) := by
  simp only [first_of, slice_iter, first_of_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if r.job = j then some (some r) else none) none]
  · congr 1
    simp only [List.drop_zero]
    induction rs.val with
    | nil => rfl
    | cons x l ih => by_cases h : x.job = j <;> simp [h] <;> simpa using ih
  · intro it it' h; simp [first_of_loop.body, h]
  · intro it it' x h; simp only [first_of_loop.body, h, bind_ok, job_eq, decide_eq_true_eq]; grind
theorem differs_eq (rs : Slice Record) (j f) :
    differs rs j f = ok (decide (∃ r ∈ rs.val, r.job = j ∧ r ≠ f)) := by
  simp only [differs, slice_iter, differs_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if r.job = j ∧ r ≠ f then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [differs_loop.body, h]
  · intro it it' x h
    simp [differs_loop.body, h, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
    grind
theorem nothing_eq (os : Slice Obligation) :
    nothing_asked os = ok (decide (∀ o ∈ os.val, ¬ o.minimum ≠ .Waived)) := by
  simp only [nothing_asked, slice_iter, nothing_asked_loop]; rw [bind_ok]
  rw [loop_search _ (fun o => if o.minimum ≠ .Waived then some false else none) true]
  · exact congrArg ok (first_false _ _)
  · intro it it' h; simp [nothing_asked_loop.body, h]
  · intro it it' x h
    simp [nothing_asked_loop.body, h, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
    grind
theorem refuted_eq (rs : Slice Record) (c) :
    refuted rs c = ok (decide (∃ r ∈ rs.val, r.job.claim = c ∧ ∃ w, r.evidence = .Refuted w)) := by
  simp only [refuted, slice_iter, refuted_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if r.job.claim = c ∧ ∃ w, r.evidence = .Refuted w then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [refuted_loop.body, h]
  · intro it it' x h
    simp only [refuted_loop.body, h, bind_ok, claim_eq, decide_eq_true_eq]
    cases e : x.evidence <;> simp [e] <;> grind
theorem shown_eq (rs : Slice Record) (o) :
    shown rs o = ok (decide (∃ r ∈ rs.val, r.job.claim = o.claim ∧ Meets r.evidence o.minimum)) := by
  simp only [shown, slice_iter, shown_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if r.job.claim = o.claim ∧ Meets r.evidence o.minimum then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [shown_loop.body, h]
  · intro it it' x h; simp only [shown_loop.body, h, bind_ok, claim_eq, meets_eq, decide_eq_true_eq]; grind
theorem before_irrefl {a b} (h : Before a b) : ¬ Before b a := by
  rintro ⟨i, _, p, q⟩; obtain ⟨j, _, r, s⟩ := h
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := r i h; omega
  · subst h; omega
  · have := p j h; omega
end translated
