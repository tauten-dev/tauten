import Search
import Statement
/-! The helper functions of `verdict`, as statements about lists. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace translated
open scoped Classical
open core.slice.iter
open verdict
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
theorem is_empty_eq (c) : Coverage.is_empty c = ok (decide (Empty c)) := by
  cases c with
  | Sampled n g s =>
    by_cases h : n = 0#uscalar
    · subst h; simp [Coverage.is_empty, Empty]; exact yes _ rfl
    · have : n.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp [Coverage.is_empty, Empty, this]
      split <;> simp_all
  | Replayed r =>
    by_cases h : r.val = [] <;> simp [Coverage.is_empty, Empty, alloc.vec.Vec.is_empty, h]
  | _ => simp [Coverage.is_empty, Empty]; exact no _
theorem includes_eq (a b) : Coverage.includes a b = ok (decide (Includes a b)) := by
  simp only [Coverage.includes, is_empty_eq, bind_ok]
  by_cases ha : Empty a
  · simp [ha, Includes]
  by_cases hb : Empty b
  · simp [hb, Includes]
  cases a <;> cases b <;> simp [ha, hb, Includes, within_eq, deref_val]
  all_goals grind [bind_ok]
theorem meets_eq (e m) : meets e m = ok (decide (Meets e m)) := by
  cases e <;> cases m <;> simp only [meets, includes_eq, bind_ok, Meets]
  case Held.Need =>
    simp only [admits_eq, within_eq, deref_val]
    rename_i c b _ w bs _
    by_cases h : Includes c w <;> by_cases h' : b ∈ bs.val <;> simp [h, h']
  all_goals exact congrArg ok (no _).symm

theorem planned_eq (jobs : Slice Planned) (r) :
    planned jobs r = ok (decide (∃ p ∈ jobs.val, p.job = job r ∧ p.key = r.found.key)) := by
  simp only [planned, slice_iter, planned_loop]; rw [bind_ok]
  rw [loop_search _ (fun p => if p.job = job r ∧ p.key = r.found.key then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [planned_loop.body, h]
  · intro it it' x h; simp only [planned_loop.body, h, bind_ok, job_eq, hash_eq, decide_eq_true_eq]; grind
theorem first_eq (rs : Slice ValidRecord) (j) :
    first_of rs j = ok ((rs.val.find? fun r => job r = j).map (·.found.record)) := by
  simp only [first_of, slice_iter, first_of_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if job r = j then some (some r.found.record) else none) none]
  · congr 1
    simp only [List.drop_zero]
    induction rs.val with
    | nil => rfl
    | cons x l ih => by_cases h : job x = j <;> simp [h] <;> simpa using ih
  · intro it it' h; simp [first_of_loop.body, h]
  · intro it it' x h; simp only [first_of_loop.body, h, bind_ok, job_eq, decide_eq_true_eq]; grind
theorem differs_eq (rs : Slice ValidRecord) (j f) :
    differs rs j f = ok (decide (∃ r ∈ rs.val, job r = j ∧ r.found.record ≠ f)) := by
  simp only [differs, slice_iter, differs_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if job r = j ∧ r.found.record ≠ f then some true else none) false]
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
theorem refuted_eq (rs : Slice ValidRecord) (c) :
    refuted rs c = ok (decide (∃ r ∈ rs.val, (job r).claim = c ∧ ∃ w, ev r = .Refuted w)) := by
  simp only [refuted, slice_iter, refuted_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if (job r).claim = c ∧ ∃ w, ev r = .Refuted w then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [refuted_loop.body, h]
  · intro it it' x h
    simp only [refuted_loop.body, h, bind_ok, claim_eq, decide_eq_true_eq]
    cases e : x.found.record.evidence <;> simp [e] <;> grind
theorem shown_eq (rs : Slice ValidRecord) (o) :
    shown rs o = ok (decide (∃ r ∈ rs.val, (job r).claim = o.claim ∧ Meets (ev r) o.minimum)) := by
  simp only [shown, slice_iter, shown_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if (job r).claim = o.claim ∧ Meets (ev r) o.minimum then some true else none) false]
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
