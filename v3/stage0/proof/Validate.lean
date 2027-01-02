import Loops
/-! `validate`, as a statement about the fields, and the two functions that pick records out of a list. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open core.slice.iter verdict hashes coverage

/-- The five conditions, about the entry of the job. -/
def Valid (plan : Plan) (f : Found) : Prop := ∃ p, plan.jobs.val.find? (fun p => p.job = f.record.job) = some p ∧ p.key = f.key ∧
  (f.run = plan.header.run ∨ plan.cache ∧ f.record.job.purpose = .Show) ∧
  ∀ c b a, f.record.evidence = .Held c b a → b = p.grant.base ∧ Includes p.grant.cover c ∧ p.grant.assumes.val ⊆ a.val
theorem find_entry {jobs : List Planned} {j : Job} {p} (h : jobs.find? (fun p => p.job = j) = some p) : p ∈ jobs ∧ p.job = j :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem validate_eq (plan : Plan) (f : Found) :
    ∃ r, validate plan f = ok r ∧ (r = .Ok () ↔ Valid plan f) ∧ ∀ i, r = .Err i → Fails plan f i := by
  obtain ⟨⟨j, e⟩, k, r⟩ := f
  simp only [validate, planned_job_eq, bind_ok, deref_val, ne_hash, ne_base, includes_eq, within_eq, run.RunId.drawn, ne_run, purpose_eq, list_val, Valid]
  cases at' : plan.jobs.val.find? (fun p => p.job = j) with
  | none => exact ⟨_, rfl, by simp, by rintro _ ⟨⟩; simpa [Fails] using at'⟩
  | some p =>
    obtain ⟨mem, same⟩ := find_entry at'
    subst same
    by_cases key : p.key = k
    case neg => exact ⟨.Err .AnotherKey, by simp [key], by simp [key], by rintro _ ⟨⟩; exact ⟨p, mem, rfl, key⟩⟩
    have run : (∃ b, (if plan.cache = true then ok (decide (p.job.purpose = .Show)) else ok false) = ok b ∧ (b = true ↔ plan.cache ∧ p.job.purpose = .Show)) := by
      cases plan.cache <;> simp
    obtain ⟨b, eb, hb⟩ := run
    by_cases own : r = plan.header.run ∨ plan.cache ∧ p.job.purpose = .Show
    case neg =>
      push Not at own
      have hb : b = false := by cases b <;> simp_all
      exact ⟨.Err .AnotherRun, by simp [key, own.1, eb, hb], by simp [own.1]; intro _ c s; exact absurd s (own.2 c),
        by rintro _ ⟨⟩; exact ⟨own.1, fun h => own.2 h.1 h.2⟩⟩
    cases e with
    | Refuted w => exact ⟨.Ok (), by rcases own with own | own <;> simp [key, own, eb, hb.2] <;> split <;> simp_all, by simp [key, own], by simp⟩
    | Held c b' a =>
      by_cases h1 : b' = p.grant.base
      case neg => exact ⟨.Err .AnotherBase, by rcases own with own | own <;> simp [key, own, eb, hb.2, h1] <;> split <;> simp_all, by simp [h1],
        by rintro _ ⟨⟩; exact ⟨p, mem, rfl, _, _, _, rfl, h1⟩⟩
      by_cases h2 : Includes p.grant.cover c
      case neg => exact ⟨.Err .TooMuch, by rcases own with own | own <;> simp [key, own, eb, hb.2, h1, h2] <;> split <;> simp_all, by simp [h2],
        by rintro _ ⟨⟩; exact ⟨p, mem, rfl, _, _, _, rfl, h2⟩⟩
      by_cases h3 : p.grant.assumes.val ⊆ a.val
      case neg => exact ⟨.Err .HidesAnAssumption, by rcases own with own | own <;> simp [key, own, eb, hb.2, h1, h2, h3] <;> split <;> simp_all, by simp [h3],
        by rintro _ ⟨⟩; exact ⟨p, mem, rfl, _, _, _, rfl, h3⟩⟩
      exact ⟨.Ok (), by rcases own with own | own <;> simp [key, own, eb, hb.2, h1, h2, h3] <;> split <;> simp_all, by simp [key, own, h1, h2, h3], by simp⟩

/-- The records of the valid ones. -/
noncomputable def admittedOf (plan : Plan) (found : List Found) : List Record :=
  found.filterMap fun f => if Valid plan f then some f.record else none
theorem admitted_eq (plan : Plan) (found : List Found) : admitted plan found = admittedOf plan found := by
  have v : ∀ f, validate plan f = ok (.Ok ()) ↔ Valid plan f := fun f => by
    obtain ⟨r, h, i, -⟩ := validate_eq plan f; rw [h, ok.injEq]; exact i
  unfold admitted admittedOf
  induction found with
  | nil => rfl
  | cons f l ih => by_cases h : Valid plan f <;> simp [v, h] <;> simpa [v] using ih
theorem admit_eq (plan : Plan) (found : Slice Found) : ∃ rs, admit plan found = ok rs ∧ rs.val = admittedOf plan found.val := by
  simp only [admit, slice_iter, bind_ok, admit_loop]
  obtain ⟨rs, h, e⟩ := loop_push (fun (iter1, out1) => admit_loop.body plan iter1 out1) id (fun f => if Valid plan f then some f.record else none)
    (by intro it it' red h; simp [admit_loop.body, h])
    (by
      intro it it' x red h
      obtain ⟨r, hr, i, -⟩ := validate_eq plan x
      by_cases v : Valid plan x
      · simp [admit_loop.body, h, hr, i.2 v, v, pushed, core.result.Result.is_ok]
      · cases r with
        | Ok u => exact absurd (i.1 rfl) v
        | Err _ => simp [admit_loop.body, h, hr, v, pushed, core.result.Result.is_ok])
    found 0 (alloc.vec.Vec.new Record) (by simp)
  exact ⟨rs, h, by simpa [admittedOf] using e⟩
noncomputable def lastingOf (rs : List Record) : List Lasting :=
  rs.filterMap fun r => if r.job.purpose = .Show then some ⟨r.job.claim, r.evidence⟩ else none
theorem lasting_eq (rs : Slice Record) : ∃ out, lasting rs = ok out ∧ out.val = lastingOf rs.val := by
  simp only [lasting, slice_iter, bind_ok, lasting_loop]
  obtain ⟨out, h, e⟩ := loop_push (fun (iter1, out1) => lasting_loop.body iter1 out1) id
    (fun r => if r.job.purpose = .Show then some (⟨r.job.claim, r.evidence⟩ : Lasting) else none)
    (by intro it it' red h; simp [lasting_loop.body, h])
    (by intro it it' x red h; by_cases v : x.job.purpose = .Show <;> simp [lasting_loop.body, h, v, pushed])
    rs 0 (alloc.vec.Vec.new Lasting) (by simp)
  exact ⟨out, h, by simpa [lastingOf] using e⟩
end translated
