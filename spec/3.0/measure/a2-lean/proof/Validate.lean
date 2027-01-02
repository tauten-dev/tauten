import Equal
/-! What `validate` lets through is of the run and covers something: two of the conditions of the theorem about the verdict. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict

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
theorem ne_base (a b) : core.cmp.PartialEq.ne.trait_default Base.Insts.CoreCmpPartialEqBase a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
theorem ne_hash (a b) : core.cmp.PartialEq.ne.trait_default Hash256.Insts.CoreCmpPartialEqHash256 a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]

theorem validate_lets_through {plan : Plan} {found : Found} {v : ValidRecord} (h : validate plan found = ok (.Ok v)) :
    v.found = found ∧ OfRun plan v ∧ Covers (ev v) := by
  obtain ⟨⟨j, e⟩, k, r⟩ := found
  simp only [validate, planned_job_eq, bind_ok, deref_val, ne_hash, ne_base, includes_eq, within_eq, program.RunId.bytes,
    core.array.equality.PartialEqArray.ne, array_eq, purpose_eq] at h
  cases at' : plan.jobs.val.find? (fun p => p.job = j) with
  | none => simp [at'] at h
  | some p =>
    have mem := List.mem_of_find?_eq_some at'
    have same : p.job = j := by simpa using List.find?_some at'
    simp only [at'] at h
    by_cases key : p.key = k
    case neg => simp [key] at h
    have out : v = ⟨⟨⟨j, e⟩, k, r⟩, plan.header.run⟩ ∧ Covers e := by
      cases e with
      | Refuted w => by_cases run : r = plan.header.run <;> by_cases c : plan.cache <;> by_cases s : p.job.purpose = .Show <;>
          simp_all [Covers]
      | Held w b a =>
        have some : Includes p.grant.cover w → ¬ Empty w := fun h => h.2.1
        by_cases hb : b = p.grant.base <;> by_cases hc : Includes p.grant.cover w <;> by_cases ha : p.grant.assumes.val ⊆ a.val <;>
          by_cases run : r = plan.header.run <;> by_cases c : plan.cache <;> by_cases s : p.job.purpose = .Show <;>
          simp_all [Covers]
    obtain ⟨rfl, c⟩ := out
    exact ⟨rfl, ⟨rfl, p, mem, same, key⟩, c⟩

/-- For records that `validate` let through for this plan, three conditions of `IsTheJudge` are left: sorted lists, which
`Hashes::checked` gives, minimums that ask for something, and the sizes. And the function is the judge, without more. -/
theorem for_valid_records (n : Names) (error : RunError → ℕ) (plan : Plan) (owed : Slice Obligation)
    (rs : Slice ValidRecord) (errors : Slice RunError)
    (len : errors.val.length + rs.val.length + plan.jobs.val.length + 1 + owed.val.length ≤ Usize.max)
    (valid : ∀ r ∈ rs.val, ∃ found, validate plan found = ok (.Ok r))
    (sorted : ∀ r ∈ rs.val, Sorted (ev r)) (asks : ∀ o ∈ owed.val, Asks o.minimum) :
    ∃ v, verdict.verdict plan owed rs errors = ok v ∧ colour v =
      Spec3.Judge.judge (owed.val.map (obOf n)) (plan.jobs.val.map fun p => jobOf n p.job) (rs.val.map (recordOf n)) (errors.val.map error) := by
  have through : ∀ r ∈ rs.val, OfRun plan r ∧ Covers (ev r) := fun r hr => by
    obtain ⟨_, h⟩ := valid r hr; exact (validate_lets_through h).2
  obtain ⟨v, h, c, -⟩ := verdict_is_the_judge n error plan owed rs errors len (fun r hr => (through r hr).2) sorted asks
  exact ⟨v, h, by rw [c, ite_eq_left fun r hr => (through r hr).1]⟩
#print axioms validate_lets_through
#print axioms for_valid_records
end translated
