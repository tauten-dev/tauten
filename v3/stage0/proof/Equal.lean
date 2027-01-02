import Verdict
import Made
/-! The reasons are empty exactly when the judge of `Spec3.P06Interface` says green and each job is owed. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict hashes coverage

theorem base_inj : base.Injective := by
  intro a b; cases a <;> cases b <;> simp [base, Spec3.Judge.Base.rule, Spec3.Judge.Base.sampler, Spec3.Judge.Base.explorer, Spec3.Judge.Base.replayer, Spec3.Judge.Base.verifier, Spec3.Judge.Base.kernel]

theorem fset_sub {s t : Finset ℕ} : (fset s).sub (fset t) = true ↔ s ⊆ t := by
  simp [Spec3.Judge.FSet.sub, mem_fset, Finset.subset_iff]
variable {n}
theorem points_some {c : Points} (hc : ¬ Empty c) {p} (hp : points n c = some p) : p ≠ ∅ := by
  cases c <;> simp only [points, Empty, Option.some.injEq, reduceCtorEq] at hp hc <;> subst hp <;> simp [hc]
theorem cov_points {a b : Points} (ha : ¬ Empty a) (hb : ¬ Empty b) :
    Spec3.Judge.covLe (cov n b) (cov n a) = true ↔ ∀ p, points n a = some p → ∃ q, points n b = some q ∧ q ⊆ p := by
  unfold cov
  cases ea : points n a with
  | none => cases points n b <;> simp [Spec3.Judge.covLe]
  | some p =>
    have := points_some ha ea
    cases eb : points n b with
    | none => simp [Spec3.Judge.covLe, this]
    | some q => simp [Spec3.Judge.covLe, this, points_some hb eb, fset_sub]
theorem cov_le {a b : Points} (ha : ¬ Empty a) (hb : ¬ Empty b) :
    Spec3.Judge.covLe (cov n b) (cov n a) = true ↔ Includes a b := by
  have i : ∀ x y, n.point x = n.point y ↔ x = y := fun x y => n.point_inj.eq_iff
  rw [cov_points ha hb]
  cases a <;> cases b <;>
    simp only [points, Includes, Option.some.injEq, reduceCtorEq, forall_eq', exists_eq_left', false_and, exists_false,
      false_implies, implies_true, Finset.image_subset_iff, Finset.mem_image, Finset.mem_range, i, Point.draw.injEq,
      Point.value.injEq, Point.run.injEq, and_false, iff_false, exists_eq_right]
  case Sampled.Sampled k g s m g' s' =>
    simp only [Empty] at hb
    exact ⟨fun h => ⟨by obtain ⟨_, _, e1, e2, _⟩ := h 0 (by omega); exact ⟨e1, e2⟩, by obtain ⟨j, hj, _, _, e⟩ := h (m.val - 1) (by omega); omega⟩,
      fun ⟨⟨e1, e2⟩, h⟩ j hj => ⟨j, by omega, e1, e2, rfl⟩⟩
  case Bounded.Bounded k d m d' =>
    exact ⟨fun h => ⟨by obtain ⟨_, _, e, _⟩ := h 0 (by omega); exact e, by obtain ⟨j, hj, _, e⟩ := h m.val (by omega); omega⟩,
      fun ⟨e, h⟩ j hj => ⟨j, by omega, e, rfl⟩⟩
  case Replayed.Replayed => simp [List.subset_def]
  case Sampled.Bounded => intro h; simpa using h 0 (by omega)
  case Bounded.Sampled | Replayed.Sampled => simp only [Empty] at hb; intro h; simpa using h 0 (by omega)
  case Replayed.Bounded => intro h; simpa using h 0 (by omega)
  case Sampled.Replayed | Bounded.Replayed =>
    simp only [Empty] at hb; intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hb
    simpa using h x (List.mem_toFinset.2 hx)
/-- The runs of a coverage are sorted. -/
def SortedRuns : Points → Prop
  | .Replayed runs => Rising runs.val
  | _ => True
/-- Two sorted lists with the same members are one list. -/
theorem rising_ext {a b : List Hash256} (ha : Rising a) (hb : Rising b) (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  have nodup : ∀ {l : List Hash256}, Rising l → l.Nodup := fun h => List.Pairwise.imp (fun h (e : _ = _) => by subst e; exact before_irrefl h h) h
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h' (before_irrefl h)) ha hb ((List.perm_ext_iff_of_nodup (nodup ha) (nodup hb)).2 h)
theorem includes_antisymm {a b} (sa : SortedRuns a) (sb : SortedRuns b) (h : Includes a b) (h' : Includes b a) : a = b := by
  cases a <;> cases b <;> simp only [Includes] at h h' <;> try rfl
  case Sampled.Sampled => rw [UScalar.eq_of_val_eq (Nat.le_antisymm h'.2 h.2), h.1.1, h.1.2]
  case Bounded.Bounded => rw [UScalar.eq_of_val_eq (Nat.le_antisymm h'.2 h.2), h.1]
  case Replayed.Replayed a b =>
    exact congrArg _ ((alloc.vec.Vec.eq_iff _ _).2 (rising_ext sa sb fun x => ⟨fun m => h' m, fun m => h m⟩))
theorem cov_eq {a b : Points} (sa : SortedRuns a) (sb : SortedRuns b) (ha : ¬ Empty a) (hb : ¬ Empty b) : cov n a = cov n b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have refl : ∀ c : Spec3.Judge.Cov, Spec3.Judge.covLe c c = true := by intro c; cases c <;> simp [Spec3.Judge.covLe, Spec3.Judge.FSet.sub]
  exact includes_antisymm sa sb ((cov_le (n := n) ha hb).1 (h ▸ refl _)) ((cov_le (n := n) hb ha).1 (h ▸ refl _))
theorem fset_eq {s t : Finset ℕ} : fset s = fset t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  ext x; rw [← mem_fset, h, mem_fset]

theorem evidence_same {a b : Evidence} (ha : Covers a) (hb : Covers b) (sa : Sorted a) (sb : Sorted b) : evidence n a = evidence n b ↔ a = b := by
  cases a <;> cases b <;> simp only [evidence, Spec3.Judge.Ev.refuted.injEq, Spec3.Judge.Ev.held.injEq, reduceCtorEq, Evidence.Refuted.injEq, Evidence.Held.injEq]
  · exact n.bytes_inj.eq_iff
  · rename_i c _ a d _ b
    have runs : ∀ {c b a}, Sorted (.Held c b a) → SortedRuns c := by intro c _ _ s; cases c <;> simp_all [Sorted, SortedRuns]
    rw [cov_eq (runs sa) (runs sb) ha hb, base_inj.eq_iff, fset_eq, (Finset.image_injective n.hash_inj).eq_iff]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => (alloc.vec.Vec.eq_iff _ _).2 (rising_ext sa.1 sb.1 fun x => ?_), fun h => h ▸ rfl⟩)
    simpa using Finset.ext_iff.1 h x
theorem meets_same {e : Evidence} {m : Minimum} (he : Covers e) (hm : Asks m) :
    Spec3.Judge.meets (evidence n e) (minimum n m) = true ↔ Meets e m := by
  cases e <;> cases m <;> simp only [evidence, minimum, Spec3.Judge.meets, Meets, Bool.false_eq_true]
  rw [Bool.and_eq_true, Bool.and_eq_true, cov_le he hm, decide_eq_true_eq, fset_sub, Finset.image_subset_image_iff n.hash_inj, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ (by simp [Finset.subset_iff, List.subset_def]))
  exact mem_fset.trans (base_inj.mem_finset_image.trans List.mem_toFinset)
theorem job_same {a b : Job} : jobOf n a = jobOf n b ↔ a = b := by
  have p : ∀ x y, purpose n x = purpose n y ↔ x = y := by
    intro x y; cases x <;> cases y <;> simp [purpose, n.hash_inj.eq_iff]
  cases a; cases b
  simp [jobOf, n.claim_inj.eq_iff, n.issuer_inj.eq_iff, n.hash_inj.eq_iff, p, UScalar.eq_equiv]
theorem minimum_waived {m} : minimum n m = .waived ↔ m = .Waived := by cases m <;> simp [minimum]
theorem minimum_structural {m} : minimum n m = .structural ↔ m = .Structural := by cases m <;> simp [minimum]


/-- The conditions of the Rust are the five of `Spec3.Judge.Green`, and that each job is owed. -/
theorem clean_iff {plan : Plan} {owed : List Obligation} {rs : List Record} {errors : List RunError} (error : RunError → ℕ)
    (ofPlan : ∀ r ∈ rs, ∃ p ∈ plan.jobs.val, p.job = r.job)
    (covers : ∀ r ∈ rs, Covers r.evidence) (sorted : ∀ r ∈ rs, Sorted r.evidence) (asks : ∀ o ∈ owed, Asks o.minimum) :
    Clean plan owed rs errors ↔ (∀ p ∈ plan.jobs.val, ∃ o ∈ owed, o.claim = p.job.claim) ∧
      Spec3.Judge.Green (owed.map (obOf n)) (plan.jobs.val.map fun p => jobOf n p.job) (rs.map (recordOf n)) (errors.map error) := by
  have back : ∀ {r}, r ∈ rs.map (recordOf n) → ∃ r' ∈ rs, recordOf n r' = r := List.mem_map.1
  have asked : (∃ c m, (c, m) ∈ owed.map (obOf n) ∧ m ≠ .waived) ↔ ¬ ∀ o ∈ owed, ¬ o.minimum ≠ .Waived := by
    simp only [List.mem_map, obOf, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, ⟨o, ho, rfl, rfl⟩, h⟩ all; exact all o ho fun e => h (minimum_waived.2 e)
    · intro h; push Not at h; obtain ⟨o, ho, h⟩ := h
      exact ⟨_, _, ⟨o, ho, rfl, rfl⟩, fun e => h (minimum_waived.1 e)⟩
  have refutes : ∀ c, (∀ r ∈ rs.map (recordOf n), ¬ r.Refutes (n.claim c)) ↔ ¬ ∃ r ∈ rs, r.job.claim = c ∧ ∃ w, r.evidence = .Refuted w := by
    intro c
    simp only [List.forall_mem_map, Spec3.Judge.Record.Refutes, recordOf, jobOf, n.claim_inj.eq_iff, not_exists, not_and]
    refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun _ => ?_
    cases r.evidence <;> simp [evidence]
  have sat : ∀ o ∈ owed, Spec3.Judge.Sat (rs.map (recordOf n)) (n.claim o.claim) (minimum n o.minimum) ↔
      (¬ ∃ r ∈ rs, r.job.claim = o.claim ∧ ∃ w, r.evidence = .Refuted w) ∧
      (o.minimum = .Waived ∨ o.minimum = .Structural ∨ ∃ r ∈ rs, r.job.claim = o.claim ∧ Meets r.evidence o.minimum) := by
    intro o ho
    refine and_congr (refutes _) (or_congr minimum_waived (or_congr minimum_structural ?_))
    constructor
    · rintro ⟨_, mr, e, h⟩; obtain ⟨r, hr, rfl⟩ := back mr
      exact ⟨r, hr, n.claim_inj e, (meets_same (covers r hr) (asks o ho)).1 (Spec3.Judge.meets_iff.2 h)⟩
    · rintro ⟨r, hr, e, h⟩
      exact ⟨_, List.mem_map_of_mem hr, congrArg n.claim e, Spec3.Judge.meets_iff.1 ((meets_same (covers r hr) (asks o ho)).2 h)⟩
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h1, by rw [h0]; rfl, ?_, ?_, asked.2 h3, ?_⟩
    · rintro _ hj; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
      obtain ⟨f, hf, _⟩ := h2 p hp
      exact ⟨_, List.mem_map_of_mem (List.mem_of_find?_eq_some hf), job_same.2 (by simpa using List.find?_some hf)⟩
    · intro _ mr _ mr' e
      obtain ⟨r, hr, rfl⟩ := back mr; obtain ⟨r', hr', rfl⟩ := back mr'
      have e : r.job = r'.job := job_same.1 e
      obtain ⟨p, hp, ep⟩ := ofPlan r hr
      obtain ⟨f, _, one⟩ := h2 p hp
      push Not at one
      have a := one r hr ep.symm; have b := one r' hr' (e ▸ ep.symm)
      simp only [recordOf, a, b]
    · intro c m hm; obtain ⟨o, ho, eo⟩ := List.mem_map.1 hm; cases eo
      exact (sat o ho).2 (h4 o ho)
  · rintro ⟨h1, h0, h2, h3, h4, h5⟩
    refine ⟨by simpa using h0, h1, ?_, asked.1 h4, fun o ho => (sat o ho).1 (h5 _ _ (List.mem_map_of_mem ho))⟩
    intro p hp
    obtain ⟨_, mr, e⟩ := h2 _ (List.mem_map_of_mem hp)
    obtain ⟨r, hr, rfl⟩ := back mr
    have e : r.job = p.job := job_same.1 e
    cases hf : rs.find? (fun r => r.job = p.job) with
    | none => exact absurd e (by simpa using List.find?_eq_none.1 hf r hr)
    | some f =>
      refine ⟨f, rfl, ?_⟩
      rintro ⟨r', hr', e', ne⟩
      have ef : f.job = p.job := by simpa using List.find?_some hf
      have mf := List.mem_of_find?_eq_some hf
      have same := (evidence_same (covers r' hr') (covers f mf) (sorted r' hr') (sorted f mf)).1
        (h3 _ (List.mem_map_of_mem hr') _ (List.mem_map_of_mem mf) (job_same.2 (e'.trans ef.symm)))
      have j : r'.job = f.job := e'.trans ef.symm
      exact ne (record_ext j same)

/-! ## The run -/
theorem entry_of (jobs : List Planned) (j : Job) :
    (jobs.find? fun p => jobOf n p.job = jobOf n j) = jobs.find? fun p => p.job = j :=
  congrArg (jobs.find? ·) (funext fun _ => decide_eq_decide.2 job_same)
theorem run_valid (run : Spec3.Judge.Run) (f : Spec3.Judge.Found) : run.valid f = true ↔ f.record.job ∈ run.plan ∧
    f.key = run.key f.record.job ∧ (f.nonce = run.nonce ∨ run.cache = true ∧ f.record.job.task.purpose = .evidence) ∧
    Spec3.Judge.evLe f.record.ev (run.grant f.record.job).ev = true := by simp [Spec3.Judge.Run.valid, and_assoc]
/-- `Run.valid`, for what the constructors make, is the statement about the fields. -/
theorem valid_iff {plan : Plan} {f : Found} (made : MadePlan plan) (shows : MadeEvidence f.record.evidence) :
    (runOf n plan).valid (foundOf n f) = true ↔ Valid plan f := by
  have p' : ∀ x, purpose n x = .evidence ↔ x = .Show := by intro x; cases x <;> simp [purpose]
  rw [run_valid]; simp only [runOf, foundOf, recordOf, entry_of, n.run_inj.eq_iff, Valid]
  cases at' : plan.jobs.val.find? (fun p => p.job = f.record.job) with
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨h, -⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact absurd (job_same.1 e) (by simpa using List.find?_eq_none.1 at' p hp)
  | some p =>
    obtain ⟨mem, same⟩ := find_entry at'
    have i : jobOf n f.record.job ∈ plan.jobs.val.map fun p => jobOf n p.job := List.mem_map.2 ⟨p, mem, by rw [same]⟩
    have g := made.grants p mem
    simp only [i, true_and, Option.map_some, Option.getD_some, Option.some.injEq, exists_eq_left', n.hash_inj.eq_iff]
    simp only [jobOf, p']
    refine and_congr eq_comm (and_congr Iff.rfl ?_)
    cases e : f.record.evidence with
    | Refuted w => simp [evidence, Spec3.Judge.evLe, grantOf, Spec3.Judge.Grant.ev]
    | Held c b a =>
      simp only [evidence, Spec3.Judge.evLe, grantOf, Spec3.Judge.Grant.ev, Bool.and_eq_true, beq_iff_eq, base_inj.eq_iff, fset_sub,
        Finset.image_subset_image_iff n.hash_inj, cov_le g.1.covers (shows _ _ _ e).1.covers, Evidence.Held.injEq]
      simp only [Finset.subset_iff, List.mem_toFinset, List.subset_def]
      exact ⟨fun h => by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact ⟨h.1.2, h.1.1, @h.2⟩, fun h => by obtain ⟨x, y, z⟩ := h _ _ _ ⟨rfl, rfl, rfl⟩; exact ⟨⟨y, x⟩, @z⟩⟩
/-- The records that the Rust lets through are those of `Run.admit`. -/
theorem admit_same {plan : Plan} {found : List Found} (made : MadePlan plan) (shows : ∀ f ∈ found, MadeEvidence f.record.evidence) :
    (runOf n plan).admit (found.map (foundOf n)) = (admittedOf plan found).map (recordOf n) := by
  unfold Spec3.Judge.Run.admit admittedOf
  induction found with
  | nil => rfl
  | cons f l ih =>
    have ih := ih fun f h => shows f (.tail _ h)
    have v := valid_iff (n := n) made (shows f (.head _))
    by_cases h : Valid plan f
    · simp only [List.map_cons, List.filter_cons, v.2 h, h, ite_true, List.filterMap_cons, ih]; rfl
    · have : (runOf n plan).valid (foundOf n f) = false := by simpa using mt v.1 h
      simp only [List.map_cons, List.filter_cons, this, h, Bool.false_eq_true, ite_false, List.filterMap_cons, ih]
theorem admitted_mem {plan : Plan} {found : List Found} {r} (h : r ∈ admittedOf plan found) : ∃ f ∈ found, Valid plan f ∧ f.record = r := by
  obtain ⟨f, hf, e⟩ := List.mem_filterMap.1 h
  split at e <;> cases e
  exact ⟨f, hf, by assumption, rfl⟩
theorem admitted_planned {plan : Plan} {found : List Found} {r} (h : r ∈ admittedOf plan found) : ∃ p ∈ plan.jobs.val, p.job = r.job := by
  obtain ⟨f, -, ⟨p, e, -⟩, rfl⟩ := admitted_mem h; exact ⟨p, find_entry e⟩

/-- **The translated function is the judge.** -/
theorem verdict_is_the_judge : IsTheJudge := by
  intro n error plan owed found errors built
  obtain ⟨v, h, a⟩ := verdict_answers plan owed found errors built.fits
  have shows : ∀ r ∈ admittedOf plan found.val, MadeEvidence r.evidence := fun r hr => by
    obtain ⟨f, hf, -, rfl⟩ := admitted_mem hr; exact built.shows f hf
  have c := clean_iff (n := n) (plan := plan) (errors := errors.val) error (fun r hr => admitted_planned hr)
    (fun r hr => (shows r hr).covers) (fun r hr => (shows r hr).sorted) (fun o ho => (built.asks o ho).asks)
  have j := Spec3.Judge.judge_spec (owed.val.map (obOf n)) (plan.jobs.val.map fun p => jobOf n p.job)
    ((admittedOf plan found.val).map (recordOf n)) (errors.val.map error)
  refine ⟨v, h, ?_, ?_⟩
  · rw [Spec3.Judge.Run.judge, admit_same built.plan built.shows]
    cases v with
    | Green g =>
      have g := c.1 (reasons_nil.1 a.2.2.2)
      rw [ite_eq_left g.1]; exact (j.2 g.2).symm
    | Red r =>
      by_cases o : ∀ p ∈ plan.jobs.val, ∃ o ∈ owed.val, o.claim = p.job.claim
      · rw [ite_eq_left o]
        exact ((Spec3.Judge.green_or_red _).1 fun g => a.2 (a.1.trans (reasons_nil.2 (c.2 ⟨o, j.1 g⟩)))).symm
      · rw [ite_eq_right o]; rfl
  · rintro g rfl; exact ⟨a.1, a.2.1⟩
/-- **What lasts of a green** is what the definition says, and nothing of it was refuted. -/
theorem lasts_from_green : LastsFromGreen := by
  intro n plan owed found errors built g h
  obtain ⟨v, h', a⟩ := verdict_answers plan owed found errors built.fits
  rw [h, ok.injEq] at h'; subst h'
  obtain ⟨-, -, l, clean⟩ := a
  have clean := reasons_nil.1 clean
  have p' : ∀ x, purpose n x = .evidence ↔ x = .Show := by intro x; cases x <;> simp [purpose]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [admit_same built.plan built.shows, l]
    unfold lastingOf Spec3.Ratchet.lasting
    induction admittedOf plan found.val with
    | nil => rfl
    | cons r rs ih =>
      have i : (recordOf n r).job.task.purpose = .evidence ↔ r.job.purpose = .Show := p' _
      by_cases s : r.job.purpose = .Show
      · simp only [List.map_cons, List.filterMap_cons, s, i.2 s, ite_true, _root_.dite_true, ih]; rfl
      · simp only [List.map_cons, List.filterMap_cons, s, mt i.1 s, ite_false, _root_.dite_false, ih]
  · rw [l] at hx
    obtain ⟨r, hr, e⟩ := List.mem_filterMap.1 hx
    split at e <;> cases e
    obtain ⟨p, hp, same⟩ := admitted_planned hr
    obtain ⟨o, ho, claim⟩ := clean.jobsOwed p hp
    cases e : r.evidence with
    | Held c b a => exact ⟨c, b, a, rfl⟩
    | Refuted w => exact absurd ⟨r, hr, by rw [claim, same], w, e⟩ (clean.satisfied o ho).1
end translated
