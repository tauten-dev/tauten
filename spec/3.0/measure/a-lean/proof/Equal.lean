import Verdict
import Spec3.P06Verdict
import Mathlib.Data.Finset.Sort
/-!
The translated `verdict` is the judge of `Spec3.P06Interface`. There, numbers stand for everything that the verdict only
compares; `Names` is any such numbering. A coverage of the Rust is the set of its points, and an empty one has none there.
-/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict

/-- One input or run that a coverage is about. -/
inductive Point where
  | draw (generator : Hash256) (seed : U64) (i : ℕ)
  | value (domain : Hash256) (i : ℕ)
  | run (r : Hash256)

/-- Numbers for what is only compared; what is not equal gets another number. -/
structure Names where
  claim : ClaimId → ℕ
  issuer : Issuer → ℕ
  hash : Hash256 → ℕ
  text : String → ℕ
  bytes : alloc.vec.Vec U8 → ℕ
  point : Point → ℕ
  claim_inj : claim.Injective
  issuer_inj : issuer.Injective
  hash_inj : hash.Injective
  text_inj : text.Injective
  bytes_inj : bytes.Injective
  point_inj : point.Injective

def base : Base → ℕ
  | .Rule => Spec3.Judge.Base.rule
  | .Sampler => Spec3.Judge.Base.sampler
  | .Explorer => Spec3.Judge.Base.explorer
  | .Replayer => Spec3.Judge.Base.replayer
  | .Verifier => Spec3.Judge.Base.verifier
  | .Kernel => Spec3.Judge.Base.kernel
theorem base_inj : base.Injective := by
  intro a b; cases a <;> cases b <;> simp [base, Spec3.Judge.Base.rule, Spec3.Judge.Base.sampler, Spec3.Judge.Base.explorer, Spec3.Judge.Base.replayer, Spec3.Judge.Base.verifier, Spec3.Judge.Base.kernel]

def fset (s : Finset ℕ) : Spec3.Judge.FSet := ⟨s.sort, s.sortedLT_sort.pairwise⟩
theorem mem_fset {s : Finset ℕ} {x} : x ∈ (fset s).items ↔ x ∈ s := Finset.mem_sort _
theorem fset_sub {s t : Finset ℕ} : (fset s).sub (fset t) = true ↔ s ⊆ t := by
  simp [Spec3.Judge.FSet.sub, mem_fset, Finset.subset_iff]
theorem fset_nil {s : Finset ℕ} (h : s ≠ ∅) : (fset s).items ≠ [] := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 h
  exact List.ne_nil_of_mem (mem_fset.2 hx)

variable (n : Names)
def points : Coverage → Option (Finset ℕ)
  | .Sampled k g s => some ((Finset.range k.val).image fun i => n.point (.draw g s i))
  | .Bounded k d => some ((Finset.range (k.val + 1)).image fun i => n.point (.value d i))
  | .Replayed runs => some (runs.items.image fun r => n.point (.run r))
  | .All => none
def cov (c : Coverage) : Spec3.Judge.Cov := match points n c with
  | none => .all
  | some p => if h : p = ∅ then .all else .only (fset p) (fset_nil h)
def evidence : Evidence → Spec3.Judge.Ev
  | .Refuted w => .refuted (n.bytes w)
  | .Held c b a => .held (cov n c) (base b) (fset (a.items.image n.text))
def minimum : Minimum → Spec3.Judge.Min
  | .Waived => .waived
  | .Structural => .structural
  | .Need c bs a => .need (cov n c) (fset (bs.items.image base)) (fset (a.items.image n.text))
def purpose : Purpose → Spec3.Judge.Purpose
  | .Show => .evidence
  | .FreshDraw => .fresh
  | .Replay h => .replay (n.hash h)
def jobOf (j : Job) : Spec3.Judge.Job := ⟨n.claim j.claim, n.issuer j.issuer, j.draw.val, n.hash j.configuration, purpose n j.purpose⟩
def recordOf (r : ValidRecord) : Spec3.Judge.Record := ⟨jobOf n (job r), evidence n (ev r)⟩
def obOf (o : Obligation) : Spec3.Judge.Ob := (n.claim o.claim, minimum n o.minimum)
def colour : Verdict → Spec3.Judge.Color
  | .Green _ => .green
  | .Red _ => .red

/-- What was covered is something. `validate` refuses the other records. -/
def Covers : Evidence → Prop
  | .Held c _ _ => ¬ Empty c
  | _ => True
def Asks : Minimum → Prop
  | .Need c _ _ => ¬ Empty c
  | _ => True

variable {n}
theorem points_some {c : Coverage} (hc : ¬ Empty c) {p} (hp : points n c = some p) : p ≠ ∅ := by
  cases c <;> simp only [points, Empty, Option.some.injEq, reduceCtorEq] at hp hc <;> subst hp <;> simp [hc]
theorem cov_points {a b : Coverage} (ha : ¬ Empty a) (hb : ¬ Empty b) :
    Spec3.Judge.covLe (cov n b) (cov n a) = true ↔ ∀ p, points n a = some p → ∃ q, points n b = some q ∧ q ⊆ p := by
  unfold cov
  cases ea : points n a with
  | none => cases points n b <;> simp [Spec3.Judge.covLe]
  | some p =>
    have := points_some ha ea
    cases eb : points n b with
    | none => simp [Spec3.Judge.covLe, this]
    | some q => simp [Spec3.Judge.covLe, this, points_some hb eb, fset_sub]
theorem cov_le {a b : Coverage} (ha : ¬ Empty a) (hb : ¬ Empty b) :
    Spec3.Judge.covLe (cov n b) (cov n a) = true ↔ Includes a b := by
  have i : ∀ x y, n.point x = n.point y ↔ x = y := fun x y => n.point_inj.eq_iff
  rw [cov_points ha hb]
  cases a <;> cases b <;>
    simp only [points, Includes, ha, hb, Option.some.injEq, reduceCtorEq, forall_eq', exists_eq_left', false_and, exists_false,
      not_false_eq_true, true_and, and_true, false_implies, implies_true, Finset.image_subset_iff, Finset.mem_image, Finset.mem_range, i, Point.draw.injEq,
      Point.value.injEq, Point.run.injEq, and_false, iff_false, exists_eq_right]
  case Sampled.Sampled k g s m g' s' =>
    simp only [Empty] at hb
    exact ⟨fun h => ⟨by obtain ⟨_, _, e1, e2, _⟩ := h 0 (by omega); exact ⟨e1, e2⟩, by obtain ⟨j, hj, _, _, e⟩ := h (m.val - 1) (by omega); omega⟩,
      fun ⟨⟨e1, e2⟩, h⟩ j hj => ⟨j, by omega, e1, e2, rfl⟩⟩
  case Bounded.Bounded k d m d' =>
    exact ⟨fun h => ⟨by obtain ⟨_, _, e, _⟩ := h 0 (by omega); exact e, by obtain ⟨j, hj, _, e⟩ := h m.val (by omega); omega⟩,
      fun ⟨e, h⟩ j hj => ⟨j, by omega, e, rfl⟩⟩
  case Replayed.Replayed => rfl
  case Sampled.Bounded => intro h; simpa using h 0 (by omega)
  case Bounded.Sampled | Replayed.Sampled => simp only [Empty] at hb; intro h; simpa using h 0 (by omega)
  case Replayed.Bounded => intro h; simpa using h 0 (by omega)
  case Sampled.Replayed | Bounded.Replayed =>
    simp only [Empty] at hb; intro h
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hb
    simpa using h x hx
theorem includes_antisymm {a b} (h : Includes a b) (h' : Includes b a) : a = b := by
  cases a <;> cases b <;> simp only [Includes, and_false] at h h' <;> try rfl
  case Sampled.Sampled => rw [UScalar.eq_of_val_eq (Nat.le_antisymm h'.2.2.2 h.2.2.2), h.2.2.1.1, h.2.2.1.2]
  case Bounded.Bounded => rw [UScalar.eq_of_val_eq (Nat.le_antisymm h'.2.2.2 h.2.2.2), h.2.2.1]
  case Replayed.Replayed a b =>
    cases a; cases b; exact congrArg _ (congrArg _ (Finset.Subset.antisymm h'.2.2 h.2.2))
theorem cov_eq {a b : Coverage} (ha : ¬ Empty a) (hb : ¬ Empty b) : cov n a = cov n b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have refl : ∀ c : Spec3.Judge.Cov, Spec3.Judge.covLe c c = true := by intro c; cases c <;> simp [Spec3.Judge.covLe, Spec3.Judge.FSet.sub]
  exact includes_antisymm ((cov_le (n := n) ha hb).1 (h ▸ refl _)) ((cov_le (n := n) hb ha).1 (h ▸ refl _))
theorem fset_eq {s t : Finset ℕ} : fset s = fset t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  ext x; rw [← mem_fset, h, mem_fset]

theorem evidence_same {a b : Evidence} (ha : Covers a) (hb : Covers b) : evidence n a = evidence n b ↔ a = b := by
  cases a <;> cases b <;> simp only [evidence, Spec3.Judge.Ev.refuted.injEq, Spec3.Judge.Ev.held.injEq, reduceCtorEq, Evidence.Refuted.injEq, Evidence.Held.injEq]
  · exact n.bytes_inj.eq_iff
  · rename_i a _ _ b
    rw [cov_eq ha hb, base_inj.eq_iff, fset_eq, (Finset.image_injective n.text_inj).eq_iff]
    cases a; cases b; simp
theorem meets_same {e : Evidence} {m : Minimum} (he : Covers e) (hm : Asks m) :
    Spec3.Judge.meets (evidence n e) (minimum n m) = true ↔ Meets e m := by
  cases e <;> cases m <;> simp only [evidence, minimum, Spec3.Judge.meets, Meets, Bool.false_eq_true]
  rw [Bool.and_eq_true, Bool.and_eq_true, cov_le he hm, decide_eq_true_eq, fset_sub, Finset.image_subset_image_iff n.text_inj, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact mem_fset.trans (base_inj.mem_finset_image)
theorem job_same {a b : Job} : jobOf n a = jobOf n b ↔ a = b := by
  have p : ∀ x y, purpose n x = purpose n y ↔ x = y := by
    intro x y; cases x <;> cases y <;> simp [purpose, n.hash_inj.eq_iff]
  cases a; cases b
  simp [jobOf, n.claim_inj.eq_iff, n.issuer_inj.eq_iff, n.hash_inj.eq_iff, p, UScalar.eq_equiv, and_assoc]
theorem minimum_waived {m} : minimum n m = .waived ↔ m = .Waived := by cases m <;> simp [minimum]
theorem minimum_structural {m} : minimum n m = .structural ↔ m = .Structural := by cases m <;> simp [minimum]

theorem record_ext : ∀ {a b : Record}, a.job = b.job → a.evidence = b.evidence → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- The five conditions of the Rust are the five of `Spec3.Judge.Green`, for records that are of this run. -/
theorem clean_iff {plan : Plan} {owed : List Obligation} {rs : List ValidRecord} {errors : List RunError} (error : RunError → ℕ)
    (covers : ∀ r ∈ rs, Covers (ev r)) (asks : ∀ o ∈ owed, Asks o.minimum) :
    Clean plan owed rs errors ↔ (∀ r ∈ rs, OfRun plan r) ∧
      Spec3.Judge.Green (owed.map (obOf n)) (plan.jobs.val.map fun p => jobOf n p.job) (rs.map (recordOf n)) (errors.map error) := by
  have back : ∀ {r}, r ∈ rs.map (recordOf n) → ∃ r' ∈ rs, recordOf n r' = r := List.mem_map.1
  have asked : (∃ c m, (c, m) ∈ owed.map (obOf n) ∧ m ≠ .waived) ↔ ¬ ∀ o ∈ owed, ¬ o.minimum ≠ .Waived := by
    simp only [List.mem_map, obOf, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, ⟨o, ho, rfl, rfl⟩, h⟩ all; exact all o ho fun e => h (minimum_waived.2 e)
    · intro h; push Not at h; obtain ⟨o, ho, h⟩ := h
      exact ⟨_, _, ⟨o, ho, rfl, rfl⟩, fun e => h (minimum_waived.1 e)⟩
  have refutes : ∀ c, (∀ r ∈ rs.map (recordOf n), ¬ r.Refutes (n.claim c)) ↔ ¬ ∃ r ∈ rs, (job r).claim = c ∧ ∃ w, ev r = .Refuted w := by
    intro c
    simp only [List.forall_mem_map, Spec3.Judge.Record.Refutes, recordOf, jobOf, n.claim_inj.eq_iff, not_exists, not_and]
    refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun _ => ?_
    cases ev r <;> simp [evidence]
  have sat : ∀ o ∈ owed, Spec3.Judge.Sat (rs.map (recordOf n)) (n.claim o.claim) (minimum n o.minimum) ↔
      (¬ ∃ r ∈ rs, (job r).claim = o.claim ∧ ∃ w, ev r = .Refuted w) ∧
      (o.minimum = .Waived ∨ o.minimum = .Structural ∨ ∃ r ∈ rs, (job r).claim = o.claim ∧ Meets (ev r) o.minimum) := by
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
      have e : job r = job r' := job_same.1 e
      obtain ⟨_, p, hp, ep, _⟩ := h1 r hr
      obtain ⟨f, _, one⟩ := h2 p hp
      push Not at one
      have a := one r hr ep.symm; have b := one r' hr' (e ▸ ep.symm)
      simp only [recordOf, ev, a, b]
    · intro c m hm; obtain ⟨o, ho, eo⟩ := List.mem_map.1 hm; cases eo
      exact (sat o ho).2 (h4 o ho)
  · rintro ⟨h1, h0, h2, h3, h4, h5⟩
    refine ⟨by simpa using h0, h1, ?_, asked.1 h4, fun o ho => (sat o ho).1 (h5 _ _ (List.mem_map_of_mem ho))⟩
    intro p hp
    obtain ⟨_, mr, e⟩ := h2 _ (List.mem_map_of_mem hp)
    obtain ⟨r, hr, rfl⟩ := back mr
    have e : job r = p.job := job_same.1 e
    cases hf : rs.find? (fun r => job r = p.job) with
    | none => exact absurd e (by simpa using List.find?_eq_none.1 hf r hr)
    | some f =>
      refine ⟨f, rfl, ?_⟩
      rintro ⟨r', hr', e', ne⟩
      have ef : job f = p.job := by simpa using List.find?_some hf
      have mf := List.mem_of_find?_eq_some hf
      have same := (evidence_same (covers r' hr') (covers f mf)).1
        (h3 _ (List.mem_map_of_mem hr') _ (List.mem_map_of_mem mf) (job_same.2 (e'.trans ef.symm)))
      have j : job r' = job f := e'.trans ef.symm
      exact ne (record_ext j same)

/-- **The translated function is the judge**, and a green names the run and the tree of the plan. What the Rust asks beside
is that each record is of this run, which `Run.admit` sees to in the definition. -/
theorem verdict_is_the_judge (n : Names) (error : RunError → ℕ) (plan : Plan) (owed : Slice Obligation)
    (rs : Slice ValidRecord) (errors : Slice RunError)
    (len : errors.val.length + rs.val.length + plan.jobs.val.length + 1 + owed.val.length ≤ Usize.max)
    (covers : ∀ r ∈ rs.val, Covers (ev r)) (asks : ∀ o ∈ owed.val, Asks o.minimum) (ofRun : ∀ r ∈ rs.val, OfRun plan r) :
    ∃ v, verdict.verdict plan owed rs errors = ok v ∧
      colour v = Spec3.Judge.judge (owed.val.map (obOf n)) (plan.jobs.val.map fun p => jobOf n p.job) (rs.val.map (recordOf n)) (errors.val.map error) ∧
      ∀ g, v = .Green g → g = ⟨plan.header.run, plan.header.tree⟩ := by
  obtain ⟨v, h, a⟩ := verdict_answers plan owed rs errors len
  have c := clean_iff (n := n) (plan := plan) (errors := errors.val) error covers asks
  have j := Spec3.Judge.judge_spec (owed.val.map (obOf n)) (plan.jobs.val.map fun p => jobOf n p.job) (rs.val.map (recordOf n)) (errors.val.map error)
  refine ⟨v, h, ?_, ?_⟩
  · cases v with
    | Green g => exact (j.2 (c.1 a.2).2).symm
    | Red r => exact ((Spec3.Judge.green_or_red _).1 fun g => a (c.2 ⟨ofRun, j.1 g⟩)).symm
  · rintro g rfl; exact a.1
#print axioms verdict_is_the_judge
end translated
