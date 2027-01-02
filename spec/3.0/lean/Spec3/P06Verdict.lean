import Spec3.P04Evidence
/-!
# Page 6: the verdict

Part B, `Spec3.Judge` at the end, is the verdict of 3.0: the specification that the judge of `P06Interface` meets,
that it is the only function that does, and the laws that follow.

Part A is the page as first written: `ref`, `H`, `sat`, `verdict`, and V1 to V6, over any order on evidence. It is kept
because countermodels speak about it. The first repair, which knew no plan, is in `P06Wrong`, beside the controls that are
about it.

Readings chosen here: obligations, records and errors are finite lists read as sets; a claim is a number
(it stands for kind, subject and statement hash together); `R` holds valid records only, as the page says;
"the same claims with minimums higher" and "`Ob ⊆ Ob'`" are stated separately, and `Harder` covers both.
-/
namespace Spec3.Verdict
open Spec3

inductive Color where | red | green
deriving DecidableEq, Repr

/-- `v ≤ v'` with `red < green`. -/
def Color.le (v v' : Color) : Prop := v = .green → v' = .green

theorem Color.not_green {v : Color} : v ≠ .green ↔ v = .red := by cases v <;> simp

abbrev Claim := Nat
abbrev Err := Nat
abbrev Rec (α) := Claim × Ev α

/-- "stated or held". -/
def shown {α} : Ev α → Bool
  | .stated | .held _ _ => true
  | _ => false

def isRef {α} : Ev α → Bool
  | .refuted _ => true
  | _ => false

theorem isRef_iff {α} {e : Ev α} : isRef e = true ↔ ∃ w, e = .refuted w := by
  cases e <;> simp [isRef]

/-! ## Part A: as written -/

section AsWritten
variable {α : Type} [DecidableEq α]

/-- `ref(c)` -/
def ref (R : List (Rec α)) (c : Claim) : Bool := R.any fun r => r.1 == c && isRef r.2

/-- `sat(c, m)`; the second disjunct is `∃ e ∈ H(c). m ⊑_Π e`. The test `le` is a parameter. -/
def sat (le : Ev α → Ev α → Bool) (R : List (Rec α)) (c : Claim) (m : Ev α) : Bool :=
  !ref R c && (m == .unchecked || R.any fun r => r.1 == c && shown r.2 && le m r.2)

def verdict (le : Ev α → Ev α → Bool) (Ob : List (Claim × Ev α)) (R : List (Rec α)) (X : List Err) : Color :=
  if X.isEmpty && !Ob.isEmpty && Ob.all (fun o => sat le R o.1 o.2) then .green else .red

theorem ref_iff {R : List (Rec α)} {c} : ref R c = true ↔ ∃ w, (c, .refuted w) ∈ R := by
  simp only [ref, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, isRef_iff, Prod.exists]
  constructor
  · rintro ⟨_, _, h, rfl, w, rfl⟩; exact ⟨w, h⟩
  · rintro ⟨w, h⟩; exact ⟨c, _, h, rfl, w, rfl⟩

theorem sat_iff {le : Ev α → Ev α → Bool} {R : List (Rec α)} {c m} : sat le R c m = true ↔
    (∀ w, (c, .refuted w) ∉ R) ∧
      (m = .unchecked ∨ ∃ e, (c, e) ∈ R ∧ shown e = true ∧ le m e = true) := by
  simp only [sat, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    Prod.exists]
  rw [← Bool.not_eq_true, ref_iff, not_exists]
  refine and_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨_, e, h, ⟨rfl, h1⟩, h2⟩; exact ⟨e, h, h1, h2⟩
  · rintro ⟨e, h, h1, h2⟩; exact ⟨c, e, h, ⟨rfl, h1⟩, h2⟩

/-- The function is the formula of 6.3. -/
theorem verdict_green_iff {le : Ev α → Ev α → Bool} {Ob R X} : verdict le Ob R X = .green ↔
    X = [] ∧ Ob ≠ [] ∧ ∀ c m, (c, m) ∈ Ob → sat le R c m = true := by
  simp only [verdict, ite_eq_left_iff, reduceCtorEq, imp_false, Classical.not_not, Bool.and_eq_true,
    List.isEmpty_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, Prod.forall,
    and_assoc]

/-- `R ⪯ R'` of 6.4, as written. -/
def RecLe (le : Ev α → Ev α → Bool) (R R' : List (Rec α)) : Prop :=
  (∀ c w, (c, .refuted w) ∈ R → (c, .refuted w) ∈ R') ∧
  (∀ c e, (c, e) ∈ R → shown e = true → ∃ e', (c, e') ∈ R' ∧ shown e' = true ∧ le e e' = true) ∧
  (∀ c w, (c, .refuted w) ∈ R' → (c, .refuted w) ∈ R)

/-- Owing more: every obligation is still there, at a minimum at least as high. -/
def Harder (le : Ev α → Ev α → Bool) (Ob Ob' : List (Claim × Ev α)) : Prop :=
  ∀ c m, (c, m) ∈ Ob → ∃ m', (c, m') ∈ Ob' ∧ le m m' = true

abbrev Fn (α) := List (Claim × Ev α) → List (Rec α) → List Err → Color

def V1 (le : Ev α → Ev α → Bool) (v : Fn α) : Prop :=
  ∀ Ob R R' X, RecLe le R R' → (v Ob R X).le (v Ob R' X)
/-- V2, first reading: more obligations. -/
def V2sub (v : Fn α) : Prop := ∀ Ob Ob' R X, Ob ⊆ Ob' → (v Ob' R X).le (v Ob R X)
/-- V2, second reading: the same claims with higher minimums (stated for one claim). -/
def V2min (le : Ev α → Ev α → Bool) (v : Fn α) : Prop :=
  ∀ c m m' R X, le m m' = true → (v [(c, m')] R X).le (v [(c, m)] R X)
def V3 (v : Fn α) : Prop := ∀ R X, v [] R X = .red
def V4 (v : Fn α) : Prop :=
  ∀ Ob R X c m, (∀ e, (c, e) ∉ R) → (c, m) ∈ Ob → m ≠ .unchecked → v Ob R X = .red
def V5 (v : Fn α) : Prop := ∀ Ob R X c m w, (c, m) ∈ Ob → (c, .refuted w) ∈ R → v Ob R X = .red
def V6 (v : Fn α) : Prop :=
  (∀ Ob R X X', X ⊆ X' → (v Ob R X').le (v Ob R X)) ∧ (∀ Ob R X, X ≠ [] → v Ob R X = .red)

/-- V2 with the two hypotheses it needs. -/
def V2fixed (le : Ev α → Ev α → Bool) (v : Fn α) : Prop :=
  ∀ Ob Ob' R X, Ob ≠ [] → (∀ c w, (c, .refuted w) ∉ Ob) → Harder le Ob Ob' → (v Ob' R X).le (v Ob R X)

/-- The direction that V1 to V6 lack: no error, something owed, everything satisfied, hence green. -/
def V7 (le : Ev α → Ev α → Bool) (v : Fn α) : Prop :=
  ∀ Ob R X, X = [] → Ob ≠ [] → (∀ c m, (c, m) ∈ Ob → sat le R c m = true) → v Ob R X = .green

variable {le : Ev α → Ev α → Bool}

/-! ### V3 to V6 hold whatever the comparison of evidence is -/

theorem v3 : V3 (verdict le) := by intro R X; simp [verdict]

theorem v4 : V4 (verdict le) := by
  intro Ob R X c m hno hm hu
  rw [← Color.not_green]; intro h
  rw [verdict_green_iff] at h
  rcases (sat_iff.1 (h.2.2 c m hm)).2 with h | ⟨e, he, _⟩
  · exact hu h
  · exact hno e he

theorem v5 : V5 (verdict le) := by
  intro Ob R X c m w hm hw
  rw [← Color.not_green]; intro h
  rw [verdict_green_iff] at h
  exact (sat_iff.1 (h.2.2 c m hm)).1 w hw

theorem v6 : V6 (verdict le) := by
  constructor
  · intro Ob R X X' hx h
    rw [verdict_green_iff] at h ⊢
    obtain ⟨rfl, h⟩ := h
    exact ⟨List.subset_nil.1 hx, h⟩
  · intro Ob R X hx
    rw [← Color.not_green]; intro h
    exact hx (verdict_green_iff.1 h).1

/-! ### V1 and V2 hold for every test that respects the order, not only for the order itself -/

/-- `enough m e` may replace `m ⊑ e` in the verdict without any law noticing when it is kept by stronger
records and by weaker minimums. -/
structure Respects (le enough : Ev α → Ev α → Bool) : Prop where
  record : ∀ m e e', enough m e = true → le e e' = true → enough m e' = true
  minimum : ∀ m m' e, le m m' = true → enough m' e = true → enough m e = true

/-- V1 in a form that lets refutations go away: `R'` may drop a refutation, and may refute a claim by
another counterexample. The page's `⪯` forbids both, though both are harmless. -/
theorem v1_general {enough : Ev α → Ev α → Bool} (ht : Respects le enough) {Ob R R' X}
    (h2 : ∀ c e, (c, e) ∈ R → shown e = true → ∃ e', (c, e') ∈ R' ∧ shown e' = true ∧ le e e' = true)
    (h3 : ∀ c w, (c, .refuted w) ∈ R' → ∃ w', (c, .refuted w') ∈ R) :
    (verdict enough Ob R X).le (verdict enough Ob R' X) := by
  intro h
  rw [verdict_green_iff] at h ⊢
  refine ⟨h.1, h.2.1, fun c m hm => ?_⟩
  have := h.2.2 c m hm
  rw [sat_iff] at this ⊢
  refine ⟨fun w hw => (h3 c w hw).elim this.1, this.2.imp id ?_⟩
  rintro ⟨e, he, hs, hl⟩
  obtain ⟨e', he', hs', hl'⟩ := h2 c e he hs
  exact ⟨e', he', hs', ht.record _ _ _ hl hl'⟩

/-- **Why the six laws cannot pin the function down.** Every evidence test that respects the order gives a
verdict that satisfies all of them (V2 in its repaired form). The order itself is one such test. -/
theorem laws_of_any_respecting_test {enough : Ev α → Ev α → Bool} (ht : Respects le enough)
    (hu : ∀ m, le m .unchecked = true → m = .unchecked ∨ ∃ w, m = .refuted w) :
    V1 le (verdict enough) ∧ V2fixed le (verdict enough) ∧ V3 (verdict enough) ∧
    V4 (verdict enough) ∧ V5 (verdict enough) ∧ V6 (verdict enough) := by
  refine ⟨fun Ob R R' X h => v1_general ht h.2.1 (fun c w hw => ⟨w, h.2.2 c w hw⟩), ?_, v3, v4, v5, v6⟩
  intro Ob Ob' R X hne hnr hh h
  rw [verdict_green_iff] at h ⊢
  refine ⟨h.1, hne, fun c m hm => ?_⟩
  obtain ⟨m', hm', hl⟩ := hh c m hm
  have := h.2.2 c m' hm'
  rw [sat_iff] at this ⊢
  refine ⟨this.1, ?_⟩
  rcases this.2 with rfl | ⟨e, he, hs, hle⟩
  · rcases hu m hl with h | ⟨w, rfl⟩
    · exact .inl h
    · exact absurd hm (hnr c w)
  · exact .inr ⟨e, he, hs, ht.minimum _ _ _ hl hle⟩

theorem respects_self (ht : ∀ x y z, le x y = true → le y z = true → le x z = true) : Respects le le :=
  ⟨fun _ _ _ h h' => ht _ _ _ h h', fun _ _ _ h h' => ht _ _ _ h h'⟩

/-- **V1, as written.** Needs only that the order is transitive. -/
theorem v1 (ht : ∀ x y z, le x y = true → le y z = true → le x z = true) : V1 le (verdict le) :=
  fun _ _ _ _ h => v1_general (respects_self ht) h.2.1 (fun c w hw => ⟨w, h.2.2 c w hw⟩)

/-- **Countermodel: V2 is false when nothing was owed before.** Nothing owed is red; one waived claim is
green. -/
theorem v2_false_empty : ¬ V2sub (verdict le) := by
  intro h
  have := h [] [(0, .unchecked)] [] [] (by simp) (by simp [verdict, sat, ref])
  simp [verdict] at this

/-- **Countermodel: V2 is false when a minimum may be a refutation.** Raising the minimum
`refuted(0)` to `unchecked` turns red into green. -/
theorem v2_false_refuted_minimum (hl : le (.refuted 0) .unchecked = true) : ¬ V2min le (verdict le) := by
  intro h
  have := h 0 (.refuted 0) .unchecked [] [] hl (by simp [verdict, sat, ref])
  simp [verdict, sat] at this

/-- V2 after the repair. -/
theorem v2_fixed (ht : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (hu : ∀ m, le m .unchecked = true → m = .unchecked ∨ ∃ w, m = .refuted w) :
    V2fixed le (verdict le) := (laws_of_any_respecting_test (respects_self ht) hu).2.1

/-- For added obligations alone, "something was owed before" is the only hypothesis needed. -/
theorem v2_subset {Ob Ob' R X} (hne : Ob ≠ []) (hsub : Ob ⊆ Ob') :
    (verdict le Ob' R X).le (verdict le Ob R X) := by
  intro h
  rw [verdict_green_iff] at h ⊢
  exact ⟨h.1, hne, fun c m hm => h.2.2 c m (hsub hm)⟩

/-- **Countermodel to the page's opening words** "more evidence never makes a result worse": adding one
record can turn green into red (that is V5). V1 speaks of stronger records, not of more records. -/
theorem more_records_can_be_worse : ∃ (Ob : List (Claim × Ev α)) (R R' : List (Rec α)),
    R ⊆ R' ∧ verdict le Ob R [] = .green ∧ verdict le Ob R' [] = .red :=
  ⟨[(0, .unchecked)], [], [(0, .refuted 0)], by simp, by simp [verdict, sat, ref],
    by simp [verdict, sat, ref, isRef]⟩

/-- **The laws as written have one solution, and it is the wrong one**: V2 and V3 alone force every
verdict to be red. -/
theorem v2_v3_force_red {v : Fn α} (h2 : V2sub v) (h3 : V3 v) (Ob R X) : v Ob R X = .red := by
  rw [← Color.not_green]; intro h
  have := h2 [] Ob R X (by simp) h
  rw [h3] at this; cases this

def alwaysRed : Fn α := fun _ _ _ => .red

/-- **Countermodel to "the laws determine the function" (6.4).** -/
theorem alwaysRed_meets_all_six : V1 le alwaysRed ∧ V2sub (α := α) alwaysRed ∧ V2min le alwaysRed ∧
    V3 (α := α) alwaysRed ∧ V4 (α := α) alwaysRed ∧ V5 (α := α) alwaysRed ∧ V6 (α := α) alwaysRed :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h, fun _ _ => rfl,
    fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ h => h, fun _ _ _ _ => rfl⟩

/-- Accepts a claim when any stated or held record is about it, whatever strength is owed. -/
def anyPositive : Fn α := verdict fun _ _ => true

/-- **Countermodel: the six laws with V2 repaired, and V7 added, still admit the function that ignores
strength.** So adding only the missing direction does not repair the set. -/
theorem anyPositive_meets_repaired_laws
    (hu : ∀ m, le m .unchecked = true → m = .unchecked ∨ ∃ w, m = .refuted w) :
    (V1 le (anyPositive (α := α)) ∧ V2fixed le (anyPositive (α := α)) ∧ V3 (anyPositive (α := α)) ∧
    V4 (anyPositive (α := α)) ∧ V5 (anyPositive (α := α)) ∧ V6 (anyPositive (α := α))) ∧
    V7 le (anyPositive (α := α)) := by
  refine ⟨laws_of_any_respecting_test ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ hu, ?_⟩
  intro Ob R X hX hne h
  rw [anyPositive, verdict_green_iff]
  refine ⟨hX, hne, fun c m hm => ?_⟩
  have := h c m hm
  rw [sat_iff] at this ⊢
  exact ⟨this.1, this.2.imp id fun ⟨e, he, hs, _⟩ => ⟨e, he, hs, rfl⟩⟩

end AsWritten

/-- And it is green where the page's formula is red: `proved` is owed, `stated` is shown. -/
theorem anyPositive_false_green :
    anyPositive [(0, .held .all [2])] [(0, (.stated : Ev Asms))] [] = .green ∧
    verdict (piLe (fun _ => 3) [1] [2]) [(0, .held .all [2])] [(0, .stated)] [] = .red := by decide

/-- The side condition on the order that V2 needs holds of every order built by `evLe`. -/
theorem evLe_unchecked {α size} {aLe : α → α → Bool} (m : Ev α) (h : evLe size aLe m .unchecked = true) :
    m = .unchecked ∨ ∃ w, m = .refuted w := by
  cases m <;> simp_all [evLe]

/-- V1 for the order the page uses, `⊑_Π` as written. -/
theorem v1_page (size AV AP) : V1 (piLe size AV AP) (verdict (piLe size AV AP)) :=
  v1 fun _ _ _ h h' => piLe_trans h h'

/-- V2, repaired, for the order the page uses. -/
theorem v2_page_fixed (size AV AP) : V2fixed (piLe size AV AP) (verdict (piLe size AV AP)) :=
  v2_fixed (fun _ _ _ h h' => piLe_trans h h') (by
    intro m h
    simp only [piLe, plainLe, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact evLe_unchecked m h
    · simp [evLe] at h)

/-- 6.6, second row of the worked example, run under the order as written: a law is owed at
`sampled(1000)` and the only record is `verified`. The page says satisfied; the function says red. -/
theorem worked_example_is_red :
    verdict (piLe (fun _ => 3) [1] [2]) [(0, .held (.sampled 1000 0) [])] [(0, .held .all [1])] [] = .red := by
  decide

/-- What the first repair of this page still allowed: a run in which everything owed is waived is green with no record
at all. The first repair itself is beside its controls, in `P06Wrong`. -/
theorem only_waivers_is_green (P) : verdict (atLeast P) [(0, .unchecked), (1, .unchecked)] [] [] = .green := by
  simp [verdict, sat, ref]

end Spec3.Verdict

/-! # Part B: the verdict of 3.0 -/
namespace Spec3.Judge

/-- The record says that its claim is false. -/
def Record.Refutes (r : Record) (c : Claim) : Prop := r.job.claim = c ∧ ∃ w, r.ev = .refuted w

/-- **An obligation is satisfied**: no record refutes the claim; and if the minimum is a `need`, one record about the
claim is enough for it. -/
def Sat (R : List Record) (c : Claim) (m : Min) : Prop :=
  (∀ r ∈ R, ¬ r.Refutes c) ∧ (m = .waived ∨ m = .structural ∨ ∃ r ∈ R, r.job.claim = c ∧ Meets r.ev m)

/-- **What green means**, in five conditions. -/
structure Green (obs : List Ob) (J : Plan) (R : List Record) (X : List Err) : Prop where
  /-- there was no error -/
  noError : X = []
  /-- every required job came to a conclusion -/
  allConcluded : ∀ j ∈ J, ∃ r ∈ R, r.job = j
  /-- and to one only -/
  oneConclusion : ∀ r ∈ R, ∀ r' ∈ R, r.job = r'.job → r.ev = r'.ev
  /-- something was asked for that was not waived -/
  somethingAsked : ∃ c m, (c, m) ∈ obs ∧ m ≠ .waived
  /-- everything owed is satisfied -/
  allSatisfied : ∀ c m, (c, m) ∈ obs → Sat R c m

/-- The specification of a judge: green exactly when the five conditions hold. -/
def Spec (v : JudgeFn) : Prop := ∀ obs J R X, v obs J R X = .green ↔ Green obs J R X

theorem refutes_iff {R : List Record} {c : Claim} : refutes R c = true ↔ ∃ r ∈ R, r.Refutes c := by
  simp only [refutes, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Record.Refutes]
  refine exists_congr fun r => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  cases r.ev <;> simp

theorem sat_iff {R : List Record} {c : Claim} {m : Min} : sat R (c, m) = true ↔ Sat R c m := by
  simp only [sat, Sat, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, refutes_iff, not_exists, not_and]
  refine and_congr Iff.rfl ?_
  cases m with
  | waived => simp
  | structural => simp
  | need k b a => simp [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, ← meets_iff]

/-- **The judge is the specification.** -/
theorem judge_spec : Spec judge := by
  intro obs J R X
  have h1 : concluded J R = true ↔ ∀ j ∈ J, ∃ r ∈ R, r.job = j := by simp [concluded]
  have h2 : agree R = true ↔ ∀ r ∈ R, ∀ r' ∈ R, r.job = r'.job → r.ev = r'.ev := by
    simp only [agree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
    refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun r' => forall_congr' fun _ => ?_
    by_cases h : r.job = r'.job <;> simp [h]
  have h3 : asked obs = true ↔ ∃ c m, (c, m) ∈ obs ∧ m ≠ .waived := by simp [asked]
  have h4 : obs.all (sat R) = true ↔ ∀ c m, (c, m) ∈ obs → Sat R c m := by
    simp only [List.all_eq_true, Prod.forall, sat_iff]
  simp only [judge, ite_eq_left_iff, reduceCtorEq, imp_false, Classical.not_not, Bool.and_eq_true,
    List.isEmpty_iff, h1, h2, h3, h4]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩⟩

theorem green_or_red (c : Color) : c ≠ .green ↔ c = .red := by cases c <;> simp

/-- **The specification has one solution.** -/
theorem spec_unique {v v' : JudgeFn} (h : Spec v) (h' : Spec v') : v = v' := by
  funext obs J R X
  have := (h obs J R X).trans (h' obs J R X).symm
  cases h1 : v obs J R X <;> cases h2 : v' obs J R X <;> simp_all

/-- So one input on which a function differs from the judge rejects it. -/
theorem not_spec {v : JudgeFn} (obs J R X) (h : v obs J R X ≠ judge obs J R X) : ¬ Spec v := fun hs =>
  h (by rw [spec_unique hs judge_spec])

theorem red_iff {obs J R X} : judge obs J R X = .red ↔ ¬ Green obs J R X := by
  rw [← green_or_red, Ne, judge_spec]

/-! ## The laws

Each is about the judge, and by `spec_unique` about every function that meets the specification. -/

/-- **V1. Stronger evidence never turns green into red.** In the new records every record that held has one at least as
strong about the same claim, no claim is refuted that was not, every required job is concluded, and no job has two
conclusions. -/
theorem V1 {obs J R R' X}
    (stronger : ∀ r ∈ R, (∀ c, ¬ r.Refutes c) → ∃ r' ∈ R', r'.job.claim = r.job.claim ∧ evLe r.ev r'.ev = true)
    (noNew : ∀ r' ∈ R', ∀ c, r'.Refutes c → ∃ r ∈ R, r.Refutes c)
    (concluded : ∀ j ∈ J, ∃ r' ∈ R', r'.job = j)
    (one : ∀ r ∈ R', ∀ r' ∈ R', r.job = r'.job → r.ev = r'.ev)
    (h : judge obs J R X = .green) : judge obs J R' X = .green := by
  rw [judge_spec] at h ⊢
  refine ⟨h.noError, concluded, one, h.somethingAsked, fun c m hm => ?_⟩
  obtain ⟨h1, h2⟩ := h.allSatisfied c m hm
  refine ⟨fun r' hr' hw => ?_, h2.imp id (Or.imp id ?_)⟩
  · obtain ⟨r, hr, hw⟩ := noNew r' hr' c hw
    exact h1 r hr hw
  · rintro ⟨r, hr, hc, hm⟩
    have hp : ∀ c, ¬ r.Refutes c := by
      rintro c ⟨_, w, hw⟩
      obtain ⟨_, _, _, _, _, _, he, _⟩ := hm
      rw [hw] at he; cases he
    obtain ⟨r', hr', hc', hl⟩ := stronger r hr hp
    exact ⟨r', hr', hc'.trans hc, meets_iff.1 (meets_mono hl (meets_iff.2 hm))⟩

/-- **V2. Owing more never turns red into green.** Something was owed before that was not waived, every old obligation
has one for the same claim with a minimum at least as high, and no required job went away. -/
theorem V2 {obs obs' J J' R X} (asked : ∃ c m, (c, m) ∈ obs ∧ m ≠ .waived)
    (higher : ∀ c m, (c, m) ∈ obs → ∃ m', (c, m') ∈ obs' ∧ m.le m' = true) (jobs : J ⊆ J')
    (h : judge obs' J' R X = .green) : judge obs J R X = .green := by
  rw [judge_spec] at h ⊢
  refine ⟨h.noError, fun j hj => h.allConcluded j (jobs hj), h.oneConclusion, asked, fun c m hm => ?_⟩
  obtain ⟨m', hm', hl⟩ := higher c m hm
  obtain ⟨h1, h2⟩ := h.allSatisfied c m' hm'
  refine ⟨h1, ?_⟩
  cases m with
  | waived => exact .inl rfl
  | structural => exact .inr (.inl rfl)
  | need k b a =>
    rcases h2 with rfl | rfl | ⟨r, hr, hc, he⟩
    · cases hl
    · cases hl
    · exact .inr (.inr ⟨r, hr, hc, meets_iff.1 (meets_anti hl (meets_iff.2 he))⟩)

/-- **V3. A run that asked for nothing is red**: nothing was owed, or everything owed was waived. -/
theorem V3 {obs J R X} (h : ∀ c m, (c, m) ∈ obs → m = .waived) : judge obs J R X = .red := by
  rw [red_iff]; rintro ⟨_, _, _, ⟨c, m, hm, hw⟩, _⟩; exact hw (h c m hm)

/-- **V4. Silence is not success**: a `need` without a record about its claim is red. -/
theorem V4 {obs J R X c k b a} (hm : (c, Min.need k b a) ∈ obs) (silent : ∀ r ∈ R, r.job.claim ≠ c) :
    judge obs J R X = .red := by
  rw [red_iff]; intro h
  rcases (h.allSatisfied _ _ hm).2 with h | h | ⟨r, hr, hc, _⟩
  · cases h
  · cases h
  · exact silent r hr hc

/-- **V5. One counterexample outweighs any number of passes**, also for a claim that is waived. -/
theorem V5 {obs J R X c m r} (hm : (c, m) ∈ obs) (hr : r ∈ R) (hw : r.Refutes c) : judge obs J R X = .red := by
  rw [red_iff]; intro h; exact (h.allSatisfied _ _ hm).1 r hr hw

/-- **V6. An error never helps**: with one the run is red, and with fewer a green run stays green. -/
theorem V6 {obs J R X} : (X ≠ [] → judge obs J R X = .red) ∧
    (∀ X', X' ⊆ X → judge obs J R X = .green → judge obs J R X' = .green) := by
  refine ⟨fun hX => red_iff.2 fun h => hX h.noError, fun X' hs h => ?_⟩
  rw [judge_spec] at h ⊢
  obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  exact ⟨List.subset_nil.1 hs, h2, h3, h4, h5⟩

/-- **V7. Nothing else is asked**: when the five conditions hold the run is green. -/
theorem V7 {obs J R X} (h : Green obs J R X) : judge obs J R X = .green := (judge_spec _ _ _ _).2 h

/-- **V8. Each minimum is met at its own strength**: if no record about a claim covers the points owed, by an admitted
base, under allowed assumptions, the run is red. -/
theorem V8 {obs J R X c k b a} (hm : (c, Min.need k b a) ∈ obs)
    (weak : ∀ r ∈ R, r.job.claim = c → ¬ Meets r.ev (.need k b a)) : judge obs J R X = .red := by
  rw [red_iff]; intro h
  rcases (h.allSatisfied _ _ hm).2 with h | h | ⟨r, hr, hc, he⟩
  · cases h
  · cases h
  · exact weak r hr hc he

/-- **V9. A required job without a conclusion is red**, whatever else was shown. -/
theorem V9 {obs J R X j} (hj : j ∈ J) (missing : ∀ r ∈ R, r.job ≠ j) : judge obs J R X = .red := by
  rw [red_iff]; intro h
  obtain ⟨r, hr, e⟩ := h.allConcluded j hj
  exact missing r hr e

/-- **V10. Two different conclusions of one job are red.** -/
theorem V10 {obs J R X r r'} (hr : r ∈ R) (hr' : r' ∈ R) (same : r.job = r'.job) (differ : r.ev ≠ r'.ev) :
    judge obs J R X = .red := by
  rw [red_iff]; intro h; exact differ (h.oneConclusion r hr r' hr' same)

/-- A run in which everything owed is waived has shown nothing, and is red. -/
theorem only_waivers_is_red (c c' : Claim) (J R X) : judge [(c, .waived), (c', .waived)] J R X = .red :=
  V3 fun _ _ h => by simp at h; rcases h with h | h <;> exact h.2

/-- What is satisfied at a minimum is satisfied at every lower one. -/
theorem sat_lower {R : List Record} {c : Claim} {low high : Min} (l : low.le high = true) (h : Sat R c high) : Sat R c low := by
  refine ⟨h.1, ?_⟩
  cases low with
  | waived => exact .inl rfl
  | structural => exact .inr (.inl rfl)
  | need k b a =>
    rcases h.2 with h | h | ⟨r, hr, e, h⟩
    · rw [h] at l; cases l
    · rw [h] at l; cases l
    · exact .inr (.inr ⟨r, hr, e, meets_iff.1 (meets_anti l (meets_iff.2 h))⟩)

/-! ## What a run did not see met -/

/-- The job has a conclusion, and no two that differ. -/
def Answered (R : List Record) (j : Job) : Prop :=
  (∃ r ∈ R, r.job = j) ∧ ∀ r ∈ R, ∀ r' ∈ R, r.job = j → r'.job = j → r.ev = r'.ev

/-- Every required job about this claim is answered. -/
def Decided (J : Plan) (R : List Record) (c : Claim) : Prop := ∀ j ∈ J, j.claim = c → Answered R j

theorem answered_iff {R : List Record} {j : Job} : answered R j = true ↔ Answered R j := by
  simp only [answered, Answered, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  refine and_congr Iff.rfl ?_
  refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun r' => forall_congr' fun _ => ?_
  rw [Decidable.imp_iff_not_or, Decidable.imp_iff_not_or, or_assoc]

theorem decided_iff {J : Plan} {R : List Record} {c : Claim} : decided J R c = true ↔ Decided J R c := by
  simp only [decided, Decided, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, answered_iff]
  exact forall_congr' fun j => forall_congr' fun _ => Decidable.imp_iff_not_or.symm

/-- **Nothing that was not met is left out, and nothing else is in the list.** An entry is there exactly when its claim is
owed, and it is a counterexample that a record has; or a required job about the claim that is not answered; or there is neither,
and the claim is not satisfied. -/
theorem failures_exact {obs : List Ob} {J : Plan} {R : List Record} {c : Claim} {f : Failure} : (c, f) ∈ failures obs J R ↔
    ∃ m, (c, m) ∈ obs ∧ ((∃ w, f = .refuted w ∧ ∃ r ∈ R, r.job.claim = c ∧ r.ev = .refuted w) ∨
      (∃ k, f = .unanswered k ∧ ⟨c, k⟩ ∈ J ∧ ¬ Answered R ⟨c, k⟩) ∨
      (f = .unmet ∧ (∀ r ∈ R, ¬ r.Refutes c) ∧ Decided J R c ∧ ¬ Sat R c m)) := by
  simp only [failures, List.mem_flatMap, Prod.exists, List.mem_append]
  constructor
  · rintro ⟨c', m, hm, (h | h) | h⟩
    · obtain ⟨r, hr, h⟩ := List.mem_filterMap.1 h
      split at h
      · rename_i w hw
        split at h <;> cases h
        rename_i hc
        exact ⟨m, hm, .inl ⟨w, rfl, r, hr, hc, hw⟩⟩
      · cases h
    · obtain ⟨j, hj, h⟩ := List.mem_filterMap.1 h
      split at h <;> cases h
      rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, answered_iff] at hc
      obtain ⟨rfl, ha⟩ := hc
      exact ⟨m, hm, .inr (.inl ⟨j.task, rfl, hj, ha⟩)⟩
    · split at h
      · rename_i hs
        cases List.mem_singleton.1 h
        simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, sat_iff, decided_iff] at hs
        exact ⟨m, hm, .inr (.inr ⟨rfl, fun r hr hw => hs.1.1 (refutes_iff.2 ⟨r, hr, hw⟩), hs.1.2, hs.2⟩)⟩
      · cases h
  · rintro ⟨m, hm, h⟩
    refine ⟨c, m, hm, ?_⟩
    rcases h with ⟨w, rfl, r, hr, hc, hw⟩ | ⟨k, rfl, hj, ha⟩ | ⟨rfl, hn, hd, hs⟩
    · exact .inl (.inl (List.mem_filterMap.2 ⟨r, hr, by simp [hw, hc]⟩))
    · refine .inl (.inr (List.mem_filterMap.2 ⟨_, hj, ?_⟩))
      have : answered R ⟨c, k⟩ = false := by rw [← Bool.not_eq_true, answered_iff]; exact ha
      simp [this]
    · refine .inr ?_
      rw [ite_eq_left]
      · exact List.mem_singleton.2 rfl
      simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, sat_iff, decided_iff]
      exact ⟨⟨fun h => by obtain ⟨r, hr, hw⟩ := refutes_iff.1 h; exact hn r hr hw, hd⟩, hs⟩

/-- **A green run leaves nothing.** -/
theorem green_leaves_nothing {obs J R X} (h : judge obs J R X = .green) : failures obs J R = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨c, f⟩ hf
  have g := (judge_spec _ _ _ _).1 h
  obtain ⟨m, hm, hf⟩ := failures_exact.1 hf
  have hs := g.allSatisfied c m hm
  rcases hf with ⟨w, _, r, hr, hc, hw⟩ | ⟨k, _, hj, ha⟩ | ⟨_, _, _, hn⟩
  · exact hs.1 r hr ⟨hc, w, hw⟩
  · exact ha ⟨g.allConcluded _ hj, fun r hr r' hr' e e' => g.oneConclusion r hr r' hr' (e.trans e'.symm)⟩
  · exact hn hs

/-- **A run is green when it has no error, asked for something and leaves nothing**, and in no other case. So the colour and the
list come from one thing. It holds where each job is about a claim that is owed, and each record answers a job. -/
theorem green_iff_nothing_left {obs J R X} (jobs : ∀ j ∈ J, ∃ m, (j.claim, m) ∈ obs) (records : ∀ r ∈ R, r.job ∈ J) :
    judge obs J R X = .green ↔ X = [] ∧ asked obs = true ∧ failures obs J R = [] := by
  refine ⟨fun h => ?_, fun ⟨hX, ha, hf⟩ => ?_⟩
  · have g := (judge_spec _ _ _ _).1 h
    obtain ⟨c, m, hm, hw⟩ := g.somethingAsked
    exact ⟨g.noError, List.any_eq_true.2 ⟨(c, m), hm, by simpa using hw⟩, green_leaves_nothing h⟩
  have no : ∀ {c f}, (c, f) ∉ failures obs J R := by rw [hf]; exact List.not_mem_nil
  have answers : ∀ j ∈ J, Answered R j := fun j hj => Classical.byContradiction fun h =>
    have ⟨m, hm⟩ := jobs j hj
    no (failures_exact.2 ⟨m, hm, .inr (.inl ⟨j.task, rfl, hj, h⟩)⟩)
  refine (judge_spec _ _ _ _).2 ⟨hX, fun j hj => (answers j hj).1,
    fun r hr r' hr' e => (answers _ (records r hr)).2 r hr r' hr' rfl e.symm, ?_, fun c m hm => ?_⟩
  · obtain ⟨⟨c, m⟩, hm, hw⟩ := List.any_eq_true.1 ha
    exact ⟨c, m, hm, by simpa using hw⟩
  · refine Classical.byContradiction fun hs => ?_
    by_cases h : ∃ r ∈ R, r.Refutes c
    · obtain ⟨r, hr, hc, x, hx⟩ := h
      exact no (failures_exact.2 ⟨m, hm, .inl ⟨x, rfl, r, hr, hc, hx⟩⟩)
    · exact no (failures_exact.2 ⟨m, hm, .inr (.inr ⟨rfl, fun r hr hw => h ⟨r, hr, hw⟩, fun j hj _ => answers j hj, hs⟩)⟩)

/-! ## What a result says of what was not checked -/

/-- **A function that owes nothing is named, and no other one is.** -/
theorem unchecked_exact {functions : List Nat} {about : Claim → Nat} {obs : List Ob} {f : Nat} :
    f ∈ unchecked functions about obs ↔ f ∈ functions ∧ ∀ c m, (c, m) ∈ obs → about c = f → m = .waived := by
  simp only [unchecked, List.mem_filter, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, Prod.forall]
  exact and_congr Iff.rfl (forall_congr' fun c => forall_congr' fun m => forall_congr' fun _ => Decidable.imp_iff_not_or.symm)

/-- **Countermodel: a result that gives numbers.** Two trees have the functions 1 and 2, and one structural claim. In the one it is
about the function 1, and in the other about 2. Each number of the two results is the same: functions, claims, structural
claims, functions that owe nothing. Another function was left unchecked. -/
theorem numbers_do_not_name : ∃ (functions : List Nat) (about about' : Claim → Nat) (obs : List Ob),
    judge obs [] [] [] = .green ∧ (unchecked functions about obs).length = (unchecked functions about' obs).length ∧
      unchecked functions about obs ≠ unchecked functions about' obs :=
  ⟨[1, 2], fun _ => 1, fun _ => 2, [(0, .structural)], by decide⟩

/-! ## The plan -/

theorem mem_plan {tasks obs again j} : j ∈ plan tasks obs again ↔
    (∃ k b a, (j.claim, Min.need k b a) ∈ obs ∧ j.task ∈ tasks j.claim (.need k b a)) ∨ j ∈ again := by
  simp only [plan, List.mem_append, List.mem_flatMap, Prod.exists]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨c, m, hm, hj⟩
    cases m <;> simp only [List.mem_map, List.not_mem_nil] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    exact ⟨_, _, _, hm, ht⟩
  · rintro ⟨k, b, a, hm, ht⟩
    exact ⟨_, _, hm, List.mem_map.2 ⟨j.task, ht, rfl⟩⟩

/-- **The plan has exactly the jobs that the table gives to what is needed, and those that are asked for again.** Tasks
that differ in any part are different jobs. -/
theorem plan_exact {tasks obs again c t} : (⟨c, t⟩ : Job) ∈ plan tasks obs again ↔
    (∃ k b a, (c, Min.need k b a) ∈ obs ∧ t ∈ tasks c (.need k b a)) ∨ ⟨c, t⟩ ∈ again := mem_plan

/-- More obligations, or more to run again, never take a job away. -/
theorem plan_mono {tasks : Claim → Min → List Task} {obs obs' : List Ob} {again again' : List Job} (h : obs ⊆ obs')
    (h' : again ⊆ again') : plan tasks obs again ⊆ plan tasks obs' again' := fun _ hj =>
  mem_plan.2 ((mem_plan.1 hj).imp (fun ⟨k, b, a, hm, ht⟩ => ⟨k, b, a, h hm, ht⟩) (h' ·))

/-- Where no claim needs an engine and nothing is to be run again, no job is required. -/
theorem plan_nil {tasks : Claim → Min → List Task} {obs : List Ob}
    (h : ∀ c m, (c, m) ∈ obs → m = .waived ∨ m = .structural) : plan tasks obs [] = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro j hj
  rcases mem_plan.1 hj with ⟨k, b, a, hm, _⟩ | h
  · rcases h _ _ hm with h | h <;> cases h
  · cases h

/-! ## Which records reach the judge -/

/-- A record that may be believed: its job is required in this run; it was made for the input the job has now; it was
written in this run, or read from a cache that this run reads, and then it is neither a fresh draw nor a replay; and if
it says the claim held, then on no point outside the job's, by the job's base, and naming every assumption that comes with the job. -/
structure Valid (run : Run) (f : Found) : Prop where
  required : f.record.job ∈ run.plan
  sameInput : f.key = run.key f.record.job
  source : f.nonce = run.nonce ∨ (run.cache = true ∧ f.record.job.task.purpose = .evidence)
  noMore : ∀ k b a, f.record.ev = .held k b a →
    (∀ x, k.Has x → (run.grant f.record.job).cover.Has x) ∧ b = (run.grant f.record.job).base ∧
      (run.grant f.record.job).assumes ⊆ a

theorem valid_iff {run : Run} {f : Found} : run.valid f = true ↔ Valid run f := by
  have h : evLe f.record.ev (run.grant f.record.job).ev = true ↔ ∀ k b a, f.record.ev = .held k b a →
      (∀ x, k.Has x → (run.grant f.record.job).cover.Has x) ∧ b = (run.grant f.record.job).base ∧
        (run.grant f.record.job).assumes ⊆ a := by
    cases he : f.record.ev with
    | refuted w => simp [Grant.ev, evLe]
    | held k b a =>
      rw [Grant.ev, evLe_held_iff]
      exact ⟨fun h _ _ _ e => by cases e; exact h, fun h => h _ _ _ rfl⟩
  simp only [Run.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, h]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

theorem mem_admit {run : Run} {found : List Found} {r : Record} :
    r ∈ run.admit found ↔ ∃ f ∈ found, Valid run f ∧ f.record = r := by
  simp [Run.admit, valid_iff, and_assoc]

/-- **A run is judged on the records that may be believed, and on no others.** -/
theorem run_spec {run : Run} {obs found X} : run.judge obs found X = .green ↔
    ∃ R : List Record, (∀ r, r ∈ R ↔ ∃ f ∈ found, Valid run f ∧ f.record = r) ∧ Green obs run.plan R X := by
  constructor
  · exact fun h => ⟨run.admit found, fun _ => mem_admit, (judge_spec _ _ _ _).1 h⟩
  · rintro ⟨R, hR, h⟩
    have hm : ∀ r, r ∈ R ↔ r ∈ run.admit found := fun r => (hR r).trans mem_admit.symm
    refine (judge_spec _ _ _ _).2 ⟨h.noError, fun j hj => ?_, fun r hr r' hr' => ?_, h.somethingAsked, fun c m ho => ?_⟩
    · obtain ⟨r, hr, e⟩ := h.allConcluded j hj; exact ⟨r, (hm r).1 hr, e⟩
    · exact h.oneConclusion r ((hm r).2 hr) r' ((hm r').2 hr')
    · obtain ⟨h1, h2⟩ := h.allSatisfied c m ho
      refine ⟨fun r hr => h1 r ((hm r).2 hr), h2.imp id (Or.imp id ?_)⟩
      rintro ⟨r, hr, e⟩; exact ⟨r, (hm r).1 hr, e⟩

/-- Every admitted record is about a claim that is owed, when the plan was made from what is owed and what is run again
is about such a claim. -/
theorem admitted_is_owed {run : Run} {tasks obs again found r} (hp : run.plan = plan tasks obs again)
    (ha : ∀ j ∈ again, ∃ m, (j.claim, m) ∈ obs) (h : r ∈ run.admit found) : ∃ m, (r.job.claim, m) ∈ obs := by
  obtain ⟨f, _, hv, rfl⟩ := mem_admit.1 h
  rcases mem_plan.1 (hp ▸ hv.required) with ⟨k, b, a, hm, _⟩ | h
  · exact ⟨_, hm⟩
  · exact ha _ h

/-- A record never shows more than its job could: what it meets, its job's best result meets. -/
theorem admitted_meets {run : Run} {found r m} (h : r ∈ run.admit found) (hm : meets r.ev m = true) :
    meets (run.grant r.job).ev m = true := by
  obtain ⟨f, _, hv, rfl⟩ := mem_admit.1 h
  have := valid_iff.2 hv
  simp only [Run.valid, Bool.and_eq_true] at this
  exact meets_mono this.2 hm

/-! ## The worked example of page 6 -/

namespace Example

/-- The claims: 1 the budget of the crate; 2 `is_live` returns; 3 the law of `is_live`; 4 its outcome `true`; 5 its
outcome `false`; 6 its law leaves it no choice; 7 `free_slot` has a law; 8 the law of `free_slot`. -/
def law : Claim := 3

/-- A thousand draws are written as three here: the sequence 10, 11, 12. -/
def draws : Cov := sampled (· + 10) 2
def owedSample : Min := .need draws Strength.sampled.admits (.of [])
/-- One committed case is owed for each outcome: input 20 for `true`, and 21 for `false`. -/
def case (c : Claim) : Cov := .of [c + 16] (by simp)
def owedCase (c : Claim) : Min := .need (case c) Strength.sampled.admits (.of [])
/-- What the sampler covers for a claim. -/
def runs (c : Claim) : Cov := if c = 4 ∨ c = 5 then case c else draws

/-- Issuer 100 is the sampler and 200 the verifier. -/
def sampling : Task := ⟨100, 0, 0, .evidence⟩
def verifying : Task := ⟨200, 0, 0, .evidence⟩
def tasks (c : Claim) (_ : Min) : List Task := if c = law then [sampling, verifying] else [sampling]

def owed : List Ob := [(1, .structural), (2, .structural), (3, owedSample), (4, owedCase 4), (5, owedCase 5),
  (6, .structural), (7, .structural), (8, owedSample)]

def run : Run where
  nonce := 41
  cache := true
  plan := plan tasks owed []
  key j := j.claim
  grant j := if j.task = verifying then ⟨.all, Base.verifier, .of []⟩ else ⟨runs j.claim, Base.sampler, .of []⟩

def sampledNow (c : Claim) : Found := ⟨⟨⟨c, sampling⟩, .held (runs c) Base.sampler (.of [])⟩, c, 41⟩
/-- The verifier's record is from an earlier run, number 40. -/
def verifiedBefore : Found := ⟨⟨⟨law, verifying⟩, .held .all Base.verifier (.of [])⟩, 3, 40⟩
def found : List Found := verifiedBefore :: [3, 4, 5, 8].map sampledNow

end Example

open Example in
/-- **The worked example is green**, with one record of each kind: of this run and from the cache. Without the record
of the verifier's job it is red, although the sampler's record meets the minimum. It is red without the record for the
law of `free_slot`; when the verifier's record is for an older input, and so is dropped; and with the error that the
derivation gives when `free_slot` has no law at all. -/
theorem worked_example_green :
    run.judge owed found [] = .green ∧
    run.judge owed (found.drop 1) [] = .red ∧
    run.judge owed (found.take 4) [] = .red ∧
    run.judge owed ({ verifiedBefore with key := 9 } :: found.drop 1) [] = .red ∧
    run.judge owed found [1] = .red := by decide

open Example in
/-- The second row of the first worked example: a minimum of `sampled` is met by the verifier's record alone. -/
theorem verified_meets_sampled : meets (.held .all Base.verifier (.of [])) owedSample = true := by decide

end Spec3.Judge
