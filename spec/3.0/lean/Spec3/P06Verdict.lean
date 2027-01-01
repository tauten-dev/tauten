import Spec3.P04Evidence
/-!
# Page 6: the verdict

Part A is the page as written: `ref`, `H`, `sat`, `verdict`, and V1 to V6, over any order on evidence.
Part B is the proposal: minimums that cannot be refutations, the pointwise order of `P04Evidence`, and the
exact specification; the six laws follow from it, and it has one solution.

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

/-! ## Part B: the proposal -/

/-- A minimum: a waiver, `stated`, or held evidence. It cannot be a refutation. -/
inductive Min where
  | waived
  | stated
  | held (k : Cov) (t : Trust)
deriving DecidableEq, Repr

/-- Evidence `e` meets minimum `m`. Written out, without the executable comparison. -/
def Meets (P : Policy) : Min → Evidence → Prop
  | .stated, .stated | .stated, .held _ _ => True
  | .held k t, .held k' t' => CovLe P.size k k' ∧ P.rank t.base t'.base = true ∧ t'.extra ⊆ t.extra
  | _, _ => False

/-- `sat(c, m)` of the proposal. -/
def Sat (P : Policy) (R : List (Rec Trust)) (c : Claim) (m : Min) : Prop :=
  (∀ w, (c, .refuted w) ∉ R) ∧ (m = .waived ∨ ∃ e, (c, e) ∈ R ∧ Meets P m e)

abbrev VFn := List (Claim × Min) → List (Rec Trust) → List Err → Color

/-- **The exact specification of the verdict.** -/
def Spec (P : Policy) (v : VFn) : Prop :=
  ∀ Ob R X, v Ob R X = .green ↔ X = [] ∧ Ob ≠ [] ∧ ∀ c m, (c, m) ∈ Ob → Sat P R c m

def Min.ev : Min → Evidence
  | .waived => .unchecked
  | .stated => .stated
  | .held k t => .held k t

/-- The executable function: the page's, on the pointwise order. -/
def verdictR (P : Policy) : VFn := fun Ob R X => verdict (atLeast P) (Ob.map fun o => (o.1, o.2.ev)) R X

theorem meets_iff {P m e} : Meets P m e ↔
    m ≠ .waived ∧ shown e = true ∧ atLeast P m.ev e = true := by
  cases m <;> cases e <;> simp [Meets, shown, Min.ev, atLeast, evLe, trustLe, asmLe_iff, covLe_iff]

theorem verdictR_spec (P) : Spec P (verdictR P) := by
  intro Ob R X
  have key : ∀ c m, sat (atLeast P) R c (Min.ev m) = true ↔ Sat P R c m := by
    intro c m
    rw [sat_iff, Sat]
    refine and_congr Iff.rfl ?_
    by_cases hw : m = .waived
    · subst hw; simp [Min.ev]
    · have : m.ev ≠ .unchecked := by cases m <;> simp_all [Min.ev]
      simp [hw, this, meets_iff]
  rw [verdictR, verdict_green_iff]
  refine and_congr Iff.rfl (and_congr (by simp) ⟨fun h c m hm => ?_, fun h c m hm => ?_⟩)
  · exact (key c m).1 (h c m.ev (List.mem_map.2 ⟨(c, m), hm, rfl⟩))
  · obtain ⟨⟨c', m'⟩, hm', h'⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact (key c' m').2 (h c' m' hm')

/-- The specification determines the function. -/
theorem spec_unique {P v v'} (h : Spec P v) (h' : Spec P v') : v = v' := by
  funext Ob R X
  have := (h Ob R X).trans (h' Ob R X).symm
  cases h1 : v Ob R X <;> cases h2 : v' Ob R X <;> simp_all

/-- So one input on which a function differs from `verdictR` rejects it. -/
theorem not_spec {P v} (Ob R X) (h : v Ob R X ≠ verdictR P Ob R X) : ¬ Spec P v := fun hs =>
  h (by rw [spec_unique hs (verdictR_spec P)])

theorem meets_trans {P m e e'} (h : Meets P m e) (h' : atLeast P e e' = true) : Meets P m e' := by
  rw [meets_iff] at h ⊢
  refine ⟨h.1, ?_, atLeast_trans h.2.2 h'⟩
  have h2 := h.2.1
  cases e <;> cases e' <;> simp_all [shown, atLeast, evLe]

/-- `m ≤ m'` between minimums. -/
def Min.le (P : Policy) (m m' : Min) : Prop := atLeast P m.ev m'.ev = true

/-- With refutations gone from the type, only a waiver can be raised to a waiver. -/
theorem Min.le_waived {P m} (h : Min.le P m .waived) : m = .waived := by
  cases m <;> simp_all [Min.le, Min.ev, atLeast, evLe]

section Corollaries
variable {P : Policy} {v : VFn} (hs : Spec P v)
include hs

/-- V1 from the specification, with the weaker hypothesis on refutations. -/
theorem V1' {Ob R R' X}
    (hpos : ∀ c e, (c, e) ∈ R → shown e = true → ∃ e', (c, e') ∈ R' ∧ atLeast P e e' = true)
    (href : ∀ c w, (c, .refuted w) ∈ R' → ∃ w', (c, .refuted w') ∈ R) :
    (v Ob R X).le (v Ob R' X) := by
  intro h
  rw [hs] at h ⊢
  refine ⟨h.1, h.2.1, fun c m hm => ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2 c m hm
  refine ⟨fun w hw => (href c w hw).elim h1, h2.imp id ?_⟩
  rintro ⟨e, he, hme⟩
  obtain ⟨e', he', hl⟩ := hpos c e he (meets_iff.1 hme).2.1
  exact ⟨e', he', meets_trans hme hl⟩

/-- V2 from the specification: something was owed, and every obligation is kept at least as high. -/
theorem V2' {Ob Ob' R X} (hne : Ob ≠ [])
    (hh : ∀ c m, (c, m) ∈ Ob → ∃ m', (c, m') ∈ Ob' ∧ Min.le P m m') : (v Ob' R X).le (v Ob R X) := by
  intro h
  rw [hs] at h ⊢
  refine ⟨h.1, hne, fun c m hm => ?_⟩
  obtain ⟨m', hm', hl⟩ := hh c m hm
  obtain ⟨h1, h2⟩ := h.2.2 c m' hm'
  refine ⟨h1, ?_⟩
  by_cases hw : m = .waived
  · exact .inl hw
  · right
    rcases h2 with rfl | ⟨e, he, hme⟩
    · exact absurd (Min.le_waived hl) hw
    · rw [meets_iff] at hme
      exact ⟨e, he, meets_iff.2 ⟨hw, hme.2.1, atLeast_trans hl hme.2.2⟩⟩

theorem V3' (R X) : v [] R X = .red := by
  rw [← Color.not_green, Ne, hs]; simp

theorem V4' {Ob R X c m} (hno : ∀ e, (c, e) ∉ R) (hm : (c, m) ∈ Ob) (hw : m ≠ .waived) :
    v Ob R X = .red := by
  rw [← Color.not_green, Ne, hs]
  rintro ⟨_, _, h⟩
  rcases (h c m hm).2 with h | ⟨e, he, _⟩
  · exact hw h
  · exact hno e he

theorem V5' {Ob R X c m w} (hm : (c, m) ∈ Ob) (hr : (c, .refuted w) ∈ R) : v Ob R X = .red := by
  rw [← Color.not_green, Ne, hs]
  rintro ⟨_, _, h⟩
  exact (h c m hm).1 w hr

theorem V6' {Ob R X} (hX : X ≠ []) : v Ob R X = .red := by
  rw [← Color.not_green, Ne, hs]; exact fun h => hX h.1

/-- Enough strength gives green. -/
theorem V7' {Ob R} (hne : Ob ≠ []) (h : ∀ c m, (c, m) ∈ Ob → Sat P R c m) : v Ob R [] = .green :=
  (hs _ _ _).2 ⟨rfl, hne, h⟩

/-- And what no law of the page states: green means each minimum was met at its own strength. -/
theorem V8' {Ob R X c k t} (h : v Ob R X = .green) (hm : (c, Min.held k t) ∈ Ob) :
    ∃ k' t', (c, Ev.held k' t') ∈ R ∧ CovLe P.size k k' ∧ P.rank t.base t'.base = true ∧
      t'.extra ⊆ t.extra := by
  obtain ⟨_, h | ⟨e, he, hme⟩⟩ := ((hs _ _ _).1 h).2.2 c _ hm
  · cases h
  · cases e <;> simp only [Meets] at hme
    exact ⟨_, _, he, hme⟩

end Corollaries

/-- What the specification still allows: a run in which everything owed is waived is green with no record
at all. Whether that is wanted is a question for the design, not for the function. -/
theorem only_waivers_is_green (P) : verdictR P [(0, .waived), (1, .waived)] [] [] = .green := by
  simp [verdictR, verdict, sat, ref, Min.ev]

end Spec3.Verdict
