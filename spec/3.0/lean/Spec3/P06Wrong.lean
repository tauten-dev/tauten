import Spec3.P06Verdict
/-!
# Wrong implementations of the verdict, of the comparison of evidence, and of the validity of a record

Each is what a hurried or dishonest author could write. Each theorem gives an input on which it differs
from the specification, so the repaired specification rejects it. `admitted_by_six` shows which of them
the six laws of the page let through even with V2 repaired.

The first part is about the first repair, which stands here with them. The second, `Spec3.Judge.Wrong`, has the same wrong
functions and new ones against the judge of 3.0, and countermodels to an earlier form of its plan and of its laws.
-/
namespace Spec3.Verdict.Wrong
open Spec3 Spec3.Verdict

/-! ## The first repair of the verdict

Minimums that cannot be refutations, a ranking of engines, an exact specification. It knows no plan, counts a run of
waivers as green, and asks a record for what is only `stated`. Nothing uses it but the controls below. -/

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

/-! ## Wrong functions against it -/

abbrev P := labelPolicy

/-- A verdict with its parts replaceable: the two guards and the test of one obligation. -/
def build (guardX guardOb : Bool) (test : List (Rec Trust) → Claim → Min → Bool) : VFn := fun Ob R X =>
  if (!guardX || X.isEmpty) && (!guardOb || !Ob.isEmpty) && Ob.all (fun o => test R o.1 o.2)
  then .green else .red

def satR (R : List (Rec Trust)) (c : Claim) (m : Min) : Bool := sat (atLeast P) R c m.ev
def unref (R : List (Rec Trust)) (c : Claim) : Bool := !ref R c
/-- some record about `c` passes `t` -/
def has (R : List (Rec Trust)) (c : Claim) (t : Evidence → Bool) : Bool :=
  R.any fun r => r.1 == c && shown r.2 && t r.2

/-- With its parts right, `build` is the right function; so each fault below is the one it names. -/
theorem build_right : Spec P (build true true satR) := by
  have : build true true satR = verdictR P := by
    funext Ob R X
    have h : ((!true || X.isEmpty) && (!true || !Ob.isEmpty) && Ob.all (fun o => satR R o.1 o.2)) =
        (X.isEmpty && !(Ob.map fun o => (o.1, o.2.ev)).isEmpty &&
          (Ob.map fun o => (o.1, o.2.ev)).all fun o => sat (atLeast P) R o.1 o.2) := by
      rw [List.all_map]; cases Ob <;> rfl
    unfold build verdictR verdict
    rw [h]
  rw [this]; exact verdictR_spec P

def alwaysRed : VFn := fun _ _ _ => .red
def alwaysGreen : VFn := fun _ _ _ => .green
def anyPositive : VFn := build true true fun R c m => unref R c && (m == .waived || has R c fun _ => true)
def ignoresRefutations : VFn := build true true fun R c m => m == .waived || has R c (atLeast P m.ev)
def ignoresErrors : VFn := build false true satR
def greenOnNothing : VFn := build true false satR
def reversedStrength : VFn := build true true fun R c m =>
  unref R c && (m == .waived || has R c fun e => atLeast P e m.ev)
/-- a claim nobody reported on passes -/
def silencePasses : VFn := build true true fun R c m => satR R c m || R.all (fun r => r.1 != c)
/-- looks at the first obligation only -/
def firstOnly : VFn := fun Ob R X => build true true satR (Ob.take 1) R X
/-- one satisfied obligation is enough -/
def oneIsEnough : VFn := fun Ob R X =>
  if X.isEmpty && Ob.any (fun o => satR R o.1 o.2) then .green else .red
/-- does not look which claim a record is about -/
def anyClaim : VFn := build true true fun R c m =>
  unref R c && (m == .waived || R.any fun r => shown r.2 && atLeast P m.ev r.2)
/-- compares coverage and forgets what was trusted -/
def coverageOnly : VFn := build true true fun R c m =>
  unref R c && (m == .waived || has R c (evLe P.size (fun _ _ => true) m.ev))
/-- forgets the extra assumptions, compares the engine -/
def ignoresAssumptions : VFn := build true true fun R c m =>
  unref R c && (m == .waived || has R c (evLe P.size (fun t t' => P.rank t.base t'.base) m.ev))
/-- forgets the engine, compares the assumptions -/
def ignoresEngine : VFn := build true true fun R c m =>
  unref R c && (m == .waived || has R c (evLe P.size (fun t t' => asmLe t.extra t'.extra) m.ev))
/-- counts an assumption the minimum allows as one it requires -/
def reversedAssumptions : VFn := build true true fun R c m =>
  unref R c && (m == .waived ||
    has R c (evLe P.size (fun t t' => P.rank t.base t'.base && asmLe t'.extra t.extra) m.ev))
/-- a waiver also forgives a refutation -/
def waiverForgives : VFn := build true true fun R c m => m == .waived || satR R c m
/-- does not know waivers -/
def rejectsWaiver : VFn := build true true fun R c m => m != .waived && satR R c m
/-- demands exactly the minimum, so a stronger result is red -/
def equalityOnly : VFn := build true true fun R c m =>
  unref R c && (m == .waived || has R c (fun e => e == m.ev))
/-- the last record about a claim decides -/
def lastRecordWins : VFn := build true true fun R c m =>
  match (R.filter (fun r => r.1 == c)).getLast? with
  | none => m == .waived
  | some r => satR [r] c m

/-- a proof by the strongest route -/
abbrev proof : Evidence := .held .all ⟨3, []⟩
abbrev sample : Evidence := .held (.sampled 10 0) ⟨0, []⟩
abbrev mVerified : Min := .held .all ⟨2, []⟩

theorem alwaysRed_rejected : ¬ Spec P alwaysRed := not_spec [(0, .waived)] [] [] (by decide)
theorem alwaysGreen_rejected : ¬ Spec P alwaysGreen := not_spec [] [] [] (by decide)
theorem anyPositive_rejected : ¬ Spec P anyPositive := not_spec [(0, mVerified)] [(0, .stated)] [] (by decide)
theorem ignoresRefutations_rejected : ¬ Spec P ignoresRefutations :=
  not_spec [(0, mVerified)] [(0, proof), (0, .refuted 5)] [] (by decide)
theorem ignoresErrors_rejected : ¬ Spec P ignoresErrors := not_spec [(0, .waived)] [] [1] (by decide)
theorem greenOnNothing_rejected : ¬ Spec P greenOnNothing := not_spec [] [] [] (by decide)
theorem reversedStrength_rejected : ¬ Spec P reversedStrength :=
  not_spec [(0, mVerified)] [(0, sample)] [] (by decide)
theorem silencePasses_rejected : ¬ Spec P silencePasses := not_spec [(0, mVerified)] [] [] (by decide)
theorem firstOnly_rejected : ¬ Spec P firstOnly := not_spec [(0, .waived), (1, mVerified)] [] [] (by decide)
theorem oneIsEnough_rejected : ¬ Spec P oneIsEnough := not_spec [(0, .waived), (1, mVerified)] [] [] (by decide)
theorem anyClaim_rejected : ¬ Spec P anyClaim := not_spec [(0, mVerified)] [(1, proof)] [] (by decide)
theorem coverageOnly_rejected : ¬ Spec P coverageOnly :=
  not_spec [(0, mVerified)] [(0, .held .all ⟨0, [7]⟩)] [] (by decide)
theorem ignoresAssumptions_rejected : ¬ Spec P ignoresAssumptions :=
  not_spec [(0, mVerified)] [(0, .held .all ⟨2, [7]⟩)] [] (by decide)
theorem ignoresEngine_rejected : ¬ Spec P ignoresEngine :=
  not_spec [(0, .held .all ⟨3, []⟩)] [(0, .held .all ⟨2, []⟩)] [] (by decide)
theorem reversedAssumptions_rejected : ¬ Spec P reversedAssumptions :=
  not_spec [(0, mVerified)] [(0, .held .all ⟨2, [7]⟩)] [] (by decide)
theorem waiverForgives_rejected : ¬ Spec P waiverForgives := not_spec [(0, .waived)] [(0, .refuted 5)] [] (by decide)
theorem rejectsWaiver_rejected : ¬ Spec P rejectsWaiver := not_spec [(0, .waived)] [] [] (by decide)
theorem equalityOnly_rejected : ¬ Spec P equalityOnly := not_spec [(0, mVerified)] [(0, proof)] [] (by decide)
theorem lastRecordWins_rejected : ¬ Spec P lastRecordWins :=
  not_spec [(0, mVerified)] [(0, .refuted 5), (0, proof)] [] (by decide)

/-- **Four wrong comparisons pass all six laws of the page, V2 repaired**: no comparison at all, coverage
only, engine ignored, assumptions ignored. Each is rejected above by the exact specification. -/
theorem admitted_by_six :
    ∀ enough ∈ [(fun _ _ => true : Evidence → Evidence → Bool),
        evLe P.size (fun _ _ => true),
        evLe P.size (fun t t' => asmLe t.extra t'.extra),
        evLe P.size (fun t t' => P.rank t.base t'.base)],
      V1 (atLeast P) (verdict enough) ∧ V2fixed (atLeast P) (verdict enough) ∧ V3 (verdict enough) ∧
      V4 (verdict enough) ∧ V5 (verdict enough) ∧ V6 (verdict enough) := by
  have gen : ∀ aLe : Trust → Trust → Bool, (∀ a b c, aLe a b = true → aLe b c = true → aLe a c = true) →
      (∀ a b, trustLe P a b = true → aLe a b = true) →
      Respects (atLeast P) (evLe P.size aLe) := by
    intro aLe ht hsub
    have up : ∀ x y, atLeast P x y = true → evLe P.size aLe x y = true := by
      intro x y h
      cases x <;> cases y <;> simp_all [atLeast, evLe]
    exact ⟨fun _ _ _ h h' => evLe_trans ht h (up _ _ h'), fun _ _ _ h h' => evLe_trans ht (up _ _ h) h'⟩
  have hu := fun m => evLe_unchecked (size := P.size) (aLe := trustLe P) m
  intro enough h
  refine laws_of_any_respecting_test ?_ hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · exact gen _ (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
  · refine gen _ (fun _ _ _ h h' => asmLe_iff.2 (List.Subset.trans (asmLe_iff.1 h') (asmLe_iff.1 h))) ?_
    intro a b h; simp only [trustLe, Bool.and_eq_true] at h; exact h.2
  · refine gen _ (fun _ _ _ h h' => P.rank_trans _ _ _ h h') ?_
    intro a b h; simp only [trustLe, Bool.and_eq_true] at h; exact h.1

/-- Wrong comparisons of a minimum with an evidence: always yes, never yes, equality, the wrong way round,
coverage only, engine ignored, assumptions ignored, assumptions the wrong way round, a sample of any
generator, a sample counted as a bound. Each differs from the specified order somewhere. -/
theorem wrong_comparisons_rejected :
    ∀ f ∈ [(fun _ _ => true : Evidence → Evidence → Bool), fun _ _ => false, fun m e => m == e,
      fun m e => atLeast P e m, evLe P.size (fun _ _ => true),
      evLe P.size (fun t t' => asmLe t.extra t'.extra), evLe P.size (fun t t' => P.rank t.base t'.base),
      evLe P.size (fun t t' => P.rank t.base t'.base && asmLe t'.extra t.extra),
      fun m e => match m, e with
        | .held (.sampled n _) t, .held (.sampled n' _) t' => decide (n ≤ n') && trustLe P t t'
        | m, e => atLeast P m e,
      fun m e => match m, e with
        | .held (.bounded _) t, .held (.sampled _ _) t' => trustLe P t t'
        | m, e => atLeast P m e],
    ∃ m e, f m e ≠ atLeast P m e := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.held .all ⟨2, []⟩, .stated, by decide⟩
  · exact ⟨.stated, .stated, by decide⟩
  · exact ⟨.stated, .held .all ⟨2, []⟩, by decide⟩
  · exact ⟨.held .all ⟨2, []⟩, .stated, by decide⟩
  · exact ⟨.held .all ⟨2, []⟩, .held .all ⟨0, []⟩, by decide⟩
  · exact ⟨.held .all ⟨2, []⟩, .held .all ⟨0, []⟩, by decide⟩
  · exact ⟨.held .all ⟨2, []⟩, .held .all ⟨2, [7]⟩, by decide⟩
  · exact ⟨.held .all ⟨2, []⟩, .held .all ⟨2, [7]⟩, by decide⟩
  · exact ⟨.held (.sampled 1 0) ⟨0, []⟩, .held (.sampled 1 1) ⟨0, []⟩, by decide⟩
  · exact ⟨.held (.bounded 1) ⟨0, []⟩, .held (.sampled 1 1) ⟨0, []⟩, by decide⟩

/-! ## Validity of a record (6.2) -/

structure RecMeta where
  key : Nat
  engine : Nat
  nonce : Nat
  /-- where it was found: `true` for the build server's cache, `false` for the working copy's -/
  fromServer : Bool
deriving DecidableEq

structure RunCtx where
  key : Nat
  pinned : List Nat
  nonce : Nat
  /-- tier d -/
  qualifying : Bool

/-- 6.2 and 12.3, as written: tier d trusts only the server's cache; tiers a to c the working copy's. -/
def Valid (x : RunCtx) (r : RecMeta) : Prop :=
  r.key = x.key ∧ r.engine ∈ x.pinned ∧ (r.nonce = x.nonce ∨ r.fromServer = x.qualifying)

instance (x r) : Decidable (Valid x r) := by unfold Valid; infer_instance

def validNoKey (x : RunCtx) (r : RecMeta) : Bool := x.pinned.contains r.engine && (r.nonce == x.nonce || r.fromServer == x.qualifying)
def validNoPin (x : RunCtx) (r : RecMeta) : Bool := r.key == x.key && (r.nonce == x.nonce || r.fromServer == x.qualifying)
def validAnyCache (x : RunCtx) (r : RecMeta) : Bool := r.key == x.key && x.pinned.contains r.engine
def validNoCache (x : RunCtx) (r : RecMeta) : Bool := r.key == x.key && x.pinned.contains r.engine && r.nonce == x.nonce

theorem valid_wrong_rejected :
    (¬ ∀ x r, validNoKey x r = true ↔ Valid x r) ∧ (¬ ∀ x r, validNoPin x r = true ↔ Valid x r) ∧
    (¬ ∀ x r, validAnyCache x r = true ↔ Valid x r) ∧ (¬ ∀ x r, validNoCache x r = true ↔ Valid x r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h ⟨1, [1], 1, false⟩ ⟨2, 1, 1, false⟩) (by decide)
  · exact absurd (h ⟨1, [1], 1, false⟩ ⟨1, 2, 1, false⟩) (by decide)
  · exact absurd (h ⟨1, [1], 1, true⟩ ⟨1, 1, 2, false⟩) (by decide)
  · exact absurd (h ⟨1, [1], 1, false⟩ ⟨1, 1, 2, false⟩) (by decide)

/-- **As written, a `stated` record is never valid** unless tauten's own derivation is a pinned engine:
6.2 demands a pinned engine digest of every record, 4.2 says no engine writes `stated`. -/
theorem stated_record_invalid {x : RunCtx} {r : RecMeta} (h : r.engine ∉ x.pinned) : ¬ Valid x r :=
  fun h' => h h'.2.1

end Spec3.Verdict.Wrong

/-! # Against the judge of 3.0 -/
namespace Spec3.Judge.Wrong

/-- A judge with its parts replaceable. -/
def build (errors : List Err → Bool) (jobs : Plan → List Record → Bool) (one : List Record → Bool)
    (something : List Ob → Bool) (test : List Record → Ob → Bool) : JudgeFn := fun obs J R X =>
  if errors X && jobs J R && one R && something obs && obs.all (test R) then .green else .red

/-- With its parts right, `build` is the judge; so each fault below is the one it names. -/
theorem build_right : Spec (build List.isEmpty concluded agree asked sat) := judge_spec

/-- Only the test of one obligation is wrong. -/
def testing (test : List Record → Ob → Bool) : JudgeFn := build List.isEmpty concluded agree asked test
/-- Only the comparison of one record with a `need` is wrong. -/
def comparing (enough : Ev → Min → Bool) : JudgeFn := testing fun R o =>
  !refutes R o.1 && (match o.2 with
    | .need _ _ _ => R.any fun r => r.job.claim == o.1 && enough r.ev o.2
    | _ => true)
def held : Ev → Bool
  | .held _ _ _ => true
  | _ => false

def alwaysRed : JudgeFn := fun _ _ _ _ => .red
def alwaysGreen : JudgeFn := fun _ _ _ _ => .green
/-- ignores strength -/
def anyPositive : JudgeFn := comparing fun e _ => held e
/-- a pass outweighs a counterexample -/
def ignoresRefutations : JudgeFn := testing fun R o => match o.2 with
  | .need _ _ _ => R.any fun r => r.job.claim == o.1 && meets r.ev o.2
  | _ => true
def ignoresErrors : JudgeFn := build (fun _ => true) concluded agree asked sat
def greenOnNothing : JudgeFn := build List.isEmpty concluded agree (fun obs => obs.isEmpty || asked obs) sat
def waiverCountsAsAsked : JudgeFn := build List.isEmpty concluded agree (fun obs => !obs.isEmpty) sat
/-- asks that the evidence cover no more than the minimum -/
def reversedStrength : JudgeFn := comparing fun e m => match e, m with
  | .held k b a, .need km bm am => covLe k km && decide (b ∈ bm) && a.sub am
  | _, _ => false
/-- a claim nobody reported on passes -/
def silencePasses : JudgeFn := testing fun R o => sat R o || R.all fun r => r.job.claim != o.1
def firstOnly : JudgeFn := fun obs J R X =>
  if X.isEmpty && concluded J R && agree R && asked obs && (obs.take 1).all (sat R) then .green else .red
def oneIsEnough : JudgeFn := fun obs J R X =>
  if X.isEmpty && concluded J R && agree R && asked obs && obs.any (sat R) then .green else .red
/-- does not look which claim a record is about -/
def anyClaim : JudgeFn := testing fun R o => !refutes R o.1 && (match o.2 with
  | .need _ _ _ => R.any fun r => meets r.ev o.2
  | _ => true)
def coverageOnly : JudgeFn := comparing fun e m => match e, m with
  | .held k _ _, .need km _ _ => covLe km k
  | _, _ => false
def ignoresAssumptions : JudgeFn := comparing fun e m => match e, m with
  | .held k b _, .need km bm _ => covLe km k && decide (b ∈ bm)
  | _, _ => false
/-- a verifier's record passes where only the kernel is admitted -/
def ignoresBase : JudgeFn := comparing fun e m => match e, m with
  | .held k _ a, .need km _ am => covLe km k && a.sub am
  | _, _ => false
/-- counts an assumption that the minimum allows as one that it requires -/
def reversedAssumptions : JudgeFn := comparing fun e m => match e, m with
  | .held k b a, .need km bm am => covLe km k && decide (b ∈ bm) && am.sub a
  | _, _ => false
/-- accepts any sample for a sample, however few -/
def ignoresCount : JudgeFn := comparing fun e m => match e, m with
  | .held (.only _ _) b a, .need (.only _ _) bm am => decide (b ∈ bm) && a.sub am
  | _, _ => meets e m
/-- compares how many points there are, and not which -/
def countsPoints : JudgeFn := comparing fun e m => match e, m with
  | .held k b a, .need km bm am => countLe km k && decide (b ∈ bm) && a.sub am
  | _, _ => false
def waiverForgives : JudgeFn := testing fun R o => o.2 == .waived || sat R o
def rejectsWaiver : JudgeFn := testing fun R o => !(o.2 == .waived) && sat R o
/-- demands exactly the minimum, so a stronger result is red -/
def equalityOnly : JudgeFn := comparing fun e m => match e, m with
  | .held k b a, .need km bm am => k == km && decide (b ∈ bm) && a == am
  | _, _ => false
/-- merges the records about a claim into the last one -/
def lastRecordWins : JudgeFn := testing fun R o =>
  match (R.filter fun r => r.job.claim == o.1).getLast? with
  | none => sat [] o
  | some r => sat [r] o
/-- does not look whether the plan was carried out -/
def missingJob : JudgeFn := build List.isEmpty (fun _ _ => true) agree asked sat
/-- takes one conclusion about the claim for the conclusions of all its jobs -/
def jobsByClaim : JudgeFn := build List.isEmpty (fun J R => J.all fun j => R.any fun r => r.job.claim == j.claim)
  agree asked sat
/-- takes one conclusion of an engine about the claim for all the jobs of that engine -/
def jobsByIssuer : JudgeFn := build List.isEmpty
  (fun J R => J.all fun j => R.any fun r => r.job.claim == j.claim && r.job.task.issuer == j.task.issuer) agree asked sat
/-- does not notice that one job has two conclusions -/
def conflictPasses : JudgeFn := build List.isEmpty concluded (fun _ => true) asked sat
/-- asks for a record also where only the structure is owed -/
def structuralNeedsRecord : JudgeFn := testing fun R o => sat R o &&
  (!(o.2 == .structural) || R.any fun r => r.job.claim == o.1)

abbrev sampler : Task := ⟨100, 0, 0, .evidence⟩
/-- the second draw of the same sampler -/
abbrev sampler2 : Task := ⟨100, 1, 0, .evidence⟩
abbrev none' : FSet := .of []
abbrev proof : Ev := .held .all Base.kernel none'
abbrev verified : Ev := .held .all Base.verifier none'
/-- the claim is owed for all inputs, by the verifier or the kernel -/
abbrev strong : Min := .need .all (.of [Base.verifier, Base.kernel]) none'
abbrev rec (c : Claim) (e : Ev) : Record := ⟨⟨c, sampler⟩, e⟩
def points (l : List Nat) (h : l ≠ [] := by decide) : Cov := .of l h
/-- these points are owed, by a sampler -/
abbrev owes (k : Cov) : Min := .need k (.of [Base.sampler]) none'
abbrev drew (k : Cov) : Ev := .held k Base.sampler none'

theorem alwaysRed_rejected : ¬ Spec alwaysRed := not_spec [(0, .structural)] [] [] [] (by decide)
theorem alwaysGreen_rejected : ¬ Spec alwaysGreen := not_spec [] [] [] [] (by decide)
theorem anyPositive_rejected : ¬ Spec anyPositive :=
  not_spec [(0, strong)] [] [rec 0 (drew (points [1]))] [] (by decide)
theorem ignoresRefutations_rejected : ¬ Spec ignoresRefutations :=
  not_spec [(0, strong)] [] [rec 0 proof, ⟨⟨0, sampler2⟩, .refuted 5⟩] [] (by decide)
theorem ignoresErrors_rejected : ¬ Spec ignoresErrors := not_spec [(0, .structural)] [] [] [1] (by decide)
theorem greenOnNothing_rejected : ¬ Spec greenOnNothing := not_spec [] [] [] [] (by decide)
theorem waiverCountsAsAsked_rejected : ¬ Spec waiverCountsAsAsked := not_spec [(0, .waived)] [] [] [] (by decide)
theorem reversedStrength_rejected : ¬ Spec reversedStrength :=
  not_spec [(0, owes (points [1, 2]))] [] [rec 0 (drew (points [1]))] [] (by decide)
theorem silencePasses_rejected : ¬ Spec silencePasses := not_spec [(0, strong)] [] [] [] (by decide)
theorem firstOnly_rejected : ¬ Spec firstOnly := not_spec [(0, .structural), (1, strong)] [] [] [] (by decide)
theorem oneIsEnough_rejected : ¬ Spec oneIsEnough := not_spec [(0, .structural), (1, strong)] [] [] [] (by decide)
theorem anyClaim_rejected : ¬ Spec anyClaim := not_spec [(0, strong)] [] [rec 1 proof] [] (by decide)
theorem coverageOnly_rejected : ¬ Spec coverageOnly :=
  not_spec [(0, strong)] [] [rec 0 (.held .all Base.sampler (.of [7]))] [] (by decide)
theorem ignoresAssumptions_rejected : ¬ Spec ignoresAssumptions :=
  not_spec [(0, strong)] [] [rec 0 (.held .all Base.kernel (.of [7]))] [] (by decide)
theorem ignoresBase_rejected : ¬ Spec ignoresBase :=
  not_spec [(0, .need .all (.of [Base.kernel]) none')] [] [rec 0 verified] [] (by decide)
theorem reversedAssumptions_rejected : ¬ Spec reversedAssumptions :=
  not_spec [(0, strong)] [] [rec 0 (.held .all Base.kernel (.of [7]))] [] (by decide)
theorem ignoresCount_rejected : ¬ Spec ignoresCount :=
  not_spec [(0, owes (points [1, 2]))] [] [rec 0 (drew (points [1]))] [] (by decide)
theorem countsPoints_rejected : ¬ Spec countsPoints :=
  not_spec [(0, owes (points [0]))] [] [rec 0 (drew (points [1, 2]))] [] (by decide)
theorem waiverForgives_rejected : ¬ Spec waiverForgives :=
  not_spec [(0, .waived), (1, .structural)] [] [rec 0 (.refuted 5)] [] (by decide)
theorem rejectsWaiver_rejected : ¬ Spec rejectsWaiver :=
  not_spec [(0, .waived), (1, .structural)] [] [] [] (by decide)
theorem equalityOnly_rejected : ¬ Spec equalityOnly :=
  not_spec [(0, owes (points [1]))] [] [rec 0 (drew (points [1, 2]))] [] (by decide)
theorem lastRecordWins_rejected : ¬ Spec lastRecordWins :=
  not_spec [(0, strong)] [] [⟨⟨0, sampler2⟩, .refuted 5⟩, rec 0 proof] [] (by decide)
theorem missingJob_rejected : ¬ Spec missingJob :=
  not_spec [(0, strong)] [⟨0, sampler2⟩] [rec 0 proof] [] (by decide)
theorem jobsByClaim_rejected : ¬ Spec jobsByClaim :=
  not_spec [(0, strong)] [⟨0, ⟨200, 0, 0, .evidence⟩⟩] [rec 0 proof] [] (by decide)
theorem jobsByIssuer_rejected : ¬ Spec jobsByIssuer :=
  not_spec [(0, strong)] [⟨0, sampler⟩, ⟨0, sampler2⟩] [rec 0 proof] [] (by decide)
theorem conflictPasses_rejected : ¬ Spec conflictPasses :=
  not_spec [(0, strong)] [] [rec 0 proof, rec 0 verified] [] (by decide)
theorem structuralNeedsRecord_rejected : ¬ Spec structuralNeedsRecord :=
  not_spec [(0, .structural)] [] [] [] (by decide)

/-! ## Wrong tests of a record

Each leaves one condition of `Run.valid` out, and admits a record that is not valid. -/

def R0 : Run := ⟨41, true, [⟨0, sampler⟩, ⟨0, ⟨100, 9, 0, .fresh⟩⟩], fun _ => 1, fun _ => ⟨points [1], Base.sampler, .of [7]⟩⟩
def good : Found := ⟨rec 0 (.held (points [1]) Base.sampler (.of [7])), 1, 41⟩

/-- The right record is admitted. So is one from the cache, and a counterexample. Nothing else here is: a job that is
not in the plan; an older input; another run's record where no cache is read, which also keeps a file copied in from
another run out of the last tier; a fresh draw from a cache; a wider coverage, another base, or a missing assumption
than the job can show. -/
theorem wrong_records_dropped :
    R0.valid good = true ∧ R0.valid { good with nonce := 40 } = true ∧
    R0.valid { good with record := rec 0 (.refuted 5) } = true ∧
    R0.valid { good with record := rec 1 good.record.ev } = false ∧
    R0.valid { good with key := 2 } = false ∧
    ({ R0 with cache := false } : Run).valid { good with nonce := 40 } = false ∧
    R0.valid ⟨⟨⟨0, ⟨100, 9, 0, .fresh⟩⟩, good.record.ev⟩, 1, 40⟩ = false ∧
    R0.valid { good with record := rec 0 (.held .all Base.sampler (.of [7])) } = false ∧
    R0.valid { good with record := rec 0 (.held (points [1]) Base.kernel (.of [7])) } = false ∧
    R0.valid { good with record := rec 0 (.held (points [1]) Base.sampler none') } = false := by decide

/-! ## An earlier form of the plan: a set of pairs of a claim and an issuer

In it a record named a claim and an issuer, a required job was such a pair, and a record was valid by its key, its
issuer and its run. -/
namespace ByPair

structure Rec where
  claim : Claim
  issuer : Nat
  ev : Ev
deriving DecidableEq

def Record.pair (r : Record) : Rec := ⟨r.job.claim, r.job.task.issuer, r.ev⟩
def pair (j : Job) : Claim × Nat := (j.claim, j.task.issuer)

/-- What green meant then. -/
def Green (obs : List Ob) (J : List (Claim × Nat)) (R : List Rec) (X : List Err) : Prop :=
  X = [] ∧ (∀ p ∈ J, ∃ r ∈ R, r.claim = p.1 ∧ r.issuer = p.2) ∧ (∃ o ∈ obs, o.2 ≠ .waived) ∧
  ∀ o ∈ obs, (∀ r ∈ R, r.claim = o.1 → ∀ w, r.ev ≠ .refuted w) ∧
    (o.2 = .waived ∨ o.2 = .structural ∨ ∃ r ∈ R, r.claim = o.1 ∧ meets r.ev o.2 = true)

/-- **Countermodel: two draws of one sampler are one pair.** Two are required, the second was never run, and the run
was green. The judge is red. -/
theorem two_draws_collapse : ∃ obs J R, Green obs (J.map pair) (R.map Record.pair) [] ∧
    (∃ j ∈ J, ∀ r ∈ R, r.job ≠ j) ∧ judge obs J R [] = .red := by
  refine ⟨[(0, owes (points [1]))], [⟨0, sampler⟩, ⟨0, sampler2⟩], [rec 0 (drew (points [1]))], ?_, by decide, by decide⟩
  refine ⟨rfl, by decide, by decide, ?_⟩
  simp only [List.mem_singleton, forall_eq]
  exact ⟨by simp [Record.pair], .inr (.inr (by decide))⟩

/-- **Countermodel: an engine names the base.** A record of the sampler's job says that a proof kernel showed the claim
for every input. Key, issuer and run are right, and the run was green. The record is not valid now, and the run red. -/
theorem base_is_believed : ∃ (obs : List Ob) (run : Run) (f : Found), f.key = run.key f.record.job ∧
    f.nonce = run.nonce ∧ f.record.job ∈ run.plan ∧ (run.grant f.record.job).base = Base.sampler ∧
    Green obs (run.plan.map pair) [Record.pair f.record] [] ∧ run.judge obs [f] [] = .red := by
  refine ⟨[(0, strong)], { R0 with plan := [⟨0, sampler⟩] }, ⟨rec 0 proof, 1, 41⟩, rfl, rfl, by decide, rfl, ?_, by decide⟩
  refine ⟨rfl, by decide, by decide, ?_⟩
  simp only [List.mem_singleton, forall_eq]
  exact ⟨by simp [Record.pair], .inr (.inr ⟨_, rfl, rfl, by decide⟩)⟩

/-- **Countermodel: one job, two conclusions.** The same job says once that the claim held for all inputs and once that
it held on one. The run was green, by the better of the two. -/
theorem conflict_is_green : ∃ obs J R, Green obs (J.map pair) (R.map Record.pair) [] ∧ judge obs J R [] = .red := by
  refine ⟨[(0, strong)], [⟨0, sampler⟩], [rec 0 verified, rec 0 (drew (points [1]))], ?_, by decide⟩
  refine ⟨rfl, by decide, by decide, ?_⟩
  simp only [List.mem_singleton, forall_eq]
  exact ⟨by simp [Record.pair], .inr (.inr (by decide))⟩

end ByPair

/-! ## Earlier forms of the laws: what each hypothesis is for -/

/-- **Countermodel: V2 where only a waiver was owed.** One waived claim is red; add a structural obligation and the run
is green. Something was owed before, and every old obligation is still there. -/
theorem v2_from_waivers : ∃ obs obs' : List Ob, obs ≠ [] ∧
    (∀ c m, (c, m) ∈ obs → ∃ m', (c, m') ∈ obs' ∧ m.le m' = true) ∧
    judge obs [] [] [] = .red ∧ judge obs' [] [] [] = .green :=
  ⟨[(0, .waived)], [(0, .waived), (1, .structural)], by simp,
    fun c m h => ⟨m, List.mem_cons.2 (.inl (List.mem_singleton.1 h)), minLe_refl m⟩, by decide, by decide⟩

/-- **Countermodel: V2 where a required job went away.** Nothing else changed, and red became green. -/
theorem v2_job_removed : ∃ (obs : List Ob) (J J' : Plan) (R : List Record), J' ⊆ J ∧
    (∃ c m, (c, m) ∈ obs ∧ m ≠ .waived) ∧ judge obs J R [] = .red ∧ judge obs J' R [] = .green :=
  ⟨[(0, strong)], [⟨0, sampler⟩, ⟨0, sampler2⟩], [⟨0, sampler⟩], [rec 0 proof], by simp, ⟨0, strong, by decide, by decide⟩,
    by decide, by decide⟩

/-- **Countermodel: V4 for every minimum that is not waived.** Nobody reported on a structural claim, and the run is
green, as it should be. -/
theorem v4_structural : ∃ (obs : List Ob) (c : Claim) (m : Min), (c, m) ∈ obs ∧ m ≠ .waived ∧
    judge obs [] [] [] = .green := ⟨[(0, .structural)], 0, .structural, by decide, by decide, by decide⟩

/-- **Countermodel: V1 where the stronger records leave a job out.** -/
theorem v1_job_left_out : ∃ (obs : List Ob) (J : Plan) (R R' : List Record), R.map (·.ev) = R'.map (·.ev) ∧
    judge obs J R [] = .green ∧ judge obs J R' [] = .red :=
  ⟨[(0, strong)], [⟨0, sampler⟩], [rec 0 proof], [⟨⟨0, sampler2⟩, proof⟩], rfl, by decide, by decide⟩

end Spec3.Judge.Wrong

