import Spec3.P06Verdict
/-!
# Wrong implementations of the verdict, of the comparison of evidence, and of the validity of a record

Each is what a hurried or dishonest author could write. Each theorem gives an input on which it differs
from the specification, so the repaired specification rejects it. `admitted_by_six` shows which of them
the six laws of the page let through even with V2 repaired.
-/
namespace Spec3.Verdict.Wrong
open Spec3 Spec3.Verdict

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
