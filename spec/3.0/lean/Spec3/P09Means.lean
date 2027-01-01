import Spec3.P06Verdict
/-!
# Page 9: what green means

Two statements. The first is about the run alone: what it asked for and what came back. The second says what holds of
the product, and needs more: that the records of the run say the truth, and that what each of them rests on holds.
-/
namespace Spec3.Judge.Means

/-- **What the records of a run speak about.** Nothing here is computed: a claim holds at a point or does not, whoever
looked; the rows of the trusted base that a class of engine rests on hold or do not; and so does an assumption. -/
structure World where
  holds : Claim → Nat → Prop
  rows : Base → Prop
  assumption : Nat → Prop

/-- **The record says the truth**: if it says that its claim held, and the rows behind its engine and every assumption
that it names are true, then the claim holds at every point that the record covers. -/
def World.Truth (w : World) (r : Record) : Prop :=
  ∀ k b a, r.ev = .held k b a → w.rows b → (∀ x, x ∈ a → w.assumption x) → ∀ p, k.Has p → w.holds r.job.claim p

/-- **Accounting.** A green run had no error. Every required job has a conclusion among the records that may be
believed. And for everything owed, no such record refutes it, and it was waived, or its statement is there and no more
was asked, or one such record is enough for its minimum. -/
theorem accounting {run : Run} {obs : List Ob} {found : List Found} {X : List Err}
    (green : run.judge obs found X = .green) :
    X = [] ∧ (∀ j ∈ run.plan, ∃ r ∈ run.admit found, r.job = j) ∧
    ∀ c m, (c, m) ∈ obs → (∀ r ∈ run.admit found, ¬ r.Refutes c) ∧
      (m = .waived ∨ m = .structural ∨ ∃ r ∈ run.admit found, r.job.claim = c ∧ Meets r.ev m) := by
  have h := (judge_spec _ _ _ _).1 green
  exact ⟨h.noError, h.allConcluded, h.allSatisfied⟩

/-- **Meaning.** In a green run whose records say the truth, take a claim that is owed with a `need`. If the rows behind
every engine that the minimum admits are true, and every assumption that it allows is true, then the claim holds at
every point that the minimum asks for. -/
theorem meaning {w : World} {run : Run} {obs : List Ob} {found : List Found} {X : List Err}
    (green : run.judge obs found X = .green) (truth : ∀ r ∈ run.admit found, w.Truth r)
    {c : Claim} {cover : Cov} {admits allows : FSet} (owed : (c, .need cover admits allows) ∈ obs)
    (rows : ∀ b, b ∈ admits → w.rows b) (assumed : ∀ x, x ∈ allows → w.assumption x) :
    ∀ p, cover.Has p → w.holds c p := by
  obtain ⟨_, _, all⟩ := accounting green
  obtain ⟨_, h | h | ⟨r, hr, rfl, k, b, a, km, bm, am, he, hm, hk, hb, ha⟩⟩ := all _ _ owed
  · cases h
  · cases h
  · cases hm
    exact fun p hp => truth r hr k b a he (rows b hb) (fun x hx => assumed x (ha x hx)) p (hk p hp)

/-! ## What green does not say

One small run: claim 1 is owed at point 0, by a sampler, and may assume 7; claim 2 is waived; claim 3 is owed as a
statement only. -/

def point : Cov := .of [0] (by simp)
def task : Task := ⟨100, 0, 0, .evidence⟩
def owed : List Ob := [(1, .need point Strength.sampled.admits (.of [7])), (2, .waived), (3, .structural)]
def run : Run where
  nonce := 1
  cache := false
  plan := plan (fun _ _ => [task]) owed []
  key _ := 0
  grant _ := ⟨point, Base.sampler, .of [7]⟩
def found : List Found := [⟨⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩, 0, 1⟩]

/-- A green run with true records, and true rows behind every engine, in a world where the claim it checked is false
at the very point it was checked at: the assumption that the record names is false. So a statement of what green means
that leaves out the assumptions of each claim is false. -/
theorem without_the_assumptions :
    run.judge owed found [] = .green ∧ ∃ w : World, (∀ r ∈ run.admit found, w.Truth r) ∧ (∀ b, w.rows b) ∧
      ∀ p, ¬ w.holds 1 p := by
  refine ⟨by decide, ⟨fun _ _ => False, fun _ => True, fun _ => False⟩, ?_, fun _ => trivial, fun _ h => h⟩
  intro r hr k b a he _ ha
  have : r = ⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩ := by
    have h : run.admit found = [⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩] := by decide
    rw [h] at hr; exact List.mem_singleton.1 hr
  subst this; cases he
  exact (ha 7 (by decide)).elim

/-- The same run, with everything that it rests on true. The claim holds where it was checked, and at no other point.
What was waived, and what was owed as a statement only, holds nowhere. -/
theorem no_more_than_was_asked :
    run.judge owed found [] = .green ∧ ∃ w : World, (∀ r ∈ run.admit found, w.Truth r) ∧ (∀ b, w.rows b) ∧
      (∀ x, w.assumption x) ∧ w.holds 1 0 ∧ (∀ p, p ≠ 0 → ¬ w.holds 1 p) ∧ ∀ p, ¬ w.holds 2 p ∧ ¬ w.holds 3 p := by
  refine ⟨by decide, ⟨fun c p => c = 1 ∧ p = 0, fun _ => True, fun _ => True⟩, ?_, fun _ => trivial, fun _ => trivial,
    ⟨rfl, rfl⟩, fun p hp h => hp h.2, fun p => ⟨by simp, by simp⟩⟩
  intro r hr k b a he _ _ p hp
  have : r = ⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩ := by
    have h : run.admit found = [⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩] := by decide
    rw [h] at hr; exact List.mem_singleton.1 hr
  subst this; cases he
  refine ⟨rfl, ?_⟩
  have h : p ∈ (FSet.of [0]).items := hp
  simpa [FSet.of, FSet.insert] using h

/-- **Green with nothing checked.** One claim is owed as a statement only, no job is planned, nothing came back, and the
run is green. Only what the program itself owes asks for more. -/
theorem green_without_a_check : judge [(1, .structural)] [] [] [] = .green := by decide

end Spec3.Judge.Means
