import Spec3.P04Laws
import Spec3.P07Ratchet
import Shape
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

/-- **Control: that countermodel is empty.** Take any world in which the record of that run says the truth, every row is true,
and claim 1 is false everywhere. Then the conditions of the record do not hold together. So "the records say the truth" was
true of a record that says nothing there, and no record in it says something true. -/
theorem no_record_spoke (w : World) (truth : ∀ r ∈ run.admit found, w.Truth r) (rows : ∀ b, w.rows b)
    (wrong : ∀ p, ¬ w.holds 1 p) :
    ∀ r ∈ run.admit found, ∀ k b a, r.ev = .held k b a → ¬ ∀ x, x ∈ a → w.assumption x := by
  intro r hr k b a he ha
  have t := truth r hr k b a he (rows b) ha
  have : r = ⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩ := by
    have h : run.admit found = [⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩] := by decide
    rw [h] at hr; exact List.mem_singleton.1 hr
  subst this; cases he
  exact wrong 0 (t 0 (show 0 ∈ (FSet.of [0]).items by decide))

/-- Two claims are owed at point 0. The first may assume 7, and the second 8. -/
def owedBoth : List Ob := [(1, .need point Strength.sampled.admits (.of [7])), (2, .need point Strength.sampled.admits (.of [8]))]
def runBoth : Run where
  nonce := 1
  cache := false
  plan := plan (fun _ _ => [task]) owedBoth []
  key _ := 0
  grant j := ⟨point, Base.sampler, if j.claim = 1 then .of [7] else .of [8]⟩
/-- Both were checked and held. Each record names its assumption. -/
def onSeven : Record := ⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩
def onEight : Record := ⟨⟨2, task⟩, .held point Base.sampler (.of [8])⟩
def foundBoth : List Found := [⟨onSeven, 0, 1⟩, ⟨onEight, 0, 1⟩]

theorem both_admitted : runBoth.admit foundBoth = [onSeven, onEight] := by decide

/-- **Why the assumptions belong to the sentence.** A green run, and a world in which both records say the truth and every row
behind an engine is true. Assumption 8 is true and 7 is false. Claim 2, whose record names 8, holds where it was checked. Claim 1,
whose record names 7, was checked at the same point and holds nowhere. -/
theorem an_assumption_decides :
    runBoth.judge owedBoth foundBoth [] = .green ∧ ∃ w : World, (∀ r ∈ runBoth.admit foundBoth, w.Truth r) ∧ (∀ b, w.rows b) ∧
      w.assumption 8 ∧ ¬ w.assumption 7 ∧ w.holds 2 0 ∧ ∀ p, ¬ w.holds 1 p := by
  refine ⟨by decide, ⟨fun c p => c = 2 ∧ p = 0, fun _ => True, fun x => x = 8⟩, ?_, fun _ => trivial, rfl, by decide, ⟨rfl, rfl⟩, fun _ h => by cases h.1⟩
  intro r hr k b a he _ ha p hp
  rw [both_admitted] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · cases he; exact absurd (ha 7 (by decide)) (by decide)
  · cases List.mem_singleton.1 hr; cases he
    refine ⟨rfl, ?_⟩
    have h : p ∈ (FSet.of [0]).items := hp
    simpa [FSet.of, FSet.insert] using h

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

/-! ## Cases in which the hypotheses hold, and a record that is rejected -/

/-- The run above: a claim with a minimum is owed, and a job for it was planned. -/
theorem accounting.case : case% accounting with run.plan ≠ [] ∧ ∃ c k b a, (c, .need k b a) ∈ obs :=
  ⟨⟨run, owed, found, [], by decide, by decide, 1, point, _, _, List.mem_cons_self ..⟩,
    ⟨run, owed, [], [], fun h => absurd h.2.1 (by decide)⟩⟩

/-- The same run, for each thing that green says of it: a job that was planned, a claim that is owed, a record that came. -/
theorem accounting.case2 : case% accounting at 2 covering j ∈ run.plan ∧ found ≠ [] :=
  ⟨⟨run, owed, found, [], by decide, ⟨1, task⟩, by decide, by decide, by decide⟩,
    ⟨run, owed, [], [], ⟨1, task⟩, fun ⟨_, h, _⟩ => nomatch h⟩⟩
theorem accounting.case3 : case% accounting at 3 covering ∃ k b a, m = .need k b a :=
  ⟨⟨run, owed, found, [], by decide, 1, _, List.mem_cons_self .., _, _, _, rfl⟩,
    ⟨run, owed, [], [], 1, .need point Strength.sampled.admits (.of [7]), by
      rintro ⟨_, h | h | ⟨_, h, _⟩⟩
      · cases h
      · cases h
      · cases h⟩⟩
theorem accounting.case4 : case% accounting at 4 covering r.job.claim = c ∧ ∃ k b a, m = .need k b a :=
  ⟨⟨run, owed, found, [], by decide, 1, _, List.mem_cons_self .., ⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩, by decide,
      rfl, _, _, _, rfl⟩,
    ⟨run, owed, [], [], 1, .waived, ⟨⟨1, task⟩, .refuted 0⟩, fun h => h ⟨rfl, 0, rfl⟩⟩⟩

/-- The claim is owed at a point, and it is false at others. -/
theorem meaning.case : case% meaning covering ∃ p, ¬ w.holds c p := by
  obtain ⟨green, w, truth, rows, assumed, _, other, _⟩ := no_more_than_was_asked
  exact ⟨⟨w, run, owed, found, [], green, truth, 1, point, _, _, List.mem_cons_self .., fun b _ => rows b, fun x _ => assumed x,
      0, show 0 ∈ (FSet.of [0]).items by decide,
      ⟨⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩, by decide, point, _, _, rfl, rows _, fun x _ => assumed x, 0,
        show 0 ∈ (FSet.of [0]).items by decide, trivial⟩,
      ⟨Base.sampler, by decide, trivial⟩, ⟨7, by decide, trivial⟩, 1, other 1 (by decide)⟩,
    ⟨⟨fun _ _ => False, fun _ => True, fun _ => True⟩, run, owed, found, [], 1, point, .of [], .of [], 0, id⟩⟩

/-- The record of that run, and another point than its own. -/
theorem no_more_than_was_asked.case : case% no_more_than_was_asked covering r.job.claim = 1 := by
  obtain ⟨_, w, h⟩ := no_more_than_was_asked
  exact ⟨⟨w, h, ⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩, by decide, rfl⟩,
    ⟨⟨fun _ _ => False, fun _ => True, fun _ => True⟩, ⟨⟨1, task⟩, .held point Base.sampler (.of [])⟩,
      fun h => h point _ _ rfl trivial (fun _ _ => trivial) 0 (show 0 ∈ (FSet.of [0]).items by decide)⟩⟩
theorem no_more_than_was_asked.case2 : case% no_more_than_was_asked at 2 covering w.holds 1 p ∧ ¬ w.holds 1 (p + 1) := by
  obtain ⟨_, w, h⟩ := no_more_than_was_asked
  exact ⟨⟨w, h, ⟨⟨1, task⟩, .held point Base.sampler (.of [7])⟩, by decide, point, _, _, rfl, h.2.1 _, fun x _ => h.2.2.1 x, 0,
      show 0 ∈ (FSet.of [0]).items by decide, ⟨7, by decide, trivial⟩, h.2.2.2.1, h.2.2.2.2.1 1 (by decide)⟩,
    ⟨⟨fun _ _ => False, fun _ => True, fun _ => True⟩, ⟨⟨1, task⟩, .refuted 0⟩, point, 0, .of [], 0, id⟩⟩
theorem no_more_than_was_asked.case3 : case% no_more_than_was_asked at 3 covering w.holds 1 (p - 1) := by
  obtain ⟨_, w, h⟩ := no_more_than_was_asked
  exact ⟨⟨w, h, 1, by decide, h.2.2.2.1⟩, ⟨⟨fun _ _ => True, fun _ => True, fun _ => True⟩, 1, fun h => h trivial⟩⟩

/-- The record that names 8: all its conditions hold, and so does its claim. The other world has a record that is false. -/
theorem an_assumption_decides.case : case% an_assumption_decides covering w.holds r.job.claim 0 := by
  obtain ⟨_, w, h⟩ := an_assumption_decides
  exact ⟨⟨w, h, onEight, by decide, h.2.2.2.2.1⟩,
    ⟨⟨fun _ _ => False, fun _ => True, fun _ => True⟩, onEight,
      fun h => h point _ _ rfl trivial (fun _ _ => trivial) 0 (show 0 ∈ (FSet.of [0]).items by decide)⟩⟩
theorem an_assumption_decides.case2 : case% an_assumption_decides at 2 covering w.holds r.job.claim p ∧ ¬ w.holds 1 p := by
  obtain ⟨_, w, h⟩ := an_assumption_decides
  exact ⟨⟨w, h, onEight, by decide, point, _, _, rfl, h.2.1 _,
      fun x hx => by
        have hx : x ∈ (FSet.of [8]).items := hx
        obtain rfl : x = 8 := by simpa [FSet.of, FSet.insert] using hx
        exact h.2.2.1,
      0, show 0 ∈ (FSet.of [0]).items by decide, ⟨8, by decide, trivial⟩, h.2.2.2.2.1, h.2.2.2.2.2 0⟩,
    ⟨⟨fun _ _ => False, fun _ => True, fun _ => True⟩, onEight, point, 0, .of [], 0, id⟩⟩

/-- **Wrong**: an engine that says "held, everywhere" of whatever it is asked. -/
def saysHeld (j : Job) : Record := ⟨j, .held .all Base.sampler (.of [])⟩

/-- **The truth of records rejects it** where a claim is false. -/
theorem says_held_rejected (j : Job) : ¬ World.Truth ⟨fun _ _ => False, fun _ => True, fun _ => True⟩ (saysHeld j) :=
  fun h => h .all _ _ rfl trivial (fun _ _ => trivial) 0 trivial

end Spec3.Judge.Means

/-! ## Cases for the two sentences of page 9 that rest on other pages -/

namespace Spec3.Laws

/-- The law allows one answer, and not the same one for every input. -/
theorem g4_repaired.case : case% g4_repaired covering ∃ x x' y, L x y ∧ ¬ L x' y :=
  ⟨⟨Nat, Nat, fun x y => y = x + 1, fun x => some (x + 1), shape_is_functional _, fun x => ⟨_, rfl, rfl⟩,
      ⟨0, 1, 1, rfl, rfl, trivial⟩, ⟨0, trivial⟩, 0, 1, 1, rfl, by decide⟩,
    ⟨Nat, Nat, fun _ _ => True, some, fun h =>
      have e := (h.2 (fun _ => some 0)).1 fun _ => ⟨_, rfl, trivial⟩
      nomatch congrFun e 1⟩⟩

theorem g4_full.case : case% g4_full covering ∃ x x' y, L x y ∧ ¬ L x' y :=
  ⟨⟨Nat, Nat, fun x y => y = x + 1, fun x => some (x + 1), fun _ _ _ h => ⟨_, rfl, h⟩, _, fun _ => ⟨_, rfl, rfl⟩,
      ⟨0, trivial⟩, 0, 1, 1, rfl, by decide⟩,
    ⟨Nat, Nat, fun _ _ => True, some, fun _ => none, fun h => nomatch congrFun h 0⟩⟩

end Spec3.Laws

namespace Spec3.Ratchet
def shown (points : List Nat) (some : (Judge.FSet.of points).items ≠ []) : Judge.Ev :=
  .held (.only (.of points) some) Judge.Base.sampler (.of [])
def shows (e : Judge.Ev) : Man := [(⟨.shown, 1⟩, .shown (.of [e]))]

/-- The base showed a claim at one point. The candidate shows it at two, and so did its run. -/
theorem r1b_shown.case : case% r1b_shown covering B ≠ C ∧ s.records ≠ [] := by
  refine ⟨⟨shows (shown [0] (by decide)), shows (shown [0, 1] (by decide)), by decide,
    [⟨⟨1, Judge.Means.task⟩, shown [0, 1] (by decide)⟩], ?_, 1, .of [shown [0] (by decide)], rfl,
      shown [0] (by decide), by decide, ⟨1, .of [shown [0, 1] (by decide)], rfl, shown [0, 1] (by decide), by decide, trivial⟩, by decide, by decide⟩,
    ⟨[], [], [], 1, .of [shown [0] (by decide)], shown [0] (by decide), fun h => ?_⟩⟩
  · intro c s h e he
    by_cases hc : c = 1
    · subst hc
      obtain rfl : Shown.of [shown [0, 1] (by decide)] = s := by injection h with h; injection h
      exact ⟨_, List.mem_cons_self .., rfl, (List.mem_singleton.1 ((shown_of _).1 e he)).symm⟩
    · have : (shows (shown [0, 1] (by decide))).at ⟨.shown, c⟩ = none := by simp [shows, Man.at, Ne.symm hc]
      rw [this] at h; cases h
  · obtain ⟨_, hr, _⟩ := h
    cases hr

end Spec3.Ratchet
