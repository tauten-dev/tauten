import Spec3.P06Cases
import Spec3.P07Invariant
import Spec3.P07Search
/-!
# Page 7: cases in which the hypotheses of its theorems hold, and what its definitions reject

`case% t covering E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails. The cases of the
machine are states of the small world, which its step gives.
-/
namespace Spec3.Ratchet
open Spec3.Judge (Base Strength)
open Spec3.Judge.Case (k1 k2 k3 saw need)
namespace Case

/-- The promise for claim 1, shown on these inputs by a sampler. -/
def promise (k : Judge.Cov) : Key × Entry := (⟨.promise, 1⟩, .promise ⟨1, 1, 1, need k, (0, 0, 0)⟩)
def showed (k : Judge.Cov) : Key × Entry := (⟨.shown, 1⟩, .shown (.of [saw k]))
def record (k : Judge.Cov) : Judge.Record := ⟨⟨1, ⟨100, 0, 0, .evidence⟩⟩, saw k⟩
/-- A product with one claim, and the same when more is owed and was shown. -/
def less : Man := [promise k1, showed k1]
def more : Man := [promise k2, showed k2]
theorem rises : counted less more = 0 ∧ counted more less = 2 := by decide
theorem at_cons {k : Key} {e : Entry} {M : Man} {k'} : Man.at ((k, e) :: M) k' = if k = k' then some e else M.at k' := man_cons
/-- The claims that this product states. -/
theorem stated (k : Judge.Cov) : ∀ c p, Man.at [promise k, showed k] ⟨.promise, c⟩ = some (.promise p) → c ∈ [1] := by
  intro c p h
  simp only [promise, showed, at_cons, Key.mk.injEq, true_and] at h
  by_cases e : 1 = c
  · simp [← e]
  · simp [e, Man.at] at h
theorem green : Judge.judge (Judge.Tiers.owedAt (fun _ _ => need k2) [1] .d) [(record k2).job] [record k2] [] = .green := by decide
end Case
open Case

/-! ## The order, the marks and the count -/

theorem atLeast_trans.case : case% atLeast_trans covering a ≠ b ∧ b ≠ c :=
  ⟨⟨.seconds 3, .seconds 2, .seconds 1, by decide, by decide, by decide, by decide⟩, .seconds 1, .seconds 1, .seconds 2, by decide⟩
/-- What was shown in two orders is the same. -/
theorem tight_antisymm.case : case% tight_antisymm covering b ≠ c := by
  refine ⟨⟨some (.shown (.of [saw k1, .held k1 Base.verifier (.of [])])), some (.shown (.of [.held k1 Base.verifier (.of []), saw k1])),
    by decide, by decide, by decide⟩, some (.seconds 1), some (.seconds 2), ?_⟩
  show ¬ (some (Entry.seconds 1) = some (Entry.seconds 2)); decide
theorem markSpec_unique.case : case% markSpec_unique covering f (some (.seconds 1)) (some (.seconds 2)) = .looser :=
  ⟨⟨mark, mark, mark_spec, mark_spec, by decide⟩, mark, fun _ _ => .same, fun h => by
    have := congrFun (congrFun h (some (.seconds 1))) (some (.seconds 2)); revert this; decide⟩
/-- Two keys are looser where less is promised and less was shown. -/
theorem Case.two_marks (k : Key) : k ∈ countedWith mark more less ↔ mark (more.at k) (less.at k) = .looser ∨ mark (more.at k) (less.at k) = .incomparable :=
  (mem_countedWith rfl).trans counts_iff
theorem count_spec.case : case% count_spec covering L.length = 2 :=
  ⟨⟨more, less, _, counted_nodup mark more less, two_marks, rises.2⟩, more, less, [], by decide⟩
theorem countSpec_unique.case : case% countSpec_unique covering f more less = 2 :=
  ⟨⟨counted, counted, count_spec, count_spec, ⟨more, less, _, counted_nodup mark more less, two_marks, trivial⟩,
      ⟨more, less, _, counted_nodup mark more less, two_marks, trivial⟩, by decide⟩, counted, cNone, fun h => by
    have := congrFun (congrFun h more) less; revert this; decide⟩
/-- A comparer that sees everything but what was shown. -/
theorem wrong_comparers_rejected.case : case% wrong_comparers_rejected covering f more less = 1 :=
  ⟨⟨cShownIgnored, by simp, by decide⟩, counted, fun h => h count_spec⟩
/-- A new claim with one draw, where the default asks for two. -/
theorem below_default_counts.case : case% below_default_counts covering B ≠ [] ∧ counted B C = 0 :=
  ⟨⟨need k2, 2, ⟨1, 1, 1, need k1, (0, 0, 0)⟩, less, less, by decide, by decide, by decide, by decide⟩,
    need k1, 2, ⟨1, 1, 1, need k1, (0, 0, 0)⟩, less, less, by decide⟩
theorem shown_lasts.case : case% shown_lasts covering ∃ r ∈ R, r.job.task.purpose = .fresh ∧ r.ev ≠ e :=
  ⟨⟨1, [record k1, ⟨⟨1, ⟨100, 1, 0, .fresh⟩⟩, saw k3⟩], saw k1, by decide, ⟨⟨1, ⟨100, 1, 0, .fresh⟩⟩, saw k3⟩, by decide, rfl, by decide⟩,
    1, [], saw k1, by decide⟩
theorem same_draws_kept.case : case% same_draws_kept covering Judge.sampled draw n ≠ Judge.sampled draw n' :=
  ⟨⟨id, 0, 1, by decide, Base.sampler, .of [], by decide⟩, id, 1, 0, Base.sampler, .of [], by decide⟩
/-- A claim with the stream 0, 1, 2 and so on, and with two bounds of its own. -/
def Case.own : Own := ⟨id, fun _ => k2, fun _ _ _ => by decide, .of []⟩
theorem floor_asks_no_less.case : case% floor_asks_no_less covering f.at o ≠ f'.at o :=
  ⟨⟨.need (.draws 0) Strength.sampled.admits, .need (.draws 1) Strength.sampled.admits, by decide, own, by decide⟩,
    .need (.draws 1) Strength.sampled.admits, .need (.draws 0) Strength.sampled.admits, own, by decide⟩
/-- A text of the policy that no kind has, and the same text changed. -/
theorem rest_counts.case : case% rest_counts covering b.ordered = c.ordered ∧ b.ordered ≠ [] :=
  ⟨⟨fun l => l.length, ⟨less, [(1, 1)]⟩, ⟨less, []⟩, by decide, rfl, by decide⟩,
    fun l => l.length, ⟨less, []⟩, ⟨less, []⟩, by decide⟩
/-- Two samples of one claim. What stays is the larger one, and it stands for both. -/
theorem shown_of.case : case% shown_of covering l.length = 2 :=
  ⟨⟨[saw k1, saw k2], saw k2, by decide, rfl⟩, [], saw k1, by decide⟩
theorem shown_of.case2 : case% shown_of at 2 covering e ∉ (Shown.of l).records :=
  ⟨⟨[saw k1, saw k2], saw k1, by decide, by decide⟩, [], saw k1, by rintro ⟨_, h, _⟩; exact absurd h List.not_mem_nil⟩

/-! ## What a count of 0 means -/

/-- More is owed than in the base, and the candidate shows it. -/
theorem r1a.case : case% r1a covering B ≠ C ∧ m t c = need k2 ∧ p.min = need k1 ∧ R ≠ [] :=
  ⟨⟨less, more, by decide, fun _ _ => need k2, [1], .d, [(record k2).job], [record k2], [], stated k2, green, 1,
      ⟨1, 1, 1, need k1, (0, 0, 0)⟩, by decide, ⟨1, ⟨1, 1, 1, need k2, (0, 0, 0)⟩, by decide, trivial⟩, by decide, rfl, rfl, by decide⟩,
    less, [], fun _ _ => need k2, [], .d, [], [], [], 1, ⟨1, 1, 1, need k1, (0, 0, 0)⟩, by rintro ⟨_, h, _⟩; cases h⟩
/-- The other parts of it: no record refutes the claim, and the minimum of the base is met. Another claim is refuted, which nobody owes. -/
def Case.other : Judge.Record := ⟨⟨5, ⟨100, 0, 0, .evidence⟩⟩, .refuted 7⟩
def Case.was (k : Judge.Cov) : Promise := ⟨1, 1, 1, need k, (0, 0, 0)⟩
theorem Case.green_beside : Judge.judge (Judge.Tiers.owedAt (fun _ _ => need k2) [1] .d) [(record k2).job] [record k2, other] [] = .green := by decide
theorem Case.both_met : more.at ⟨.promise, 1⟩ = some (.promise (was k2)) ∧ AtLeast (.promise (was k2)) (.promise (was k1)) ∧
    Judge.Sat [record k2, other] 1 (need k2) ∧ (need k2 = (was k2).min → Judge.Sat [record k2, other] 1 (was k1).min) := by
  obtain ⟨p', h⟩ := r1a (B := less) (C := more) (by decide) (stated k2) green_beside (c := 1) (p := was k1) (by decide)
  have e : p' = was k2 := Entry.promise.inj (Option.some.inj (h.1.symm.trans (by decide)))
  rwa [e] at h
theorem r1a.case2 : case% r1a at 2 covering r = other ∧ m t c ≠ p.min :=
  ⟨⟨less, more, by decide, fun _ _ => need k2, [1], .d, [(record k2).job], [record k2, other], [], stated k2, green_beside, 1, was k1, by decide, was k2, both_met, other,
      by decide, ⟨1, was k2, by decide, trivial⟩, rfl, by decide⟩,
    less, [], fun _ _ => need k2, [], .d, [], [other], [], 5, was k1, was k1, other, fun h => h ⟨rfl, 7, rfl⟩⟩
theorem r1a.case3 : case% r1a at 3 covering p'.min ≠ p.min :=
  ⟨⟨less, more, by decide, fun _ _ => need k2, [1], .d, [(record k2).job], [record k2, other], [], stated k2, green_beside, 1, was k1, by decide, was k2, both_met, rfl,
      ⟨1, was k2, by decide, trivial⟩, by decide⟩,
    less, [], fun _ _ => need k2, [], .d, [], [], [], 5, was k1, was k1, fun h => by rw [← Judge.sat_iff] at h; revert h; decide⟩
theorem r1a.case4 : case% r1a at 4 covering r = other ∧ p'.min ≠ p.min :=
  ⟨⟨less, more, by decide, fun _ _ => need k2, [1], .d, [(record k2).job], [record k2, other], [], stated k2, green_beside, 1, was k1, by decide, was k2, both_met, rfl, other,
      by decide, ⟨1, was k2, by decide, trivial⟩, rfl, by decide⟩,
    less, [], fun _ _ => need k2, [], .d, [], [other], [], 5, was k1, was k1, other, fun h => h ⟨rfl, 7, rfl⟩⟩

/-- One engine more is asked. -/
theorem r1a_policy.case : case% r1a_policy covering B ≠ C ∧ ∃ s, B.at k = some (.tasks s) := by
  refine ⟨⟨[(⟨.tasks, 1⟩, .tasks (.of [1]))], [(⟨.tasks, 1⟩, .tasks (.of [1, 2]))], by decide, ⟨.tasks, 1⟩, by decide, by decide, _, rfl⟩,
    [(⟨.pin, 1⟩, .fixed 1)], [], ⟨.pin, 1⟩, fun h => ?_⟩
  have := h.2.2.2.2.1 1 rfl; cases this
/-- Each kind of entry by itself: fewer bases, a higher default, more tasks, fewer seconds, and fewer effects. A hash and a relaxation stay
as they are, beside something new. -/
theorem r1a_policy.case2 : case% r1a_policy at 2 covering B ≠ C :=
  ⟨⟨[(⟨.admits, 1⟩, .admits (.of [1, 2]))], [(⟨.admits, 1⟩, .admits (.of [1]))], by decide, ⟨.admits, 1⟩, by decide, .of [1, 2], rfl, by decide⟩,
    [], [], ⟨.admits, 1⟩, .of [], by rintro ⟨_, h, _⟩; cases h⟩
theorem r1a_policy.case3 : case% r1a_policy at 3 covering B ≠ C :=
  ⟨⟨[(⟨.floor, 1⟩, .floor .structural)], [(⟨.floor, 1⟩, .floor (.need (.draws 1) (.of [])))], by decide, ⟨.floor, 1⟩, by decide, .structural, rfl, by decide⟩,
    [], [], ⟨.floor, 1⟩, .structural, by rintro ⟨_, h, _⟩; cases h⟩
theorem r1a_policy.case4 : case% r1a_policy at 4 covering B ≠ C :=
  ⟨⟨[(⟨.tasks, 1⟩, .tasks (.of [1]))], [(⟨.tasks, 1⟩, .tasks (.of [1, 2]))], by decide, ⟨.tasks, 1⟩, by decide, .of [1], rfl, by decide⟩,
    [], [], ⟨.tasks, 1⟩, .of [], by rintro ⟨_, h, _⟩; cases h⟩
theorem r1a_policy.case5 : case% r1a_policy at 5 covering B ≠ C :=
  ⟨⟨[(⟨.seconds, 1⟩, .seconds 60)], [(⟨.seconds, 1⟩, .seconds 50)], by decide, ⟨.seconds, 1⟩, by decide, 60, rfl, by decide⟩,
    [], [], ⟨.seconds, 1⟩, 60, by rintro ⟨_, h, _⟩; cases h⟩
theorem r1a_policy.case6 : case% r1a_policy at 6 covering B ≠ C :=
  ⟨⟨[(⟨.pin, 1⟩, .fixed 3)], [(⟨.pin, 1⟩, .fixed 3), (⟨.tasks, 1⟩, .tasks (.of [1]))], by decide, ⟨.pin, 1⟩, by decide, 3, rfl, by decide⟩,
    [], [], ⟨.pin, 1⟩, 3, by decide⟩
theorem r1a_policy.case7 : case% r1a_policy at 7 covering B ≠ C :=
  ⟨⟨[(⟨.relaxation, 1⟩, .relaxation 3)], [(⟨.relaxation, 1⟩, .relaxation 3), (⟨.tasks, 1⟩, .tasks (.of [1]))], by decide, ⟨.relaxation, 1⟩, by decide, 3, rfl, by decide⟩,
    [], [], ⟨.relaxation, 1⟩, 3, by decide⟩
theorem r1a_policy.case8 : case% r1a_policy at 8 covering B ≠ C :=
  ⟨⟨[(⟨.budget, 1⟩, .budget (.of [1, 2]) (by decide))], [(⟨.budget, 1⟩, .budget (.of [1]) (by decide))], by decide, ⟨.budget, 1⟩, by decide, .of [1], by decide, rfl, by decide⟩,
    [], [], ⟨.budget, 1⟩, .of [], by rintro ⟨_, _, h, _⟩; cases h⟩
/-- One claim of the base, and a run that showed more. -/
theorem compared_after_the_engines.case : case% compared_after_the_engines covering R ≠ [] ∧ e ∈ s.records :=
  ⟨⟨less, [promise k2], [1], [record k2], by decide, 1, .of [saw k1], by decide, saw k1, by decide, by decide⟩,
    less, [], [], [], 1, .of [saw k1], saw k1, by decide⟩
theorem Case.keyed (k : Judge.Cov) : Man.Keyed [promise k, showed k] := by
  intro k' e h
  simp only [promise, showed, at_cons] at h
  split at h
  · rename_i hk; subst hk; cases h; rfl
  · split at h
    · rename_i hk; subst hk; cases h; rfl
    · cases h
theorem r2.case : case% r2 covering A ≠ B ∧ B ≠ C :=
  ⟨⟨less, more, [promise k3, showed k3], keyed k1, keyed k3, by decide, by decide, ⟨⟨.promise, 1⟩, _, rfl, trivial⟩, ⟨⟨.promise, 1⟩, _, rfl, trivial⟩, by decide, by decide⟩, more, more, less, by decide⟩
/-- As the page had it first: another entry came, and the minimum stayed. -/
theorem r1_what_holds.case : case% r1_what_holds covering B ≠ C ∧ ∃ m, B.at k = some (.minimum m) := by
  refine ⟨⟨pi, [(0, .minimum (.held (.sampled 1000 0) [1]))], [(0, .minimum (.held (.sampled 1000 0) [1])), (1, .subject)], by decide, 0, by decide, _, rfl⟩,
    pi, [(0, .pin 1)], [], 0, fun h => ?_⟩
  have := h.2.1 1 rfl; cases this
/-- And each kind of entry by itself, beside a subject that is new. -/
theorem r1_what_holds.case2 : case% r1_what_holds at 2 covering B ≠ C :=
  ⟨⟨pi, [(0, .statement 5)], [(0, .statement 5), (1, .subject)], by decide, 0, 5, rfl, by decide⟩, pi, [], [], 0, 5, by decide⟩
theorem r1_what_holds.case3 : case% r1_what_holds at 3 covering B ≠ C :=
  ⟨⟨pi, [(0, .pin 5)], [(0, .pin 5), (1, .subject)], by decide, 0, 5, rfl, by decide⟩, pi, [], [], 0, 5, by decide⟩
theorem r1_what_holds.case4 : case% r1_what_holds at 4 covering B ≠ C :=
  ⟨⟨pi, [(0, .minimum (.held (.sampled 1000 0) [1]))], [(0, .minimum (.held (.sampled 1000 0) [1])), (1, .subject)], by decide, 0, _, rfl, by decide⟩,
    pi, [], [], 0, .held (.sampled 1000 0) [1], by rintro ⟨_, h, _⟩; cases h⟩
theorem r1_what_holds.case5 : case% r1_what_holds at 5 covering B ≠ C :=
  ⟨⟨pi, [(0, .bound 1 2 3)], [(0, .bound 2 2 4)], by decide, 0, 1, 2, 3, rfl, by decide⟩, pi, [], [], 0, 1, 2, 3, by rintro ⟨_, _, _, h, _⟩; cases h⟩
theorem r1_what_holds.case6 : case% r1_what_holds at 6 covering B ≠ C :=
  ⟨⟨pi, [(0, .subject)], [(0, .subject), (1, .subject)], by decide, 0, rfl, by decide⟩, pi, [], [], 0, by decide⟩
theorem r1_what_holds.case7 : case% r1_what_holds at 7 covering B ≠ C :=
  ⟨⟨pi, [(0, .relaxation 1)], [(0, .relaxation 2)], by decide, 0, 2, rfl, by decide⟩, pi, [], [], 0, 2, by rintro ⟨_, h⟩; cases h⟩

/-! ## What the definitions reject -/

/-- Two samples, of which one says more, are one record and not two. -/
def Case.both : List Judge.Ev := [saw k1, saw k2]
theorem both_are_not_apart : ¬ Apart Case.both := by unfold Apart; decide
/-- A candidate without an entry, and one that raises the time of a tier. -/
def Case.gone : Option Entry := none
def Case.slower : Entry := .seconds 120
theorem looser_is_not_tight : ¬ Tight Case.gone (less.at ⟨.promise, 1⟩) ∧ ¬ AtLeast Case.slower (.seconds 60) := by decide
theorem no_count_rejected : ¬ CountSpec cNone := wrong_comparers_rejected _ (by simp)

/-- A commit moves the pin from one released version to another. -/
theorem released_only.case : case% released_only covering n = 1 ∧ base.pins ≠ now.pins :=
  let pin (n : Nat) : Man := [(toolPin, .fixed n)]
  let says : Reader := fun _ => some (pin 2)
  ⟨⟨[1, 2], ⟨pin 1, 5⟩, ⟨pin 2, 5⟩, says, says, pin 1, 0, 1, by decide, by decide, by decide⟩,
    [1], ⟨pin 1, 5⟩, ⟨pin 2, 5⟩, says, says, pin 1, 0, 1, fun ⟨_, _, d, hd, h⟩ => by
      cases List.mem_singleton.1 hd; exact absurd h (by decide)⟩

/-- The pin of the candidate is 2 and that of the base is 1. Both tools read the candidate and agree. -/
def Case.pin (n : Nat) : Man := [(toolPin, .fixed n)]
def Case.reads : Reader := fun _ => some (pin 2)
theorem Case.moved : across ⟨pin 1, 5⟩ ⟨pin 2, 5⟩ reads reads (pin 1) 0 = some 1 := by decide
theorem pin_change_alone.case : case% pin_change_alone covering n = 1 ∧ base.pins ≠ now.pins :=
  ⟨⟨⟨pin 1, 5⟩, ⟨pin 2, 5⟩, reads, reads, pin 1, 0, 1, moved, rfl, by decide⟩,
    ⟨pin 1, 5⟩, ⟨pin 2, 5⟩, fun _ => none, reads, pin 1, 0, 1, by rintro ⟨_, _, h, _⟩; cases h⟩
theorem pin_change_alone.case2 : case% pin_change_alone at 2 covering n = 1 ∧ base.pins ≠ now.pins := by
  obtain ⟨o, c, h⟩ := pin_change_alone.1 1 moved
  exact ⟨⟨⟨pin 1, 5⟩, ⟨pin 2, 5⟩, reads, reads, pin 1, 0, 1, moved, o, ⟨c, h⟩, c, h, toolPin, rfl, rfl, by decide⟩,
    ⟨pin 1, 5⟩, ⟨pin 2, 5⟩, reads, reads, pin 1, 0, 1, [], [], toolPin, by decide⟩
theorem pin_change_alone.case3 : case% pin_change_alone at 3 covering n = 1 ∧ base.pins ≠ now.pins := by
  obtain ⟨o, c, h⟩ := pin_change_alone.1 1 moved
  exact ⟨⟨⟨pin 1, 5⟩, ⟨pin 2, 5⟩, reads, reads, pin 1, 0, 1, moved, o, ⟨c, h⟩, c, h, by decide, rfl, by decide⟩,
    ⟨pin 1, 5⟩, ⟨pin 2, 6⟩, reads, reads, pin 1, 0, 1, [], [], by decide⟩
theorem pin_change_alone.case4 : case% pin_change_alone at 4 covering n = 1 ∧ p = 1 ∧ p' = 2 := by
  obtain ⟨o, c, h⟩ := pin_change_alone.1 1 moved
  exact ⟨⟨⟨pin 1, 5⟩, ⟨pin 2, 5⟩, reads, reads, pin 1, 0, 1, moved, o, ⟨c, h⟩, c, h, toolPin, 1, 2, by decide, by decide, rfl, by decide, rfl, rfl, rfl⟩,
    ⟨pin 1, 5⟩, ⟨pin 2, 5⟩, reads, reads, pin 1, 0, 0, [], [], toolPin, 1, 2, by decide⟩
/-- The old tool cannot read the candidate, and the new one can. Then both can, and the old one does not see the new pin. -/
theorem pin_change_alone.case5 : case% pin_change_alone at 5 covering new tree ≠ none :=
  ⟨⟨⟨pin 1, 5⟩, ⟨pin 2, 5⟩, fun _ => none, reads, pin 1, 0, .inl rfl, by decide⟩, ⟨pin 1, 5⟩, ⟨pin 2, 5⟩, reads, reads, pin 1, 0, by decide⟩
theorem pin_change_alone.case6 : case% pin_change_alone at 6 covering c = now.pins :=
  ⟨⟨⟨pin 1, 5⟩, ⟨pin 2, 5⟩, fun _ => some (pin 1), reads, pin 1, 0, pin 1, pin 2, toolPin, rfl, rfl, by decide, rfl⟩,
    ⟨pin 1, 5⟩, ⟨pin 2, 5⟩, reads, reads, pin 1, 0, [], [], toolPin, by decide⟩

end Spec3.Ratchet

namespace Spec3.Oracle
open Spec3.Ratchet (Man Key Entry Tight)
namespace Case
def pin : Key := ⟨.pin, 1⟩
/-- The baseline 1 has a pin. The first one and the baseline 2 do not. -/
def man : Option Nat → Man
  | some 1 => [(pin, .fixed 1)]
  | _ => []
theorem keyed : ∀ m, (man m).Keyed := fun m k e h => by
  unfold man at h; split at h
  · simp only [Man.at, List.find?_cons, List.find?_nil] at h
    split at h
    · rename_i hk; cases h; rw [← of_decide_eq_true hk]; exact .inl rfl
    · cases h
  · cases h
/-- The owner reads nothing. -/
def unread : Option Nat → List (Option Nat × Key) := fun _ => []
def read : Option Nat → List (Option Nat × Key)
  | some 2 => [(some 1, pin)]
  | _ => []
theorem counted (k : Key) (h : ¬ Tight ((man (some 2)).at k) ((man (some 1)).at k)) : (some 1, k) ∈ read (some 2) := by
  by_cases hk : pin = k
  · subst hk; exact List.mem_singleton.2 rfl
  · refine absurd ?_ h
    rw [show (man (some 1)).at k = none from by simp [man, Man.at, hk], show (man (some 2)).at k = none from rfl]; trivial
end Case
open Case
theorem holds_next.case : case% holds_next covering q = some 2 ∧ b = some 1 ∧ Tight ((man q).at pin) ((man b).at pin) = False :=
  ⟨⟨man, read, some 2, some 1, [none], allHidden_none.1 (by decide), keyed, counted, ⟨[some 1], none, [], rfl, pin, trivial⟩, ⟨some 1, pin, .fixed 1, rfl, trivial⟩, ⟨pin, by decide, trivial⟩, rfl, rfl,
      by simp [man, pin, Man.at, Tight, Entry.relaxes]⟩,
    man, fun _ => [], some 2, some 1, [none], fun h => by have := allHidden_none.2 h; revert this; decide⟩
theorem holds_next.case2 : case% holds_next at 2 covering q = some 2 ∧ b = some 1 :=
  ⟨⟨man, read, some 2, some 1, [none], allHidden_none.1 (by decide), keyed, counted, [some 2], some 1, [none], rfl, pin,
      ⟨[some 1], none, [], rfl, pin, trivial⟩, ⟨some 1, pin, .fixed 1, rfl, trivial⟩, ⟨pin, by decide, trivial⟩, rfl, rfl⟩,
    man, unread, some 2, some 1, [none], [some 2], some 1, [none], pin, by unfold Kept; decide⟩
/-- Nobody read that the baseline 2 has lost the pin. -/
theorem unread_is_silent : ¬ Holds man unread [some 2, some 1, none] := fun h => by
  have := allHidden_none.2 h; revert this; decide
theorem tight_trans.case : case% tight_trans covering a = some (.seconds 3) ∧ c = some (.seconds 1) :=
  ⟨⟨⟨.seconds, 1⟩, some (.seconds 3), some (.seconds 2), some (.seconds 1), fun e h => by cases h; rfl, fun e h => by cases h; rfl,
      by decide, by decide, ⟨_, rfl, trivial⟩, ⟨_, rfl, trivial⟩, rfl, rfl⟩,
    ⟨.seconds, 1⟩, some (.seconds 1), some (.seconds 2), some (.seconds 3), by decide⟩
end Spec3.Oracle

namespace Spec3.Server
open Spec3.Judge hiding Cov
open Spec3.Judge.Tiers Spec3.Ledger Small
open Spec3.Ratchet (Man counted)

/-! ## The machine -/
namespace Case

theorem reachable_play {w : World} {st : State} (h : Reachable w st) (events : List Event) : Reachable w (play {} w st events) := by
  induction events generalizing st with
  | nil => exact h
  | cons e events ih => exact ih (h.step e)
/-- What a script gives is reachable. -/
theorem reachable {w : World} (acts : List Act) : Reachable w (script {} w acts) := by
  have go : ∀ st, Reachable w st → Reachable w (acts.foldl (act {} w) st) := by
    induction acts with
    | nil => exact fun _ h => h
    | cons a acts ih =>
      refine fun st h => ih _ ?_
      cases a with
      | ev e => exact h.step e
      | rest n => exact reachable_play h _
      | whole c => exact reachable_play (reachable_play (h.step _) _) _
      | read c => exact reachable_play (reachable_play (h.step _) _) _
  exact go _ .start

def nobody : Going := { commit := 0, tier := .d, again := [] }
def _root_.Spec3.Server.State.run (st : State) (n : Nat) : Going := st.runs[n]?.getD nobody

/-- The law of commit 2 is refuted. Commit 3 keeps the code and asks for less. The owner has read that, and it may be merged. -/
def refuted : World := world [first, commit 2 [1] [wrong], commit 3 [2, 1] [weak]]
def read : State := script {} refuted ([.whole 1] ++ red 1 2 ++ [.ev (.start 3 .d), .rest 2, .ev (.complete 2 []), .ev (.acknowledge 2)])
theorem may_read : MayAccept refuted read 2 (read.run 2) := may_accept (by decide +kernel)
/-- The run of commit 2 was stopped before it had an answer. Commit 3 is the same, and its run has every answer. -/
def silence : World := world [first, commit 2 [1] [mend], commit 3 [2, 1] [mend]]
def again : State := script {} silence ([.whole 1, .ev (.start 2 .d), .ev (.stop 1), .ev (.start 3 .d), .rest 2, .ev (.complete 2 [])])
theorem may_again : MayAccept silence again 2 (again.run 2) := may_accept (by decide +kernel)
/-- Commit 3 takes the law out, the owner has read that, and it may be merged. -/
def without : World := world [first, commit 2 [1] [mend], commit 3 [2, 1] []]
def lost : State := script {} without ([.whole 1, .whole 2, .ev (.start 3 .d), .rest 2, .ev (.complete 2 []), .ev (.acknowledge 2)])
theorem may_lost : MayAccept without lost 2 (lost.run 2) := may_accept (by decide +kernel)
/-- And it is merged and released. -/
def gone : State := script {} without [.whole 1, .whole 2, .read 3]
/-- The same runs, and nobody read anything. -/
def silent : State := { gone with reads := [] }
theorem keyed {works : List Work} (h : ∀ x ∈ works, x.rest = []) : (world works).toSources.Keyed := by
  intro c e he
  have : ∃ x : Work, x.rest = [] ∧ (world works).toSources.of c = x.reading := by
    refine ⟨(works.find? (·.name == c)).getD { name := c }, ?_, rfl⟩
    cases hc : works.find? (·.name == c) with
    | none => rfl
    | some x => exact h x (List.mem_of_find?_eq_some hc)
  obtain ⟨x, hx, hr⟩ := this
  rw [hr] at he
  simp only [Work.reading, hx, List.mem_singleton] at he
  subst he; simp [Ratchet.Entry.Fits]
/-- A run of commit 2 goes on, and has found the counterexample. -/
def going : State := script {} refuted (.whole 1 :: draws 1 2)
def found : Found := ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, 1⟩
/-- What is refuted, or has no answer, before a merge. -/
def missed (f : Failure) : Missed := ⟨.c, 1, Small.need, f⟩

abbrev Breaking : Breaks := fun m d c y => breaks m d c y = true
theorem told {works : List Work} (honest : ∀ x ∈ works, x.reads = id) (c : Nat) : ∃ x : Work, x.reads = id ∧ (world works).of c = x.reading := by
  refine ⟨(works.find? (·.name == c)).getD { name := c }, ?_, rfl⟩
  cases h : works.find? (·.name == c) with
  | none => rfl
  | some x => exact honest x (List.mem_of_find?_eq_some h)
/-- In the small world the tool of the base says what is so. -/
theorem honest : Honest Breaking refuted read where
  fails c k y p hp hf := by
    obtain ⟨x, hx, e⟩ := told (works := [first, commit 2 [1] [wrong], commit 3 [2, 1] [weak]]) (by simp [first, commit]) c
    rw [show refuted.of c = x.reading from e] at hp hf ⊢
    rw [promise_eq] at hp
    simp only [Work.reading, List.find?_append, List.find?_map, hx, id] at hp hf ⊢
    have same : (fun p : Point => p.claim == k) = (fun s : Claim × Ratchet.Promise => s.1 == k) ∘ fun p : Point => (p.claim, law p.law) := rfl
    rw [← same] at hp
    cases hq : x.points.find? (·.claim == k) with
    | none => rw [hq] at hf; cases hf
    | some q => rw [hq] at hp hf; cases hp; exact hf
  old c e y hw ho := by
    obtain ⟨x, hx, e'⟩ := told (works := [first, commit 2 [1] [wrong], commit 3 [2, 1] [weak]]) (by simp [first, commit]) c
    rw [show refuted.of c = x.reading from e'] at ho ⊢
    simp only [Work.reading, hw] at ho ⊢
    cases hq : x.points.find? (·.claim == e.what.claim) with
    | none => rw [hq] at ho; cases ho
    | some q =>
      rw [hq] at ho
      simp only [Option.some.injEq, Bool.not_eq_true'] at ho
      exact fun h => by
        have h : breaks e.what.promise.meaning 1 (some q.code) y = true := h
        rw [ho] at h; cases h
  refutes n g here f hf y p hy _ he := by
    have all : ∀ g ∈ read.runs, ∀ f ∈ g.found, (match f.record.job.task.purpose, f.record.ev with
        | .replay _, .refuted _ => true
        | _, _ => false) = false := by decide +kernel
    have := all g (List.mem_of_getElem? here) f hf
    rw [hy, he] at this; cases this
  replays n g here f hf y p hy hp _ := by
    have all : ∀ g ∈ read.runs, ∀ f ∈ g.found, (match f.record.job.task.purpose, (refuted.of g.commit).tree.promise f.record.job.claim with
        | .replay y, some p => breaks p.meaning p.domain ((refuted.of g.commit).code f.record.job.claim) y
        | _, _ => false) = false := by decide +kernel
    have := all g (List.mem_of_getElem? here) f hf
    rw [hy, hp] at this; exact fun h => by cases h.symm.trans this

end Case
open Case

theorem frozen.case : case% frozen covering g.phase = .failed ∧ events.length = 3 :=
  ⟨⟨refuted, 1, read.run 1, [.admit 1 found, .stop 1, .merge 1], read, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    refuted, 1, nobody, [], {}, by intro h; cases h⟩
theorem nothing_is_heard_after_the_end.case : case% nothing_is_heard_after_the_end covering (g.run w.toSources n).valid f = true :=
  ⟨⟨refuted, read, 1, read.run 1, by decide +kernel, by decide +kernel, found, by decide +kernel⟩,
    refuted, script {} refuted [.ev (.start 2 .d)], 0, nobody, ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, 0⟩, by decide +kernel⟩
theorem green_leaves_no_entry.case : case% green_leaves_no_entry covering g.phase = .failed ∧ g.errors = [] :=
  ⟨⟨refuted, read, reachable _, 1, read.run 1, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    refuted, read, 1, { read.run 1 with phase := .passed }, by
      intro h; have := (h.1 (by decide)).2.2; revert this; decide +kernel⟩
theorem green_leaves_no_entry.case2 : case% green_leaves_no_entry at 2 covering g.phase = .passed ∧ s = .c :=
  ⟨⟨silence, again, reachable _, 2, again.run 2, by decide +kernel, by decide +kernel, .c, by decide +kernel, by decide +kernel, rfl⟩,
    { refuted with read := ⟨fun c => { refuted.of c with stated := [] }⟩ }, {}, 0, nobody, .d, by decide +kernel⟩
/-- An entry for the code 1, and a tree with that code. -/
def Case.entry : Ledger.Entry := ⟨0, ⟨1, budget, .of [], some 1, .unmet⟩⟩
def Case.code1 : Ledger.Tree := ⟨[], fun _ => some 1, fun _ _ => true⟩
/-- The owner read the list of a commit with other code than the one that failed. -/
theorem _root_.Spec3.Ledger.binds_until_read.case : case% binds_until_read covering settled acks t e = false ∧ a.code e.what.claim = some 2 :=
  ⟨⟨[⟨fun _ => some 2, [entry]⟩], code1, entry, ⟨fun _ => some 2, [entry]⟩, by simp, by simp, by decide, rfl⟩,
    [], code1, entry, ⟨fun _ => some 1, [entry]⟩, by decide⟩
theorem missed_is_kept.case : case% missed_is_kept covering g.phase = .running ∧ m.tier = .c :=
  ⟨⟨refuted, going, 1, going.run 1, by decide +kernel, missed (.refuted 7), by decide +kernel, .inr rfl, by decide +kernel⟩,
    refuted, {}, 1, nobody, missed (.refuted 7), by rintro ⟨_, _, h⟩; exact absurd h List.not_mem_nil⟩
theorem ledger_only_grows.case : case% ledger_only_grows covering x.entry.run = 1 ∧ e = .stop 1 :=
  ⟨⟨refuted, going, (ledger {} refuted.toSources going).headD ⟨.a, .waived, ⟨0, ⟨0, budget, .of [], none, .unmet⟩⟩⟩, by decide +kernel, .stop 1, by decide +kernel⟩,
    refuted, {}, ⟨.a, .waived, ⟨0, ⟨0, budget, .of [], none, .unmet⟩⟩⟩, .stop 1, by
      rintro (h | ⟨_, h, _⟩)
      · revert h; decide +kernel
      · cases h⟩
theorem release_keeps.case : case% release_keeps covering x.entry.run = 1 ∧ st.reads = [] :=
  ⟨⟨silence, again, 2, again.run 2, may_again, (ledger {} silence.toSources again).headD ⟨.a, .waived, ⟨0, ⟨0, budget, .of [], none, .unmet⟩⟩⟩,
      by decide +kernel, by decide +kernel⟩,
    silence, {}, 0, nobody, ⟨.c, .waived, ⟨0, ⟨5, budget, .of [], none, .unmet⟩⟩⟩, by
      rintro (⟨_, h, _⟩ | ⟨h, _⟩)
      · cases h
      · exact absurd h (by decide +kernel)⟩
/-- The same run, and its commit was the baseline before it. -/
def Case.twice : State := script {} without [.whole 1, .whole 2, .ev (.start 2 .d), .rest 2, .ev (.complete 2 [])]
theorem release_from_passed.case : case% release_from_passed covering st.tagged = [1, 0] ∧ st.merged = [1, 0] :=
  ⟨⟨without, twice, .release 2, 2, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    without, {}, .stop 0, 0, fun h => by cases h.1⟩
theorem only_a_merge_moves.case : case% only_a_merge_moves covering st.baseline = some 1 ∧ st.reads ≠ [] :=
  ⟨⟨without, lost, .merge 2, by decide +kernel, by decide +kernel⟩, without, {}, .stop 0, by rintro ⟨_, _, h, _⟩; cases h⟩
theorem merged_passed.case : case% merged_passed covering st.merged = [2, 1, 0] :=
  ⟨⟨without, gone, reachable _, by decide +kernel⟩, without, { merged := [0, 0] }, by decide⟩
theorem merged_passed.case2 : case% merged_passed at 2 covering st.merged = [2, 1, 0] ∧ n = 1 :=
  ⟨⟨without, gone, reachable _, 1, by decide +kernel, by decide +kernel, rfl⟩, without, { merged := [0] }, 0, fun ⟨_, h, _⟩ => by cases h⟩
theorem man_stays.case2 : case% man_stays at 2 covering b = some 1 ∧ st.baseline = some 2 :=
  ⟨⟨without, gone, reachable _, some 1, by decide +kernel, .release 2, 1, rfl, rfl, by decide +kernel⟩,
    without, {}, some 0, .start 2 .d, 0, by decide +kernel⟩
theorem man_stays.case : case% man_stays covering b = some 1 ∧ st.baseline = some 2 :=
  ⟨⟨without, gone, reachable _, some 1, by decide +kernel, .release 2, by decide +kernel⟩,
    without, script {} without [.whole 1, .ev (.start 2 .d)], some 1, .admit 1 ⟨⟨⟨1, sampling⟩, .held (covers [1, 2]) Base.sampler (.of [])⟩, 0, 1⟩,
      fun h => by have := h.1; revert this; decide +kernel⟩
/-- The law was in the baseline, and the next one has lost it. The owner has read that. In the state where nobody has, the loss is silent. -/
theorem no_loss_is_silent.case : case% no_loss_is_silent covering st.merged = [2, 1, 0] ∧
    (report {} w.toSources (lost) 2 (lost.run 2)).looser.length = 3 :=
  ⟨⟨without, keyed (by simp [first, commit]), gone, reachable _, ⟨1, (Ratchet.toolPin, .fixed 1), by decide, trivial⟩, by decide +kernel⟩,
    without, silent, fun h => by
      have := Oracle.allHidden_none.2 h
      revert this; decide +kernel⟩
theorem no_loss_is_silent.case2 : case% no_loss_is_silent at 2 covering st.merged = [2, 1, 0] ∧ m = some 1 :=
  ⟨⟨without, keyed (by simp [first, commit]), gone, reachable _, [some 2], some 1, [some 0, none],
      by decide +kernel, ⟨.promise, 1⟩, ⟨1, (Ratchet.toolPin, .fixed 1), by decide, trivial⟩, by decide +kernel, rfl⟩,
    without, silent, [some 2], some 1, [some 0, none], ⟨.promise, 1⟩, by unfold Oracle.Kept; decide +kernel⟩
theorem no_number_hides_a_loss.case : case% no_number_hides_a_loss covering st.baseline = some 1 ∧ m = some 1 ∧ k = ⟨.promise, 1⟩ ∧ st.reads = [] :=
  ⟨⟨without, keyed (by simp [first, commit]), script {} without [.whole 1, .whole 2, .ev (.start 3 .c), .rest 2, .ev (.complete 2 [])], reachable _, 2, lost.run 2,
      [], [some 0, none], some 1, by decide +kernel, ⟨.promise, 1⟩, ⟨1, (Ratchet.toolPin, .fixed 1), by decide, trivial⟩, by decide +kernel⟩,
    without, silent, 2, gone.run 2, [some 2], [some 0, none], some 1, ⟨.promise, 1⟩, by
      unfold Oracle.Kept; decide +kernel⟩
/-- A run found the input 7, and was stopped before that was run again. The owner has read it with commit 3. -/
def Case.unproved : State := script {} refuted [.whole 1, .ev (.start 2 .d), .ev (.admit 1 found), .ev (.stop 1), .ev (.start 3 .d), .rest 2,
  .ev (.complete 2 []), .ev (.acknowledge 2)]
theorem not_run_again_is_read.case : case% not_run_again_is_read covering g'.phase = .stopped ∧ st.reads.length = 1 :=
  ⟨⟨refuted, unproved, 2, unproved.run 2, may_accept (by decide +kernel), 1, unproved.run 1, by decide +kernel, missed (.refuted 7),
      by decide +kernel, 7, rfl, by decide +kernel, by decide +kernel⟩,
    refuted, {}, 0, nobody, 1, nobody, missed (.refuted 7), 7, by rintro ⟨_, h, _⟩; cases h⟩
theorem no_silent_drop.case : case% no_silent_drop covering st.reads = [] ∧ g'.phase = .stopped :=
  ⟨⟨silence, again, reachable _, 2, again.run 2, by decide +kernel, may_again, 1, again.run 1, by decide +kernel, by decide +kernel,
      missed (.unanswered sampling), by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩,
    silence, {}, 0, nobody, 1, nobody, missed .unmet, by rintro ⟨_, h, _⟩; cases h⟩
theorem no_silent_release.case : case% no_silent_release covering (w.of g.commit).tree.promise m.claim ≠ (w.of g'.commit).tree.promise m.claim :=
  ⟨⟨Breaking, refuted, read, reachable _, honest, 2, read.run 2, by decide +kernel, may_read, 1, read.run 1, by decide +kernel,
      missed (.refuted 7), by decide +kernel, 7, rfl, by decide +kernel, by decide +kernel⟩,
    Breaking, refuted, {}, 0, nobody, 1, nobody, missed (.refuted 7), 7, by rintro ⟨_, h, _⟩; cases h⟩
theorem release_is_counted.case : case% release_is_counted covering st.baseline = some 1 :=
  ⟨⟨without, lost, 2, lost.run 2, may_lost, ⟨.promise, 1⟩, by decide +kernel, by decide +kernel⟩,
    without, {}, 0, nobody, ⟨.promise, 1⟩, by rintro ⟨_, h, _⟩; cases h⟩
/-- The owner reads that the law of commit 2 is gone. -/
def Case.shown : State := script {} without ([.whole 1, .whole 2, .ev (.start 3 .d), .rest 2, .ev (.complete 2 [])])
theorem what_is_read.case : case% what_is_read covering x.looser ≠ [] ∧ st.reads = [] :=
  ⟨⟨without, shown, .acknowledge 2, lost.reads.headD ⟨0, [], []⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    without, {}, .stop 0, ⟨0, [], []⟩, by rintro ⟨_, _, h, _⟩; cases h⟩
/-- Every job has its answer, and the run would be green. -/
def Case.answered : State := script {} silence [.whole 1, .ev (.start 2 .d), .rest 1]
theorem an_error_is_red.case : case% an_error_is_red covering (g.outcome w.toSources n).1 = .green ∧ X = [1] :=
  ⟨⟨silence, answered, 1, answered.run 1, [1], by decide +kernel, by decide +kernel, by decide, by decide +kernel, rfl⟩,
    silence, {}, 0, nobody, [1], by decide +kernel⟩
theorem candidates_tool_only_stops.case : case% candidates_tool_only_stops covering step {} w st e ≠ st ∧ step {} w' st e = st :=
  ⟨⟨silence, { silence with says := ⟨fun _ => []⟩ }, rfl, again, .merge 2, by decide +kernel⟩,
    silence, { silence with tools := ⟨[]⟩ }, {}, .start 1 .d, by
      rintro (h | ⟨⟨_, h | h⟩, _⟩)
      · revert h; decide +kernel
      · cases h
      · cases h⟩

/-- The baseline is of a run that was red. No events give this state. -/
def Case.mergedRed : State := { runs := [{ nobody with commit := 1, phase := .failed }], merged := [0] }
theorem merged_red_is_not_reachable : ¬ Reachable silence mergedRed := fun h => by
  obtain ⟨g, hg, p⟩ := (merged_passed h).2 0 (by decide)
  cases hg; cases p

end Spec3.Server
