import Spec3.P06Cases
import Spec3.P07Invariant
import Spec3.P07Search
/-!
# Page 7: cases in which the hypotheses of its theorems hold, and what its definitions reject

`case% t with E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails. The cases of the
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

theorem atLeast_trans.case : case% atLeast_trans with a ≠ b ∧ b ≠ c :=
  ⟨⟨.seconds 3, .seconds 2, .seconds 1, by decide, by decide, by decide, by decide⟩, .seconds 1, .seconds 1, .seconds 2, by decide⟩
/-- What was shown in two orders is the same. -/
theorem tight_antisymm.case : case% tight_antisymm with b ≠ c := by
  refine ⟨⟨some (.shown (.of [saw k1, .held k1 Base.verifier (.of [])])), some (.shown (.of [.held k1 Base.verifier (.of []), saw k1])),
    by decide, by decide, by decide⟩, some (.seconds 1), some (.seconds 2), ?_⟩
  show ¬ (some (Entry.seconds 1) = some (Entry.seconds 2)); decide
theorem markSpec_unique.case : case% markSpec_unique with f (some (.seconds 1)) (some (.seconds 2)) = .looser :=
  ⟨⟨mark, mark, mark_spec, mark_spec, by decide⟩, mark, fun _ _ => .same, fun h => by
    have := congrFun (congrFun h (some (.seconds 1))) (some (.seconds 2)); revert this; decide⟩
theorem countSpec_unique.case : case% countSpec_unique with f more less = 2 :=
  ⟨⟨counted, counted, count_spec, count_spec, by decide⟩, counted, cNone, fun h => by
    have := congrFun (congrFun h more) less; revert this; decide⟩
/-- A comparer that sees everything but what was shown. -/
theorem wrong_comparers_rejected.case : case% wrong_comparers_rejected with f more less = 1 :=
  ⟨⟨cShownIgnored, by simp, by decide⟩, counted, fun h => h count_spec⟩
/-- A new claim with one draw, where the default asks for two. -/
theorem below_default_counts.case : case% below_default_counts with B ≠ [] ∧ counted B C = 0 :=
  ⟨⟨need k2, 2, ⟨1, 1, 1, need k1, (0, 0, 0)⟩, less, less, by decide, by decide, by decide, by decide⟩,
    need k1, 2, ⟨1, 1, 1, need k1, (0, 0, 0)⟩, less, less, by decide⟩
theorem shown_lasts.case : case% shown_lasts with ∃ r ∈ R, r.job.task.purpose = .fresh ∧ r.ev ≠ e :=
  ⟨⟨1, [record k1, ⟨⟨1, ⟨100, 1, 0, .fresh⟩⟩, saw k3⟩], saw k1, by decide, ⟨⟨1, ⟨100, 1, 0, .fresh⟩⟩, saw k3⟩, by decide, rfl, by decide⟩,
    1, [], saw k1, by decide⟩
theorem same_draws_kept.case : case% same_draws_kept with Judge.sampled draw n ≠ Judge.sampled draw n' :=
  ⟨⟨id, 0, 1, by decide, Base.sampler, .of [], by decide⟩, id, 1, 0, Base.sampler, .of [], by decide⟩
/-- A claim with the stream 0, 1, 2 and so on, and with two bounds of its own. -/
def Case.own : Own := ⟨id, fun _ => k2, fun _ _ _ => by decide, .of []⟩
theorem floor_asks_no_less.case : case% floor_asks_no_less with f.at o ≠ f'.at o :=
  ⟨⟨.need (.draws 0) Strength.sampled.admits, .need (.draws 1) Strength.sampled.admits, by decide, own, by decide⟩,
    .need (.draws 1) Strength.sampled.admits, .need (.draws 0) Strength.sampled.admits, own, by decide⟩
/-- A text of the policy that no kind has, and the same text changed. -/
theorem rest_counts.case : case% rest_counts with b.ordered = c.ordered ∧ b.ordered ≠ [] :=
  ⟨⟨fun l => l.length, ⟨less, [(1, 1)]⟩, ⟨less, []⟩, by decide, by decide, rfl, by decide⟩,
    fun l => l.length, ⟨less, []⟩, ⟨less, []⟩, by decide⟩

/-! ## What a count of 0 means -/

/-- More is owed than in the base, and the candidate shows it. -/
theorem r1a.case : case% r1a with B ≠ C ∧ m t c = need k2 ∧ p.min = need k1 ∧ R ≠ [] :=
  ⟨⟨less, more, by decide, fun _ _ => need k2, [1], .d, [(record k2).job], [record k2], [], stated k2, green, 1,
      ⟨1, 1, 1, need k1, (0, 0, 0)⟩, by decide, by decide, rfl, rfl, by decide⟩,
    less, [], fun _ _ => need k2, [], .d, [], [], [], 1, ⟨1, 1, 1, need k1, (0, 0, 0)⟩, by rintro ⟨_, h, _⟩; cases h⟩
/-- One engine more is asked. -/
theorem r1a_policy.case : case% r1a_policy with B ≠ C ∧ ∃ s, B.at k = some (.tasks s) := by
  refine ⟨⟨[(⟨.tasks, 1⟩, .tasks (.of [1]))], [(⟨.tasks, 1⟩, .tasks (.of [1, 2]))], by decide, ⟨.tasks, 1⟩, by decide, by decide, _, rfl⟩,
    [(⟨.pin, 1⟩, .fixed 1)], [], ⟨.pin, 1⟩, fun h => ?_⟩
  have := h.2.2.2.2.1 1 rfl; cases this
/-- One claim of the base, and a run that showed more. -/
theorem compared_after_the_engines.case : case% compared_after_the_engines with R ≠ [] ∧ e ∈ s.records :=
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
theorem r2.case : case% r2 with A ≠ B ∧ B ≠ C :=
  ⟨⟨less, more, [promise k3, showed k3], keyed k1, keyed k3, by decide, by decide, by decide, by decide⟩, more, more, less, by decide⟩
/-- As the page had it first: another entry came, and the minimum stayed. -/
theorem r1_what_holds.case : case% r1_what_holds with B ≠ C ∧ ∃ m, B.at k = some (.minimum m) := by
  refine ⟨⟨pi, [(0, .minimum (.held (.sampled 1000 0) [1]))], [(0, .minimum (.held (.sampled 1000 0) [1])), (1, .subject)], by decide, 0, by decide, _, rfl⟩,
    pi, [(0, .pin 1)], [], 0, fun h => ?_⟩
  have := h.2.1 1 rfl; cases this

/-! ## What the definitions reject -/

/-- Two samples, of which one says more, are one record and not two. -/
def Case.both : List Judge.Ev := [saw k1, saw k2]
theorem both_are_not_apart : ¬ Apart Case.both := by unfold Apart; decide
/-- A candidate without an entry, and one that raises the time of a tier. -/
def Case.gone : Man := []
def Case.slower : Entry := .seconds 120
theorem looser_is_not_tight : ¬ Tight (Case.gone.at ⟨.promise, 1⟩) (less.at ⟨.promise, 1⟩) ∧ ¬ AtLeast Case.slower (.seconds 60) := by decide
theorem no_count_rejected : ¬ CountSpec cNone := wrong_comparers_rejected _ (by simp)

/-- A commit moves the pin from one released version to another. -/
theorem released_only.case : case% released_only with n = 1 ∧ base.pins ≠ now.pins :=
  let pin (n : Nat) : Man := [(toolPin, .fixed n)]
  let says : Reader := fun _ => some (pin 2)
  ⟨⟨[1, 2], ⟨pin 1, 5⟩, ⟨pin 2, 5⟩, says, says, pin 1, 0, 1, by decide, by decide, by decide⟩,
    [1], ⟨pin 1, 5⟩, ⟨pin 2, 5⟩, says, says, pin 1, 0, 1, fun ⟨_, _, d, hd, h⟩ => by
      cases List.mem_singleton.1 hd; exact absurd h (by decide)⟩

end Spec3.Ratchet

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

def nobody : Going := { commit := 0, tier := .d, again := [], bases := [] }
def _root_.Spec3.Server.State.run (st : State) (n : Nat) : Going := st.runs[n]?.getD nobody

/-- The law of commit 2 is refuted. Commit 3 keeps the code and asks for less. The owner has read that, and it may be published. -/
def refuted : World := world [first, commit 2 [1] [wrong], commit 3 [2, 1] [weak]]
def read : State := script {} refuted ([.whole 1] ++ red 1 2 ++ [.ev (.start 3 .d), .rest 2, .ev (.complete 2 []), .ev (.acknowledge 2)])
theorem may_read : MayPublish refuted read 2 (read.run 2) := may_publish (by decide +kernel)
/-- The run of commit 2 was stopped before it had an answer. Commit 3 is the same, and its run has every answer. -/
def silence : World := world [first, commit 2 [1] [mend], commit 3 [2, 1] [mend]]
def again : State := script {} silence ([.whole 1, .ev (.start 2 .d), .ev (.stop 1), .ev (.start 3 .d), .rest 2, .ev (.complete 2 [])])
theorem may_again : MayPublish silence again 2 (again.run 2) := may_publish (by decide +kernel)
/-- Commit 3 takes the law out, the owner has read that, and it may be published. -/
def without : World := world [first, commit 2 [1] [mend], commit 3 [2, 1] []]
def lost : State := script {} without ([.whole 1, .whole 2, .ev (.start 3 .d), .rest 2, .ev (.complete 2 []), .ev (.acknowledge 2)])
theorem may_lost : MayPublish without lost 2 (lost.run 2) := may_publish (by decide +kernel)
/-- Commit 1 is released, and a second run of it has passed. -/
def twice : State := script {} silence [.whole 1, .ev (.start 1 .d), .rest 1, .ev (.complete 1 [])]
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
  replays n g here f hf y p hy hp _ := by
    have all : ∀ g ∈ read.runs, ∀ f ∈ g.found, (match f.record.job.task.purpose, (refuted.of g.commit).tree.promise f.record.job.claim with
        | .replay y, some p => breaks p.meaning p.domain ((refuted.of g.commit).code f.record.job.claim) y
        | _, _ => false) = false := by decide +kernel
    have := all g (List.mem_of_getElem? here) f hf
    rw [hy, hp] at this; exact fun h => by cases h.symm.trans this

/-- Commit 3 has commit 1 behind it. -/
def line (c : Nat) : Git := ⟨if c = 4 then 2 else 1, true, if c = 3 then [1] else []⟩
theorem ordered : Git.Ordered line where
  irrefl c h := by unfold line at h; simp only at h; split at h <;> simp_all
  trans a b c h h' := by
    unfold line at h h'; simp only at h h'
    split at h' <;> simp_all
end Case
open Case

theorem frozen.case : case% frozen with g.phase = .failed ∧ events.length = 3 :=
  ⟨⟨refuted, 1, read.run 1, [.admit 1 found, .stop 1, .publish 1], read, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    refuted, 1, nobody, [], {}, by rintro ⟨_, h, _⟩; cases h⟩
theorem nothing_is_heard_after_the_end.case : case% nothing_is_heard_after_the_end with (g.run w.toSources n).valid f = true :=
  ⟨⟨refuted, read, 1, read.run 1, by decide +kernel, by decide +kernel, found, by decide +kernel⟩,
    refuted, script {} refuted [.ev (.start 2 .d)], 0, nobody, ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, 0⟩, by decide +kernel⟩
theorem green_leaves_no_entry.case : case% green_leaves_no_entry with g.phase = .failed ∧ g.errors = [] :=
  ⟨⟨refuted, read, reachable _, 1, read.run 1, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    refuted, read, 1, { read.run 1 with phase := .passed }, by
      intro h; have := (h.1 (by decide)).2.2; revert this; decide +kernel⟩
theorem missed_is_kept.case : case% missed_is_kept with g.phase = .running ∧ m.tier = .c :=
  ⟨⟨refuted, going, 1, going.run 1, by decide +kernel, missed (.refuted 7), by decide +kernel, .inr rfl, by decide +kernel⟩,
    refuted, {}, 1, nobody, missed (.refuted 7), by rintro ⟨_, _, h⟩; exact absurd h List.not_mem_nil⟩
theorem ledger_only_grows.case : case% ledger_only_grows with x.entry.run = 1 ∧ e = .stop 1 :=
  ⟨⟨refuted, going, (ledger {} refuted.toSources going).headD ⟨.a, .waived, ⟨0, ⟨0, budget, .of [], none, .unmet⟩⟩⟩, by decide +kernel, .stop 1, by decide +kernel⟩,
    refuted, {}, ⟨.a, .waived, ⟨0, ⟨0, budget, .of [], none, .unmet⟩⟩⟩, .stop 1, by decide +kernel⟩
theorem release_keeps.case : case% release_keeps with x.entry.run = 1 ∧ st.reads = [] :=
  ⟨⟨silence, again, 2, again.run 2, may_again, (ledger {} silence.toSources again).headD ⟨.a, .waived, ⟨0, ⟨0, budget, .of [], none, .unmet⟩⟩⟩,
      by decide +kernel, by decide +kernel⟩,
    silence, {}, 0, nobody, ⟨.c, .waived, ⟨0, ⟨5, budget, .of [], none, .unmet⟩⟩⟩, by
      rintro (⟨_, h, _⟩ | ⟨h, _⟩)
      · cases h
      · exact absurd h (by decide +kernel)⟩
theorem release_from_passed.case : case% release_from_passed with g.again = [] ∧ st.released = [1] :=
  ⟨⟨silence, again, .publish 2, 2, again.run 2, { again.run 2 with phase := .published }, by decide +kernel, by decide +kernel,
      by decide +kernel, rfl, by decide +kernel⟩,
    silence, {}, .stop 0, 0, nobody, nobody, fun h => by cases h.1⟩
theorem released_once.case : case% released_once with st.released = [1] ∧ st.runs.length = 2 :=
  ⟨⟨silence, twice, reachable _, 0, 0, twice.run 0, twice.run 0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩,
    silence, {}, 0, 1, nobody, nobody, by decide⟩
theorem republishing_changes_nothing.case : case% republishing_changes_nothing with g.phase = .passed ∧ g.tier = .d :=
  ⟨⟨silence, twice, 1, twice.run 1, by decide +kernel, .inl (by decide +kernel), by decide +kernel⟩,
    silence, again, 2, nobody, by decide +kernel⟩
theorem bases_are_releases.case : case% bases_are_releases with released.length = 2 :=
  ⟨⟨line, [1, 3], 3, 1, by decide, by decide⟩, line, [], 3, 1, by decide⟩
theorem bases_by_set.case : case% bases_by_set with released ≠ released' ∧ b ∈ bases git released c :=
  ⟨⟨line, [1, 4], [4, 1, 4], by simp [or_comm], 3, 1, by decide⟩, line, [1], [], 3, 1, by decide⟩
theorem first_of_a_line_bases.case : case% first_of_a_line_bases with tips git released = [3] ∧ released.length = 2 :=
  ⟨⟨line, [1, 3], 4, .inl (by decide), 3, by decide, by decide⟩, line, [1, 4], 3, 4, by decide⟩
theorem each_release_has_a_base.case : case% each_release_has_a_base with r ∉ bases git released c :=
  ⟨⟨line, ordered, [1, 3], 4, 1, by decide, .inr (.inr (.inr (.inl (by decide)))), by decide⟩, line, [], 4, 1, by
    rintro ⟨_, h, _⟩; exact absurd h List.not_mem_nil⟩
theorem no_silent_drop.case : case% no_silent_drop with st.reads = [] ∧ g'.phase = .stopped :=
  ⟨⟨silence, again, reachable _, 2, again.run 2, by decide +kernel, may_again, 1, again.run 1, by decide +kernel, by decide +kernel,
      missed (.unanswered sampling), by decide +kernel, rfl, by decide +kernel⟩,
    silence, {}, 0, nobody, 1, nobody, missed .unmet, by rintro ⟨_, h, _⟩; cases h⟩
theorem no_silent_release.case : case% no_silent_release with (w.of g.commit).tree.promise m.claim ≠ (w.of g'.commit).tree.promise m.claim :=
  ⟨⟨Breaking, refuted, read, reachable _, honest, 2, read.run 2, by decide +kernel, may_read, 1, read.run 1, by decide +kernel,
      missed (.refuted 7), by decide +kernel, 7, rfl, by decide +kernel, by decide +kernel⟩,
    Breaking, refuted, {}, 0, nobody, 1, nobody, missed (.refuted 7), 7, by rintro ⟨_, h, _⟩; cases h⟩
theorem release_is_counted.case : case% release_is_counted with bases w.git.val st.released g.commit = [2] :=
  ⟨⟨without, lost, 2, lost.run 2, may_lost, (some 2, lost.manOf without.toSources 2), by decide +kernel, ⟨.promise, 1⟩, by decide +kernel, by decide +kernel⟩,
    without, {}, 0, nobody, (none, []), ⟨.promise, 1⟩, by rintro ⟨_, h, _⟩; cases h⟩
theorem main_moves_on.case : case% main_moves_on with m' ≠ m :=
  ⟨⟨silence, script {} silence [.whole 1, .ev (.start 2 .d), .rest 1], .complete 1 [], 0, 1,
      (script {} silence [.whole 1]).run 0, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩,
    silence, {}, .stop 0, 0, 1, nobody, by rintro (h | ⟨_, h, _⟩) <;> cases h⟩
theorem against_the_last.case : case% against_the_last with k = 3 :=
  ⟨⟨without.toSources, script {} without [.whole 1, .whole 2, .ev (.start 3 .c)], 2, 1, 3, { nobody with commit := 3, tier := .c }, lost.run 1, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩,
    without.toSources, {}, 0, 0, 0, nobody, nobody, by decide +kernel⟩
theorem candidates_tool_only_stops.case : case% candidates_tool_only_stops with step {} w st e ≠ st ∧ step {} w' st e = st :=
  ⟨⟨silence, { silence with says := ⟨fun _ => []⟩ }, rfl, again, .publish 2, by decide +kernel⟩,
    silence, { silence with tools := ⟨[]⟩ }, {}, .start 1 .d, by
      rintro (h | ⟨_, h, _⟩)
      · revert h; decide +kernel
      · cases h⟩

/-- One commit is released by two runs. No events give this state. -/
def Case.releasedTwice : State := { runs := [{ nobody with commit := 1, phase := .published }, { nobody with commit := 1, phase := .published }] }
theorem released_twice_is_not_reachable (w : World) : ¬ Reachable w releasedTwice := fun h =>
  absurd (released_once h (n := 0) (n' := 1) rfl rfl rfl rfl rfl) (by decide)

end Spec3.Server
