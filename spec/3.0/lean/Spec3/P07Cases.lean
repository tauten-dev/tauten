import Spec3.P06Cases
import Spec3.P07Release
/-!
# Page 7: cases in which the hypotheses of its theorems hold, and what its definitions reject

`case% t with E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails. The cases of the
ledger and of the releases are the traces of their small worlds.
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

namespace Spec3.Ledger
open Spec3.Judge hiding Cov
open Trace

/-! ## The ledger -/
namespace Case

abbrev Breaking : Breaks := fun m _ c w => breaks m c w = true
/-- The owner read the list of a commit with the code that failed. -/
def ack : Ack := ⟨(tree [weak]).code, [entry]⟩
def readBook : Book := ⟨[entry], [ack]⟩
def asks (_ : Claim) (_ : Min) : List Task := [sampling]
def answers (points : List Point) : List Record := (jobs points).map (answer (tree points))
def failedRun : Step :=
  .ran (some (.verdict .red)) (tree [wrong]) (red second [wrong]).fails (owed [wrong]) (jobs [wrong]) (red second [wrong]).records
/-- Two engines are asked about claim 1, and the second gives no answer. -/
def two : Point := { mend with engines := [100, 101] }
def heard : List Record := [⟨⟨1, sampling⟩, held⟩, ⟨⟨2, sampling⟩, held⟩]
def shortRun : Step := .ran (some .overBudget) (tree [two]) (fun _ _ => false) (owed [two]) (jobs [two]) heard
def silent : Entry := ⟨0, (tree [two]).what 1 (law 10) (.unanswered (sampling 101))⟩

/-- What is stated for claims 1 and 2, and nothing else, is owed. -/
theorem stated {q : Point} (h1 : q.claim = 1) (c : Claim) (p : Ratchet.Promise) (h : (tree [q]).promise c = some p) : c ∈ [1, 2] := by
  simp only [Tree.promise, tree, other, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, Ratchet.man_cons, h1,
    Ratchet.Key.mk.injEq, true_and] at h
  by_cases e1 : 1 = c
  · simp [← e1]
  · by_cases e2 : 2 = c
    · simp [← e2]
    · simp [e1, e2, Ratchet.Man.at] at h
theorem isOwed (c : Claim) (p : Ratchet.Promise) (h : (tree [weak]).promise c = some p) : ∃ m, (c, m) ∈ owed [weak] := by
  have := stated (q := weak) rfl c p h
  simp at this
  rcases this with rfl | rfl <;> exact ⟨need, by decide⟩
/-- No witness is run in the candidate, and each counterexample in the ledger is one. -/
theorem right {b : Book} (h : ∀ e ∈ b.entries, ∀ w, e.what.failure = .refuted w → e = entry) :
    Right Breaking b (old (tree [weak])) (tree [weak]) (answers [weak]) where
  entries := fun e he w hw => by obtain rfl := h e he w hw; cases hw; decide
  replays := fun r hr w p hp => by
    have : ∀ r ∈ answers [weak], r.job.task.purpose = .evidence := by decide
    rw [this r hr] at hp; cases hp
  old := fun e he w hw ho => by obtain rfl := h e he w hw; exact absurd ho (by decide)
theorem onlyEntry : ∀ e ∈ readBook.entries, ∀ w, e.what.failure = .refuted w → e = entry :=
  fun _ he _ _ => List.mem_singleton.1 he
end Case
open Case

/-- One engine has answered and the other has not. -/
theorem unmet_is_kept.case : case% unmet_is_kept with (⟨c, sampling 101⟩ : Job) ∈ J ∧ ¬ Answered R ⟨c, sampling 101⟩ := by
  refine ⟨⟨0, tree [two], fun _ _ => false, owed [two], jobs [two], heard, 1, need, law 10, by decide, by decide, by decide, ?_⟩,
    0, tree [wrong], fun _ _ => true, [], [], (red second [wrong]).records, 1, need, law 10, fun h => ?_⟩
  · rw [← answered_iff]; decide
  · exact absurd (h.2.1 ⟨⟨1, sampling⟩, .refuted 7⟩ (by decide) 7 rfl rfl) (by decide)
/-- The code that failed is there under a law that asks for less, and the owner read that. -/
theorem refuted_code.case : case% refuted_code with e ∈ b.entries ∧ R ≠ [] :=
  ⟨⟨Breaking, readBook, old (tree [weak]), tree [weak], answers [weak], right onlyEntry, asks, owed [weak], 9, 0, [], by decide, isOwed,
      (tree []).man, by decide, entry, by decide, 7, .inl rfl, by decide, by decide, by decide⟩,
    Breaking, ⟨[entry], []⟩, old (tree [weak]), tree [weak], [], asks, [], 9, 0, [], [], entry, 7, by
      rintro ⟨_, h, _⟩; cases h⟩
theorem no_silent_release.case : case% no_silent_release with R ≠ [] ∧ t.promise c ≠ q.promise c := by
  have book : bookOf [.read ack, failedRun] = readBook := rfl
  refine ⟨⟨Breaking, [.read ack, failedRun], _, _, _, _, _, _, .tail _ (.head _), 1, need, law 10, ⟨⟨1, sampling⟩, .refuted 7⟩, 7,
      by decide, by decide, by decide, rfl, rfl, old (tree [weak]), tree [weak], answers [weak], book ▸ right onlyEntry, asks, owed [weak], 9, 0, [], by rw [book]; decide, isOwed,
      (tree []).man, by rw [book]; decide, by decide, by decide, by decide⟩,
    Breaking, [], none, tree [wrong], fun _ _ => true, [], [], [], 1, need, law 10, ⟨⟨1, sampling⟩, .refuted 7⟩, 7, old (tree []), tree [], [],
      asks, [], 9, 0, [], [], by rintro ⟨_, h, _⟩; cases h⟩
/-- Both engines are asked again, and answer. -/
theorem unmet_is_met.case : case% unmet_is_met with m tier e.what.claim = e.what.promise.min ∧ R ≠ [] :=
  ⟨⟨⟨[silent], []⟩, old (tree [two]), tree [two], fun _ _ => need, [1, 2], .d, answers [two], jobs [two], [], by decide, stated rfl,
      (tree []).man, by decide, silent, by decide, .inr ⟨_, rfl⟩, by decide, by decide⟩,
    ⟨[], []⟩, old (tree []), tree [], fun _ _ => need, [], .d, [], [], [], [], silent, by
      rintro ⟨_, h, _⟩; cases h⟩
theorem no_silent_drop.case : case% no_silent_drop with (∀ a, .read a ∉ h) ∧ R ≠ [] := by
  refine ⟨⟨[shortRun], _, _, _, _, _, _, .head _, 1, need, law 10, by decide, by decide, .unanswered (sampling 101),
      .inl ⟨_, rfl, by decide, ?_⟩, old (tree [two]), tree [two], fun _ _ => need, [1, 2], .d, answers [two], jobs [two], [], by decide, stated rfl,
      (tree []).man, by decide, ?_, by decide⟩,
    [], none, tree [two], fun _ _ => true, [], [], [], 1, need, law 10, .unmet, old (tree []), tree [], fun _ _ => need, [], .d, [], [], [], [], ?_⟩
  · rw [← answered_iff]; decide
  · intro a h; rcases List.mem_singleton.1 h
  · rintro (⟨_, h, _⟩ | ⟨_, h, _⟩)
    · cases h
    · cases h

end Spec3.Ledger

namespace Spec3.Release
open Spec3.Judge hiding Cov
open Spec3.Ledger Spec3.Ledger.Trace Spec3.Ledger.Case

/-! ## Publication -/

/-- While the run went on, a run of another commit had no answer about claim 2, which the candidate has as it was. -/
def Case.meanwhile : Entry := ⟨1, (tree []).what 2 (law 20) (.unanswered sampling)⟩
def Case.released : List Released := [⟨1, 1, [], (tree []).man⟩]
open Case
theorem nothing_new.case : case% nothing_new with now.entries ≠ began.entries ∧ now.binding t ≠ [] ∧ B ≠ [] :=
  ⟨⟨⟨[], []⟩, ⟨[meanwhile], []⟩, old (tree [mend]), tree [mend], released, released, by decide, List.Subset.refl _, by decide, by decide, by decide⟩,
    ⟨[], []⟩, ⟨[], []⟩, old (tree []), tree [], [], released, fun h => absurd h.1 (by decide)⟩
/-- And the owner had read, before, that the code of the candidate was refuted. -/
theorem published.case : case% published with now.entries ≠ began.entries ∧ entry ∈ now.entries ∧ R ≠ [] :=
  ⟨⟨Breaking, readBook, ⟨[meanwhile, entry], [ack]⟩, old (tree [weak]), tree [weak], answers [weak], released, released, by decide, List.Subset.refl _,
      right (fun e he w hw => by
        rcases List.mem_cons.1 he with rfl | he
        · cases hw
        · exact List.mem_singleton.1 he), asks, owed [weak], 9, 0, [], by decide, isOwed, (tree []).man, by decide, by decide, by decide, by decide⟩,
    Breaking, ⟨[], []⟩, ⟨[entry], []⟩, old (tree []), tree [], [], [], [], asks, [], 9, 0, [], [], fun h => absurd h.1 (by decide)⟩
/-- The candidate has two commits behind it, and takes out the law of the last one. -/
theorem against_the_last.case : case% against_the_last with main ≠ [] ∧ n = 2 :=
  ⟨⟨⟨2, 1, [1], (tree [mend]).man⟩, released, [2, 1], (tree []).man, 2, by decide, by decide, by decide⟩,
    ⟨2, 1, [1], (tree [mend]).man⟩, released, [1], (tree []).man, 0, fun h => absurd h.1 (by decide)⟩

end Spec3.Release
