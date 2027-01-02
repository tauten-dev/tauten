import Spec3.P06Cases
import Spec3.P12Cache
/-!
# Page 12: cases in which the hypotheses of its theorems hold, and what its definitions reject

`case% t covering E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Cache
/-- A key that forgets the second of two parts. -/
theorem q2_necessary.case : case% q2_necessary covering i ≠ j :=
  ⟨⟨Bool × Bool, Bool, Bool, Prod.fst, Prod.snd, (true, true), (true, false), rfl, by decide, by decide⟩,
    Bool, Bool, Bool, id, id, true, true, fun ⟨run, h⟩ => h fun i j e => congrArg run e⟩
end Spec3.Cache

namespace Spec3.Judge.Tiers
open Spec3.Judge.Case
namespace Case

/-- Claim 0 is a law on two inputs, and every other claim is a budget. -/
def kind : Claim → Kind
  | 0 => .law k2
  | _ => .rule
def allows (_ : Claim) : FSet := .of []
def own : Tier → Claim → List Task
  | .b, 0 => [job.task]
  | _, _ => []
abbrev min (t : Tier) (c : Claim) : Min := defaultMin (kind c) (allows c) t
theorem fine : ∀ c, (kind c).Fine := fun c => by unfold kind; split <;> exact trivial
theorem green : judge (owedAt min [0, 1] .d) (planAt own min [0, 1] [] .d) [shown k2] [] = .green := by decide
theorem empty_red (R : List Record) (X : List Err) : judge [] [] R X = .red := V3 fun _ _ h => nomatch h
/-- A table that asks for less at the last tier. -/
def falls (t : Tier) (_ : Claim) : Min := if t = .d then .structural else need k1
theorem falls_rejected : ¬ Rising falls := fun h => absurd (h.rises .c .d 0 (by decide)) (by decide)
/-- A bound that is smaller before a release than before a merge. -/
def worse : Claim → Kind := fun _ => .world k1 k2 k1
end Case
open Spec3.Judge.Tiers.Case

theorem default_tiers_nested.case : case% default_tiers_nested covering defaultMin (kind 0) (allows 0) .b = need k2 :=
  ⟨⟨kind, allows, fine, rfl⟩, worse, allows, fun h => absurd (h.rises .c .d 0 (by decide)) (by decide)⟩
theorem every_answer_needs_all.case : case% every_answer_needs_all covering e.label = .explored :=
  ⟨⟨.held .all Base.explorer (.of []), .of [], by decide, by decide⟩, saw k1, .of [], by rintro ⟨_, _, h⟩; cases h⟩
def Case.stream : Ratchet.Own := ⟨id, fun _ => k2, fun _ _ _ => by decide, .of []⟩
theorem default_is_the_floor.case : case% default_is_the_floor covering t = .c ∧ defaultMin k o.allows t ≠ .structural :=
  ⟨⟨stream, 1, .law (sampled id 1), rfl, .c, rfl, by decide⟩, stream, 1, .law k3, .c, by decide⟩
/-- Two runs of one tree with a budget. One has a record file of another run, and the other has none. -/
theorem q0.case : case% q0 covering found ≠ [] ∧ found' = [] ∧ v = .green := by
  refine ⟨⟨Unit, Unit, fun _ _ => ([(1, .structural)], []), (), (), ?_, Case.tasks, { run with plan := [] }, { run with plan := [], nonce := 3 }, rfl, rfl,
      [⟨shown k1, 0, 9⟩], [], true, true, .green, .green, by decide, by decide, ⟨1, .structural, by simp, trivial⟩, by simp, rfl, rfl⟩,
    Unit, Unit, fun _ _ => ([], []), (), (), fun _ _ => [], run, run, [], [], true, true, .green, .red, by decide⟩
  intro c m h; cases List.mem_singleton.1 h; exact .inr rfl
theorem q1.case : case% q1 covering t ≠ t' ∧ planAt own m claims again t' ≠ [] :=
  ⟨⟨own, min, [0, 1], [], .b, .d, [shown k2], [], default_tiers_nested fine, by decide, green, by decide, by decide⟩,
    own, min, [0, 1], [], .b, .d, [], [], by decide⟩
/-- The small set before a merge and the full one at the release, each of which reports all its runs. -/
theorem q1_admitted.case : case% q1_admitted covering t ≠ t' ∧ planAt own m claims again t ≠ [] ∧ planAt own m claims again t ≠ planAt own m claims again t' :=
  ⟨⟨Smoke.own, Smoke.min, [0], [], Smoke.run, Smoke.found (Smoke.runs [1, 2]), [], .c, .d, by decide, by decide, by decide, by decide, by decide⟩,
    Smoke.own, Smoke.min, [0], [], Smoke.run, [], [], .c, .d, by decide⟩
theorem clean_checkout.case : case% clean_checkout covering t = .d ∧ R ≠ [] :=
  ⟨⟨kind, allows, own, [0, 1], [], .d, [shown k2], green, rfl, by decide⟩, kind, allows, own, [], [], .d, [], by decide⟩
theorem role_by_name.case : case% role_by_name covering r.tier = .d ∧ r.aim = .fresh :=
  ⟨⟨⟨100, .d, .fresh⟩, ⟨100, .d, .fresh⟩, rfl, by decide⟩, ⟨100, .d, .fresh⟩, ⟨100, .d, .evidence⟩, by decide⟩
/-- The smoke tier showed enough, and it is not the tier of the run. -/
theorem judgeAt_green.case : case% judgeAt_green covering s ≠ t ∧ judgeAt own m claims again run found X t = .green :=
  ⟨⟨Smoke.own, Smoke.min, [0], [], Smoke.run, Smoke.found (Smoke.runs [1, 2]), [], .d, .c, by decide, by decide, by decide⟩,
    Smoke.own, Smoke.min, [0], [], Smoke.run, [], [], .d, .c, by decide⟩
/-- The smoke tier of the example showed too little, and the ledger asked for a job too. And where the ledger asks about a claim that is not
there, a job has no answer, and no entry can say so. -/
theorem verdict_and_ledger.case : case% verdict_and_ledger covering (outcomeAt own m claims again run found X t).1 = .red ∧ X = [] ∧ found ≠ [] :=
  ⟨⟨Smoke.own, Smoke.min, [0], [Smoke.job 1], Smoke.run, Smoke.found (Smoke.runs [1]), [], .d, by decide, ⟨Smoke.job 1, by decide, trivial⟩, by decide⟩,
    fun _ _ => [], fun _ _ => .structural, [0], [⟨5, (Smoke.job 1).task⟩], Smoke.run, [], [], .c, fun h =>
      absurd (h.2 ⟨rfl, fun s _ => by cases s <;> decide, by decide⟩) (by decide)⟩
theorem verdict_and_ledger.case2 : case% verdict_and_ledger at 2 covering s ≠ t ∧ (outcomeAt own m claims again run found X t).1 = .red :=
  ⟨⟨Smoke.own, Smoke.min, [0], [Smoke.job 1], Smoke.run, Smoke.found (Smoke.runs [1]), [], .d, by decide, .c, by decide, ⟨Smoke.job 1, by decide, trivial⟩, by decide⟩,
    Smoke.own, Smoke.min, [], [], Smoke.run, [], [], .d, .c, by decide⟩
end Spec3.Judge.Tiers

namespace Spec3.Judge.Key
open Spec3.Cache (Prog Body)
namespace Case
open Spec3.Judge.Key
/-- Function 0 calls function 1. Function 5 is called by nobody, and differs in the second program. -/
def before : Prog := fun g => if g = 0 then .call 1 else .const g
def after : Prog := fun g => if g = 5 then .const 7 else before g
theorem reached {g : Nat} (h : Cone before [0] g) : g = 0 ∨ g = 1 := by
  refine (cone_least (p := before) (roots := [0])).2.2 (fun g => g = 0 ∨ g = 1) (by simp) ?_ g h
  rintro g h (rfl | rfl) hc <;> simp_all [before, Body.calls]
theorem same (g : Nat) (h : Cone before [0] g) : before g = after g := by rcases reached h with rfl | rfl <;> rfl
/-- The same program, in which function 1 gives another number. -/
def changed : Prog := fun g => if g = 1 then .const 9 else before g
end Case
open Spec3.Judge.Key.Case

theorem outside_the_cone.case : case% outside_the_cone covering p ≠ q ∧ Cone p roots g ∧ p g = b :=
  ⟨⟨before, after, [0], same, 1, .const 1, ⟨0, cone_least.1 0 (by simp), trivial⟩, fun h => absurd (congrFun h 5) (by decide),
      cone_least.2.1 0 1 (cone_least.1 0 (by simp)) (by decide), rfl⟩,
    before, changed, [0], 1, .const 1, fun h =>
      absurd (h.1 ⟨cone_least.2.1 0 1 (cone_least.1 0 (by simp)) (by decide), rfl⟩).2 (by decide)⟩
theorem table_is_enough.case : case% table_is_enough covering p ≠ q ∧ Cache.eval p fuel f x = 1 :=
  ⟨⟨before, after, [0], same, 0, by simp, 2, true, ⟨0, cone_least.1 0 (by simp), trivial⟩, fun h => absurd (congrFun h 5) (by decide), by decide⟩,
    before, changed, [0], 0, 2, true, by decide⟩
/-- Function 0 is a root, it calls function 1, and those two are all. -/
theorem cone_least.case : case% cone_least covering Cone p roots 1 :=
  ⟨⟨before, [0], 0, by simp, cone_least.2.1 0 1 (cone_least.1 0 (by simp)) (by decide)⟩, before, [0], 5, fun h => by rcases reached h with h | h <;> cases h⟩
theorem cone_least.case2 : case% cone_least at 2 covering h ∉ roots :=
  ⟨⟨before, [0], 0, 1, cone_least.1 0 (by simp), by decide, by decide⟩, before, [0], 0, 5, fun h => by rcases reached h with h | h <;> cases h⟩
theorem cone_least.case3 : case% cone_least at 3 covering g ∉ roots ∧ ¬ S 5 := by
  refine ⟨⟨before, [0], fun g => g = 0 ∨ g = 1, by simp, ?_, 1, cone_least.2.1 0 1 (cone_least.1 0 (by simp)) (by decide), ⟨0, by simp, trivial⟩,
    ⟨0, 1, .inl rfl, by decide, trivial⟩, by decide, by decide⟩, before, [0], fun _ => False, 0, id⟩
  rintro g h (rfl | rfl) hc <;> simp_all [before, Body.calls]
/-- A hash that is the input itself, for an engine that reads the kind of the claim. -/
theorem q2.case : case% q2 covering i = lawOfA ∧ engine lawOfA ≠ engine lawOfB :=
  ⟨⟨Input, Bool, id, fun _ => True, fun _ _ _ _ h => h, sampler, lawOfA, lawOfA, trivial, trivial, rfl, ⟨lawOfA, lawOfA, trivial, trivial, rfl, trivial⟩, rfl, by decide⟩,
    Input, Bool, id, fun _ => True, sampler, lawOfA, lawOfB, by decide⟩

/-- The law about `a`, where `a` is another function. -/
def Case.another : Input := { lawOfA with table := (0, .const 10) :: lawOfA.table.tail }
theorem Case.claim_is_the_same (g : Nat) (hg : Cone lawOfA.prog (lawOfA.stated.map (·.2)) g) : lawOfA.prog g = Case.another.prog g := by
  have : g ∈ [2, 3, 4] := by
    refine cone_least.2.2 (· ∈ [2, 3, 4]) (fun f hf => ?_) (fun g h hg hh => ?_) g hg
    · revert hf; simp [Input.stated, lawOfA]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [Input.prog, lawOfA, List.lookup, Body.calls] at hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl <;> rfl
theorem seed_forgets_the_body.case : case% seed_forgets_the_body covering i.prog 0 ≠ j.prog 0 :=
  ⟨⟨lawOfA, Case.another, rfl, rfl, rfl, rfl, Case.claim_is_the_same, ⟨2, cone_least.1 2 (by decide), trivial⟩, by decide⟩, lawOfA, { lawOfA with draw := 1 },
    fun h => absurd (congrArg Seed.draw h) (by decide)⟩
theorem seed_sees_the_claim.case : case% seed_sees_the_claim covering i ≠ j :=
  ⟨⟨lawOfA, Case.another, seed_forgets_the_body rfl rfl rfl rfl Case.claim_is_the_same, by decide⟩, lawOfA, { lawOfA with kind := 2 },
    fun h => absurd h.1 (by decide)⟩
theorem seed_sees_the_claim.case2 : case% seed_sees_the_claim at 2 covering i ≠ j ∧ g = 2 :=
  ⟨⟨lawOfA, Case.another, seed_forgets_the_body rfl rfl rfl rfl Case.claim_is_the_same, 2, cone_least.1 2 (by decide), by decide⟩, lawOfA, { lawOfA with table := [] }, 2,
    fun h => absurd h.2 (by decide)⟩
end Spec3.Judge.Key
