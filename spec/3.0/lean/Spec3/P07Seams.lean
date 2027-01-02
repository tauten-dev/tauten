import Spec3.P10Omission
import Spec3.P12Cache
/-!
# Pages 6, 7, 10 and 12: what one part hands to the next

Each statement is a control: it holds of the design as it stands, and what it says must not be so. After the repair each of
them fails.
-/
namespace Spec3.Seams
open Spec3.Judge hiding Cov
open Spec3.Ratchet (Man Promise counted policy across)
open Spec3.Ledger Spec3.Ledger.Trace

/-- **The wrong input is run again.** The counterexample 7 was written down as 1, which is what it prints as. The same code is
green with a count of 0. -/
theorem witness_by_its_text :
    let printed : Ran := ⟨second, some (.verdict .red), [wrong], [⟨⟨1, sampling⟩, .refuted 1⟩, ⟨⟨2, sampling⟩, held⟩]⟩
    here.qualify [printed] third first [wrong] [] = (.green, 0) := by decide

/-- **A silent task is lost behind a counterexample.** Engine 100 refutes the claim and engine 101 gives no answer. The next
commit mends the code and takes engine 101 off. -/
theorem silent_beside_refuted :
    here.qualify [red second [{ wrong with engines := [100, 101] }]] third first [mend] [] = (.green, 0) := by decide

/-- **Green at the smoke tier, and the stored minimum is not satisfied.** One claim about every accepted answer. -/
theorem stored_minimum_at_smoke :
    let full : Min := .need .all Strength.explored.admits (.of [])
    judge [(1, .structural)] [] [] [] = .green ∧ sat [] (1, full) = false := by decide

/-- **Two readers that disagree about a pin, and a count of 0.** -/
theorem pins_disagree : across (fun _ => some [(⟨.pin, 1⟩, .fixed 2)]) (fun _ => some [(⟨.pin, 1⟩, .fixed 1)])
    [(⟨.pin, 1⟩, .fixed 1)] 0 = some 0 := by decide

/-- **The comparison before the engines does not see what they showed.** -/
theorem compared_before_the_engines :
    let shown (assumes : FSet) : Man := [(⟨.shown, 1⟩, .shown (.of [.held .all Base.verifier assumes]))]
    counted (policy (shown (.of []))) (policy (shown (.of [1]))) = 0 ∧ counted (shown (.of [])) (shown (.of [1])) = 1 := by decide

/-- **Red at the smoke tier and green at the full one**, with the same tree, records, errors and run. The smoke job reports
one run of its two, which is no more than it may. -/
theorem smoke_hidden_by_full :
    let job (config : Nat) : Job := ⟨0, ⟨300, 0, config, .evidence⟩⟩
    let runs (l : List Nat) (h : (FSet.of l).items ≠ []) : Judge.Cov := .only (.of l) h
    let need (k : Judge.Cov) : Min := .need k (.of [Base.replayer]) (.of [])
    let grant (j : Job) : Grant := ⟨if j.task.config = 1 then runs [1, 2] (by decide) else runs [1, 2, 3] (by decide), Base.replayer, .of []⟩
    let found : List Found := [⟨⟨job 1, .held (runs [1] (by decide)) Base.replayer (.of [])⟩, 0, 9⟩,
      ⟨⟨job 2, .held (runs [1, 2, 3] (by decide)) Base.replayer (.of [])⟩, 0, 9⟩]
    let smoke : Run := ⟨9, false, [job 1], fun _ => 0, grant⟩
    let full : Run := ⟨9, false, [job 1, job 2], fun _ => 0, grant⟩
    smoke.judge [(0, need (runs [1, 2] (by decide)))] found [] = .red ∧
      full.judge [(0, need (runs [1, 2, 3] (by decide)))] found [] = .green := by decide

/-- **Another limit, and no description.** The budget of a sampler goes from 60 to 59 seconds. The name of its task stays, and
the job is another one. Then no name of tasks describes both runs, so what is said about a count of 0 says nothing here. -/
theorem no_name_describes_both :
    let task (seconds : Nat) : Task := ⟨100, 0, seconds, .evidence⟩
    let given (seconds : Nat) (R : List Record) : Omission.Given := ⟨[(1, need)], [⟨1, task seconds⟩], R, []⟩
    let old := given 60 []
    let new := given 59 [⟨⟨1, task 59⟩, held⟩]
    old.color = .red ∧ new.color = .green ∧ ∀ (A B : Man) (name : Task → Nat), counted (policy A) (policy B) = 0 →
      name (task 60) = name (task 59) → Omission.Describes A name [] old → ¬ Omission.Describes B name [] new := by
  refine ⟨by decide, by decide, fun A B name zero same ha hb => ?_⟩
  have h := (Omission.owing_less_is_counted ha hb zero (by decide) (by decide)).2.2 ⟨1, ⟨100, 0, 60, .evidence⟩⟩ (by simp) (by simp)
  cases h

end Spec3.Seams
