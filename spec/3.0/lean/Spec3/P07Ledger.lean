import Spec3.P07Ratchet
/-!
# Page 7: what the server keeps of a run that did not qualify

Two traces of the definitions as they stand: the server stores the manifest of a commit that it qualified, and nothing
of any other run.
-/
namespace Spec3.Ledger
open Spec3.Judge
open Spec3.Ratchet (Man Promise counted)

namespace Trace
/-- The sampler, on the draws that every run makes, and on draws that are new in this run. -/
def sampling : Task := ⟨100, 0, 0, .evidence⟩
def drawing (nonce : Nat) : Task := ⟨100, nonce, 0, .fresh⟩
def tasks (nonce : Nat) (_ : Claim) (_ : Min) : List Task := [sampling, drawing nonce]
def stated : Judge.Cov := .of [1, 2] (by simp)
def new : Judge.Cov := .of [3] (by simp)
def need : Min := .need stated Strength.sampled.admits (.of [])
/-- Claim 1 is the law that the candidate adds. Claim 2 is a law that the base has. -/
def law (c : Claim) : Promise := ⟨10 + c, 1, 1, need, (0, 0, 0)⟩
def manifest (claims : List Claim) : Man := claims.map fun c => (⟨.promise, c⟩, .promise (law c))
def owed (claims : List Claim) : List Ob := claims.map (·, need)
def runOf (nonce : Nat) (claims : List Claim) : Run where
  nonce := nonce
  cache := false
  plan := plan (tasks nonce) (owed claims)
  key _ := 0
  grant j := ⟨if j.task.purpose = .fresh then new else stated, Base.sampler, .of []⟩
def held (nonce : Nat) (c : Claim) : List Found :=
  [⟨⟨⟨c, sampling⟩, .held stated Base.sampler (.of [])⟩, 0, nonce⟩, ⟨⟨⟨c, drawing nonce⟩, .held new Base.sampler (.of [])⟩, 0, nonce⟩]
/-- The new draws of this run meet the input 7, on which the law is false. -/
def refuted (nonce : Nat) (c : Claim) : List Found :=
  [⟨⟨⟨c, sampling⟩, .held stated Base.sampler (.of [])⟩, 0, nonce⟩, ⟨⟨⟨c, drawing nonce⟩, .refuted 7⟩, 0, nonce⟩]
end Trace

open Trace in
/-- **A red result is forgotten.** One commit adds a law that is false at the input 7. Its first run draws 7 and is red. Its
second run draws something else and is green, and the count against the base is 0. -/
theorem red_again : let (base, candidate) := (manifest [2], manifest [1, 2])
    (runOf 1 [1, 2]).judge (owed [1, 2]) (refuted 1 1 ++ held 1 2) [] = .red ∧
    (runOf 2 [1, 2]).judge (owed [1, 2]) (held 2 1 ++ held 2 2) [] = .green ∧ counted base candidate = 0 := by decide

open Trace in
/-- **A refuted law is removed.** One commit adds a law, and its run finds a counterexample. The next commit takes the law
out and leaves the function as it was. It is green. The law was in no manifest that the server stored, so the count is 0. -/
theorem refuted_law_removed : let (base, candidate) := (manifest [2], manifest [2])
    (runOf 1 [1, 2]).judge (owed [1, 2]) (refuted 1 1 ++ held 1 2) [] = .red ∧
    (runOf 2 [2]).judge (owed [2]) (held 2 2) [] = .green ∧ counted base candidate = 0 := by decide

end Spec3.Ledger
