import Tauten.Ratchet

/-!
# What the proof gate established for one claim (`tauten_check_kernel::outcome`)

`cargo tauten proofs` reads the gate's result lines into `outcome.Facts` and
calls the extracted `outcome`, which decides the claim's outcome and so
whether it is reported, and badged, as proved.

Proved here, over the extracted function:
* `outcome_proved_iff`: `Proved` exactly when the gate ran, all five stages
  reported `ok`, every theorem passed the axiom audit, the `total` theorem
  has the no-failure shape, every mutant was killed and the sources did not
  change during the run. No other combination of facts is reported proved.
* `outcome_tool_missing_iff`, `outcome_mutant_survived_iff`: the outcome
  names the first failure in gate order; a later failure never masks an
  earlier one.

* `total_ok_spec`, `unnamed_hypothesis_never_total`, `under_needs_admitted`
  (RFC 2026-11-30 subsumption under the allocation bound): `total_ok` decides
  the `total` fact from what the audit found about the theorem. A theorem with
  a hypothesis that is not an admitted assumption instance (`Shape.Other`)
  never satisfies a declared `total`; one over admitted assumption instances
  (`Shape.TotalUnder`) does only when the claim declares assumptions and all
  of them are admitted.

Trusted, not proved: the shell's reading of the gate's output into facts
(`crates/tauten-check/src/proofs.rs`, tested against recorded gate output).
-/

open Aeneas Aeneas.Std Result
open tauten_check_kernel

namespace Tauten.Kernel

def passedN : outcome.Stage → Bool
  | .Ok => true | .Failed => false | .Absent => false

theorem passed_spec (s : outcome.Stage) : outcome.passed s = ok (passedN s) := by
  cases s <;> rfl

/-- All the facts that must hold for a claim to be proved. -/
def allGood (f : outcome.Facts) : Prop :=
  f.ran = true ∧ f.tools = .Ok ∧ f.extract = .Ok ∧ f.drift = .Ok ∧ f.build = .Ok ∧
    f.audit = .Ok ∧ f.theorems = true ∧ f.total = true ∧ f.mutants = true ∧ f.changed = false

theorem passedN_iff (s : outcome.Stage) : passedN s = true ↔ s = .Ok := by
  cases s <;> simp [passedN]

/-- Proved exactly when every fact is good. -/
theorem outcome_proved_iff (f : outcome.Facts) :
    outcome.outcome f = ok .Proved ↔ allGood f := by
  rcases f with ⟨ran, tools, extract, drift, build, audit, theorems, total, mutants, changed⟩
  simp only [outcome.outcome, allGood, passed_spec, bind_ok]
  cases ran <;> cases tools <;> simp [passedN] <;> cases extract <;> simp [passedN] <;>
    cases drift <;> simp [passedN] <;> cases build <;> simp [passedN] <;>
    cases audit <;> simp [passedN] <;> cases theorems <;> cases total <;> cases mutants <;>
    cases changed <;> simp

/-- The toolchain is reported missing exactly when the gate did not run or
its `tools` stage did not pass, whatever else was reported. -/
theorem outcome_tool_missing_iff (f : outcome.Facts) :
    outcome.outcome f = ok .ToolMissing ↔ (f.ran = false ∨ f.tools ≠ .Ok) := by
  rcases f with ⟨ran, tools, extract, drift, build, audit, theorems, total, mutants, changed⟩
  simp only [outcome.outcome, passed_spec, bind_ok]
  cases ran <;> cases tools <;> simp [passedN] <;> cases extract <;> simp [passedN] <;>
    cases drift <;> simp [passedN] <;> cases build <;> simp [passedN] <;>
    cases audit <;> simp [passedN] <;> cases theorems <;> cases total <;> cases mutants <;>
    cases changed <;> simp

/-- A surviving mutant is reported exactly when everything before the
mutant stage passed and some mutant survived. -/
theorem outcome_mutant_survived_iff (f : outcome.Facts) :
    outcome.outcome f = ok .MutantSurvived ↔
      (f.ran = true ∧ f.tools = .Ok ∧ f.extract = .Ok ∧ f.drift = .Ok ∧ f.build = .Ok ∧
        f.audit = .Ok ∧ f.theorems = true ∧ f.total = true ∧ f.mutants = false) := by
  rcases f with ⟨ran, tools, extract, drift, build, audit, theorems, total, mutants, changed⟩
  simp only [outcome.outcome, passed_spec, bind_ok]
  cases ran <;> cases tools <;> simp [passedN] <;> cases extract <;> simp [passedN] <;>
    cases drift <;> simp [passedN] <;> cases build <;> simp [passedN] <;>
    cases audit <;> simp [passedN] <;> cases theorems <;> cases total <;> cases mutants <;>
    cases changed <;> simp

/-- Non-vacuity: the all-good facts are proved, and a change during the run
or a drifted translation is not. -/
theorem outcome_examples :
    outcome.outcome ⟨true, .Ok, .Ok, .Ok, .Ok, .Ok, true, true, true, false⟩ = ok .Proved ∧
    outcome.outcome ⟨true, .Ok, .Ok, .Ok, .Ok, .Ok, true, true, true, true⟩ = ok .Drift ∧
    outcome.outcome ⟨true, .Ok, .Ok, .Failed, .Ok, .Ok, true, true, false, false⟩ = ok .Drift := by
  simp [outcome.outcome, passed_spec, passedN]

/-! ## The `total` fact (`total_ok`) -/

/-- The specification of `total_ok`. -/
def totalOkN (declared : Bool) (shape : outcome.Shape) (assumes admitted : Bool) : Bool :=
  !declared ||
    (match shape with
      | .Total => true
      | .TotalUnder => assumes && admitted
      | .Other => false)

/-- The full case table. Never fails. -/
theorem total_ok_spec (d : Bool) (s : outcome.Shape) (a m : Bool) :
    outcome.total_ok d s a m = ok (totalOkN d s a m) := by
  cases d <;> cases s <;> cases a <;> cases m <;> simp [outcome.total_ok, totalOkN]

/-- A theorem with a hypothesis that is not an admitted assumption instance
never satisfies a declared `total`, whatever the claim declares. -/
theorem unnamed_hypothesis_never_total (a m : Bool) :
    outcome.total_ok true .Other a m = ok false := by
  simp [outcome.total_ok]

/-- A theorem over assumption instances satisfies a declared `total` exactly
when the claim declares assumptions and every one is admitted. -/
theorem under_needs_admitted (a m : Bool) :
    outcome.total_ok true .TotalUnder a m = ok true ↔ a = true ∧ m = true := by
  cases a <;> cases m <;> simp [outcome.total_ok]

/-- A claim without a `total` theorem is not refused by this fact, and an
unconditional total theorem is accepted whatever the claim declares
(today's rule, unchanged). -/
theorem total_ok_undeclared_and_total (s : outcome.Shape) (a m : Bool) :
    outcome.total_ok false s a m = ok true ∧ outcome.total_ok true .Total a m = ok true := by
  cases s <;> simp [outcome.total_ok]

end Tauten.Kernel
