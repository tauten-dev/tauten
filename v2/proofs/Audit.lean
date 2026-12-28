import Lean
import V2Proofs
import TautenMachine.Calibrate

/-!
# Axiom Audit & Single-Session In-Lean Calibration for `tauten-analyzer-kernel`

Checks:
1. Every theorem in `V2Proofs.Analyzer` uses ONLY Lean's standard three axioms
   (`propext`, `Classical.choice`, `Quot.sound` — no `sorry`, no `bv_decide`,
   no `native_decide`, no `ofReduceBool`).
2. Runs `Tauten.Calibrate.runCalibration` across all 9 extracted kernel
   functions in one session.
-/

open Lean Elab Command Tauten.Calibrate

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def auditedTheorems : List Name := [
  `V2Proofs.Analyzer.mask_at_spec,
  `V2Proofs.Analyzer.apply_edge_spec,
  `V2Proofs.Analyzer.propagate_pass_spec,
  `V2Proofs.Analyzer.copy_masks_spec,
  `V2Proofs.Analyzer.propagate_spec,
  `V2Proofs.Analyzer.propagate_total,
  `V2Proofs.Analyzer.forbidden_bits_spec,
  `V2Proofs.Analyzer.forbidden_bits_zero_iff,
  `V2Proofs.Analyzer.violations_spec,
  `V2Proofs.Analyzer.budget_clean_iff,
  `V2Proofs.Analyzer.dep_allowed_iff,
]

run_cmd do
  for thm in auditedTheorems do
    let axioms ← liftCoreM (Lean.collectAxioms thm)
    let bad := axioms.toList.filter fun a => !allowedAxioms.contains a
    unless bad.isEmpty do
      throwError "theorem {thm} uses disallowed axiom(s): {bad}"
    IO.println s!"AXIOMS {thm}: {axioms.toList}"

private def v2Specs : List ClaimSpec := [
  { fn := `tauten_analyzer_kernel.mask_at,
    theorems := [`V2Proofs.Analyzer.mask_at_spec],
    mutants := ["mask-at"] },
  { fn := `tauten_analyzer_kernel.apply_edge,
    theorems := [`V2Proofs.Analyzer.apply_edge_spec],
    mutants := ["apply-edge"] },
  { fn := `tauten_analyzer_kernel.propagate_pass,
    theorems := [`V2Proofs.Analyzer.propagate_pass_spec],
    mutants := ["propagate-pass"] },
  { fn := `tauten_analyzer_kernel.copy_masks,
    theorems := [`V2Proofs.Analyzer.copy_masks_spec],
    mutants := ["copy-masks"] },
  { fn := `tauten_analyzer_kernel.propagate,
    theorems := [`V2Proofs.Analyzer.propagate_spec, `V2Proofs.Analyzer.propagate_total],
    total := some `V2Proofs.Analyzer.propagate_total,
    mutants := ["propagate"] },
  { fn := `tauten_analyzer_kernel.forbidden_bits,
    theorems := [`V2Proofs.Analyzer.forbidden_bits_spec, `V2Proofs.Analyzer.forbidden_bits_zero_iff],
    mutants := ["forbidden-bits"] },
  { fn := `tauten_analyzer_kernel.violations,
    theorems := [`V2Proofs.Analyzer.violations_spec],
    mutants := ["violations"] },
  { fn := `tauten_analyzer_kernel.budget_clean,
    theorems := [`V2Proofs.Analyzer.budget_clean_iff],
    mutants := ["budget-clean"] },
  { fn := `tauten_analyzer_kernel.dep_allowed,
    theorems := [`V2Proofs.Analyzer.dep_allowed_iff],
    mutants := ["dep-allowed"] },
]

run_cmd runCalibration `Extracted `V2Proofs v2Specs
