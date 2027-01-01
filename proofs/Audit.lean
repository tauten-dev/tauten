import Lean
import V2Proofs
import TautenMachine.Calibrate

/-!
# Axiom Audit & Single-Session In-Lean Calibration for tauten v2 Kernels

Checks:
1. Every theorem in `V2Proofs.Analyzer`, `V2Proofs.Pool`, `V2Proofs.Handle` and
   `V2Proofs.Stamp` uses ONLY Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound` — no
   `sorry`, no `bv_decide`, no `native_decide`, no `ofReduceBool`).
2. Runs `Tauten.Calibrate.runCalibration` across all 21 extracted kernel
   functions (14 in `tauten-analyzer-kernel` + 7 in `tauten-pool-kernel`)
   in a single Lean session.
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
  `V2Proofs.Analyzer.ratchet_check_spec,
  `V2Proofs.Analyzer.ratchet_ok_iff,
  `V2Proofs.Analyzer.ratchet_admit_iff,
  `V2Proofs.Analyzer.id_in_list_iff,
  `V2Proofs.Analyzer.ext_dep_check_spec,
  `V2Proofs.Analyzer.ext_dep_permitted_iff,
  `V2Proofs.Pool.find_free_spec,
  `V2Proofs.Pool.is_live_iff,
  `V2Proofs.Pool.alloc_slot_spec,
  `V2Proofs.Pool.free_slot_spec,
  `V2Proofs.Pool.valid_pair_iff,
  `V2Proofs.Handle.handle_verify_iff,
  `V2Proofs.Handle.handle_other_pool_refused,
  `V2Proofs.Handle.handle_only_issuer,
  `V2Proofs.Stamp.stamp_verify_iff,
  `V2Proofs.Stamp.stamp_other_cell_refused,
  `V2Proofs.Stamp.stamp_stale_rev_refused,
  `V2Proofs.Stamp.stamp_only_issuer,
  `V2Proofs.Stamp.stamp_refused_after_change,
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
  { fn := `tauten_analyzer_kernel.ratchet_check,
    theorems := [`V2Proofs.Analyzer.ratchet_check_spec, `V2Proofs.Analyzer.ratchet_admit_iff],
    mutants := ["ratchet-check"] },
  { fn := `tauten_analyzer_kernel.ratchet_ok,
    theorems := [`V2Proofs.Analyzer.ratchet_ok_iff, `V2Proofs.Analyzer.ratchet_admit_iff],
    mutants := ["ratchet-ok"] },
  { fn := `tauten_analyzer_kernel.id_in_list,
    theorems := [`V2Proofs.Analyzer.id_in_list_iff],
    mutants := ["id-in-list"] },
  { fn := `tauten_analyzer_kernel.ext_dep_check,
    theorems := [`V2Proofs.Analyzer.ext_dep_check_spec],
    mutants := ["ext-dep-check"] },
  { fn := `tauten_analyzer_kernel.ext_dep_permitted,
    theorems := [`V2Proofs.Analyzer.ext_dep_permitted_iff],
    mutants := ["ext-dep-permitted"] },
  { fn := `tauten_pool_kernel.find_free,
    theorems := [`V2Proofs.Pool.find_free_spec],
    mutants := ["pool-find-free"] },
  { fn := `tauten_pool_kernel.is_live,
    theorems := [`V2Proofs.Pool.is_live_iff],
    mutants := ["pool-is-live"] },
  { fn := `tauten_pool_kernel.alloc_slot,
    theorems := [`V2Proofs.Pool.alloc_slot_spec],
    mutants := ["pool-alloc-slot"] },
  { fn := `tauten_pool_kernel.free_slot,
    theorems := [`V2Proofs.Pool.free_slot_spec],
    mutants := ["pool-free-slot"] },
  { fn := `tauten_pool_kernel.valid_pair,
    theorems := [`V2Proofs.Pool.valid_pair_iff],
    mutants := ["pool-valid-pair"] },
  { fn := `tauten_pool_kernel.handle_verify,
    theorems := [`V2Proofs.Handle.handle_verify_iff, `V2Proofs.Handle.handle_other_pool_refused,
      `V2Proofs.Handle.handle_only_issuer],
    mutants := ["handle-verify"] },
  { fn := `tauten_pool_kernel.stamp_verify,
    theorems := [`V2Proofs.Stamp.stamp_verify_iff, `V2Proofs.Stamp.stamp_other_cell_refused,
      `V2Proofs.Stamp.stamp_stale_rev_refused, `V2Proofs.Stamp.stamp_only_issuer,
      `V2Proofs.Stamp.stamp_refused_after_change],
    mutants := ["stamp-verify"] },
]

run_cmd runCalibration `Extracted `V2Proofs v2Specs
