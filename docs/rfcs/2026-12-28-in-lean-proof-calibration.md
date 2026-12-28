---
rfc: "2026-12-28-in-lean-proof-calibration"
title: "60-second in-Lean proof calibration replacing per-mutant Rust re-extraction"
status: accepted
implementation: in-progress
authors:
  - owner
  - carbon
  - neon
created: 2026-12-28
updated: 2026-12-28
issue: "https://github.com/tauten-dev/tauten/issues/208"
milestone: "0.12.0"
supersedes:
  - "2026-12-27-cheaper-proof-reruns"
superseded_by: []
blocked_on: []
---

# RFC: 60-second in-Lean proof calibration replacing per-mutant Rust re-extraction

## Summary

Replace the per-mutant Cargo + Charon + Aeneas + Lake rebuild loop (`proofs/mutants.py` and the per-mutant loop of `templates/proofs/gate.py`), which accounts for ~99% of proof-gate wall-clock time (2.7–3.2 hours on tauten, 105 minutes on Writfold, >330-minute timeouts on Strop), with **single-session in-Lean calibration (`Tauten.Calibrate`)** executed inside `lake build` in seconds.

Adopters keep their existing `proofs/claims.toml`, `claims.json`, and `cargo tauten proofs` workflow; the gate emits compatible `TAUTEN-PROOFS` verdict lines while cutting full cold proof runs from hours to ~60 seconds.

## Motivation

- Mutant calibration of a Lean proof tests **whether the Lean theorem statement and proof actually depend on the extracted function's semantics** (catching vacuous `True` theorems, unused hypotheses, or under-specified postconditions).
- Re-copying Rust crates to `/tmp` and invoking `cargo`, `charon`, `aeneas`, and a fresh `lake build` 109 to 629 times tests Lean theorem strength at 1,000× the necessary cost, and forced 11,494 lines of fragile `ship`-reuse regex mention-scanning and partial-run cache code (`#79`, `#80`, `#94`, `#125`, `#141`, `#178`).
- Because Rust source → Lean fidelity is already checked **once** per commit by `extract` + `drift` (`diff -ru proofs/Extracted`), and Rust test-suite strength is checked by fast `cargo-mutants`, running 629 redundant Charon/Aeneas extractions adds hours of latency with negligible extra signal.

## Design

### 1. In-Lean Kernel-Checked Perturbation (`Tauten.Calibrate`)

Inside one Lean 4 session after `Extracted` and `Tauten`/`Proofs` are built:

1. **Transitive axiom-closure audit (`#182`):** For every audited theorem `thm`, collect and emit its exact transitive axiom closure (`propext`, `Classical.choice`, `Quot.sound` only; refuse `sorryAx` and opaque Aeneas axioms).
2. **Non-vacuity & completeness check:**
   - Refuse any non-`total` theorem whose conclusion is syntactically vacuous (`True`, or a Hoare triple `f args ⦃ _ => True ⦄` that ignores the return value) unless explicitly registered as a `total` (panic-freedom) theorem.
3. **In-Memory `Lean.Environment` Perturbation + Kernel Re-Check:**
   - Given an extracted function `f` (and any extracted loop-body helpers `f_loop.body` it calls), construct well-typed semantic perturbations `f_mut` directly on `f`'s Lean `Expr` body:
     - **`panic` perturbation:** replace the result body with `Aeneas.Std.Result.fail .panic` (tests panic-freedom / totality — kills every `TOTAL` and `ok` claim).
     - **Boolean / branch perturbations:** flip `Bool.true ↔ Bool.false`, invert `if c then t else e` → `if c then e else t`, negate boolean predicates / `decide`.
     - **Comparison / numeric / constructor perturbations:** flip `< ↔ ≤`, `== ↔ !=`, swap `match` arms, or perturb returned enum constructors / `UInt*`/`USize` literals.
   - For each perturbation `f_mut`:
     - Compute the small transitive slice `S` of `Extracted` and `Tauten`/`Proofs` declarations depending on `f` in topological order.
     - Clone `f` under a fresh name `f_mut` via Lean's kernel (`env.addDeclCore`), verifying the perturbed definition itself is well-typed.
     - Re-check each declaration `d ∈ S` with `f` (and any already-cloned dependencies in `S`) substituted by their `_mut` clones using Lean's actual C++ kernel (`env.addDeclCore`).
     - A declaration whose kernel check fails is marked **direct broken**; any downstream declaration referencing a broken dependency is marked **dependent broken** (exact kernel dependency tracking, replacing `SORRY_DEPENDENT` file patching).
4. **Drop-In Compatibility (`TAUTEN-PROOFS` Protocol):**
   - `Tauten.Calibrate` runs automatically during `lake build Audit` (or `lake env lean Calibrate.lean`) and prints standard `CALIBRATE <mutant> <status> <broken...>` lines, which `proofs/report.py` / `gate.py` emit as standard `TAUTEN-PROOFS {"mutant": ..., "status": "killed"|"survived", "broken": [...]}` lines.
   - Adopters using `templates/proofs/gate.py` can enable `--calibrate lean` (now the default in `0.12.0`!) to calibrate every claimed function in seconds, with `--calibrate rust` retained as an optional slow fallback if a project ever wants source-level Rust mutant replay.

## Proof Obligations & Honest TCB

- **Decision logic unchanged:** `tauten_check_kernel::control::admit`, `outcome::decide`, `subsume::credit`, and `binding::fresh` continue to decide claim outcomes unchanged.
- **Honest TCB distinction (documented in `proofs/TRUST.md`):** In-Lean `Expr` perturbation tests Lean theorem strength directly against the extracted Lean definitions; it does not re-test whether Charon/Aeneas translated two distinct Rust source expressions identically. Source-to-Lean correspondence remains guarded by `extract` + `drift` and Rust unit/mutation tests (`cargo-mutants`).
- **Falsification gate:** Must detect 100% of planted vacuous/weak theorem regressions (including a `True` theorem, a weak postcondition, and an unused function claim) while reducing full cold proof-gate wall-clock time on `tauten` from ~180 minutes to `<90` seconds.

## Decision Log

- **2026-12-28 (owner accepted):** Accepted as the primary `0.12.0` speedup deliverable ([#208](https://github.com/tauten-dev/tauten/issues/208), closing `#180` and `#183`), superseding `2026-12-27-cheaper-proof-reruns`.
