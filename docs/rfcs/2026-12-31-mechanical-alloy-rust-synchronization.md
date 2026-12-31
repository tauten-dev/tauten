---
rfc: "2026-12-31-mechanical-alloy-rust-synchronization"
title: "Mechanical Alloy 6 <-> Rust Synchronization (cargo-tauten alloy, tauten-alloy.lock, #[tauten::alloy], TAU-A101..A106, RefinementDriver)"
status: draft
implementation: not-started
authors:
  - carbon
  - curator
created: 2026-12-31
updated: 2026-12-31
issue: "https://github.com/tauten-dev/tauten/issues/290"
milestone: "v3.0-M3: Mechanical Alloy 6 <-> Rust Synchronization"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
  - "v2.12-M1 TAU-K001/K002 (#277) for Ring-2 -> Ring-0 routing integration"
---

# RFC: Mechanical Alloy 6 $\leftrightarrow$ Rust Synchronization (`v3.0-M3`)

## Summary

This RFC introduces a three-layer mechanical synchronization pipeline between open-world Alloy 6 relational/temporal adversary models (`models/relational/*.als`) and shipped Ring-0 / Ring-2 Rust code, closing `TB11–TB13` and defeating `TAdv3` (vacuous Alloy facts, enum/action drift, and unverified shadow models):

1. **Layer 1 — Static Structural Lock (`#284`, `TAU-A101..A103`):** `#[tauten::alloy(model, sig, action)]` (and declarative `[alloy.bindings]` in `tauten.v2.toml` for zero-dep `no_std` kernels) paired with a committed `tauten-alloy.lock` checked in `< 2 s` during `cargo tauten check` (zero JVM required) via Lean-proved `bijection_check`.
2. **Layer 3 — Unified Solver & Calibration Gate (`#283`, `#285`, `TAU-A104..A105`):** Pinned Alloy `6.2.0` JAR (~52 MB, SHA-256) + headless JRE + `minisat` JNI in the `tauten-lean` container, invoked by `cargo tauten alloy` using Alloy 6.2.0's native `-t json` `receipt.json` output and judged by Lean-proved `alloy_calibration_verdict`.
3. **Layer 2 — Live Witness & Adversary Trace Refinement (`#286`, `TAU-A106`):** `tauten::alloy_trace::RefinementDriver` replays `HappyPath*` witnesses (`-r N` diverse instances) against real Ring-0/Ring-2 Rust + `MemFs` asserting `alpha(step_Rust) == step_Alloy(alpha)`, and replays every single-line perturbation mutant (`models/relational/mutants/*.als`) SAT counterexample trace asserting unmutated shipped Rust **refuses** the exploit or preserves the target invariant.

Alloy verdicts are always labelled **`bounded-model`** (and trace conformance **`tested`**), never `proved` (Axiom `TA8`). Full architecture rationale is in [`docs/model/alloy-rust-sync.md`](../model/alloy-rust-sync.md).

## Motivation

Seven of eight adopter repositories (`gripsack`, `tally`, `haft`, `collet`, `alder`, `kerf`, `tympan`) now author Alloy 6 adversary models in `models/relational/*.als`, yet three systemic failure modes recur:

- **Silent enum/action drift (`TAdv3a`, `TB11`):** Rust adds `Mode::Seed` or `PrincipalRank::HostSession` while `.als` remains stale; `cargo tauten check` passes silently.
- **Vacuous `check` passes, premise-restating tautologies & fake inline mutants (`TAdv3b`, `TB12`):** An 8-repository adversarial Alloy audit (`gripsack`, `tally`, `haft`, `collet`, `alder`, `kerf`, `strop`, `tympan`) exposed three distinct calibration failures: (a) over-constrained `fact` blocks making the world empty, (b) **premise-restating tautological `assert`s** (`(P && Q) => Q` or invariants baked into static `fact`s) that remain `UNSAT` even when `fact Traces` is deleted, and (c) **fake/confounded inline `assert Mutant_*` predicates** that stay `SAT` even when the target bug is removed while leaving the real `assert <Inv>` completely uncalibrated.
- **Shadow-model divergence (`TAdv3c`, `TB13`):** Even a calibrated `.als` model proves nothing about shipped Ring-2 Rust if the driver drops a guard or miswires a Ring-0 decision (`models/relational/mutants/M12_shadow_model_without_rust_trace_rejection.als`).

Probing Alloy `6.2.0` revealed that `alloy exec -f -t json -o <dir> <model.als>` already emits a compiler-resolved `receipt.json` containing every `sig`, `enum`, `var` field, `command`, `expects`, and multi-step `solution[k].instances[0..T]` trace — eliminating any need for a Java fork or custom full-Alloy parser.

## Behaviour

### CLI Commands & Configuration

```console
cargo tauten check                    # Fast (<2s, no JVM): checks .als SHA-256 vs tauten-alloy.lock & TAU-A101..A103
cargo tauten alloy                    # Runs pinned alloy exec -f -t json, checks TAU-A104..A105 (bounded-model)
cargo tauten alloy --record           # Updates committed tauten-alloy.lock from fresh receipt.json
cargo tauten alloy --traces           # Runs cargo test --test <conformance_test> with TAUTEN_ALLOY_RECEIPT (TAU-A106)
cargo tauten alloy --solver minisat   # Selects Kodkod backend (default: sat4j)
```

`tauten.v2.toml`:

```toml
[alloy]
models = ["models/relational/GripsackModel.als"]
lock_file = "tauten-alloy.lock"
solver = "sat4j"
happy_repeats = 4
conformance_test = "alloy_conformance"

[[alloy.bindings]]
model = "models/relational/GripsackModel.als"
rust_type = "gripsack_kernel::deploy::DeployMode"
alloy_sig = "Mode"
variants = { Link = "LinkMode", WholeDir = "WholeDirMode", Copy = "CopyMode", Absent = "AbsentMode", Seed = "SeedMode" }
```

### Diagnostic Rules

| Rule ID | Epistemic Grade | Trigger |
| :--- | :--- | :--- |
| **`TAU-A101`** | `proved-under-assumptions` | Bound Rust enum variant is missing from its paired Alloy `sig`/`enum` (or stale `tauten-alloy.lock` hash). |
| **`TAU-A102`** | `proved-under-assumptions` | Bound Alloy concrete subsig/enum atom has no mapped Rust variant. |
| **`TAU-A103`** | `proved-under-assumptions` | Declared honest `AlloyAction` has no live Ring-0/Ring-2 Rust binding. |
| **`TAU-A104`** | `bounded-model` | Any base `check <Inv>` found a counterexample (`found > 0`), no `HappyPath*` witness is SAT, or `HappyPath*` witnesses fail to cover 100% of honest `AlloyAction`s. |
| **`TAU-A105`** | `bounded-model` | **(a) Automated Non-Tautology Probe fails:** stripping `fact` blocks / transition axioms fails to flip any `check <Inv>` from `UNSAT` to `SAT` (catches premise-restating tautologies); OR **(b) Single-Line Perturbation Mutant fails:** base `.als` contains a banned inline `Mutant_*` predicate/check, or a `check <Inv>` lacks $\ge 1$ single-guard perturbation mutant in `models/relational/mutants/*.als` (`//* calibrates: <Inv>`) running the **byte-identical `assert <Inv>`** to `SAT` (`expect 1`). |
| **`TAU-A106`** | `tested` | `RefinementDriver` replay diverges on a `HappyPath*` step (`alpha(rust) != alloy`) or unmutated Rust accepts a `mutants/*.als` attack trace. |

Exit codes follow `cargo tauten check` (`0` clean, `1` violations found, `2` config/tool error).

## Proof obligations

New decision logic lives in `crates/tauten-analyzer-kernel` (`no_std`, zero dependencies), extracted via Charon/Aeneas and proved in Lean 4 before wiring into `tauten-analyzer` / `tauten-driver`:

- **Kernel (`crates/tauten-analyzer-kernel`):**
  1. `bijection_check(rust_variants: &[u32], alloy_atoms: &[u32], pairs: &[(u32, u32)]) -> BijectionVerdict` (`Ok | UnmappedRust(u32) | UnmappedAlloy(u32) | DuplicateMapping(u32)`).
  2. `alloy_calibration_verdict(assertions: &[AssertionResult], happy_runs: &[HappyRunResult], mutants: &[MutantResult], honest_actions: &[u32], has_inline_mutant: bool) -> CalibrationVerdict` (`Admitted | AssertionFailed(u32) | NoHappyWitness | UncoveredAction(u32) | TautologicalAssertion(u32) | InlineMutantForbidden | MutantAssertionDrifted(u32) | MultiGuardConfoundedMutant(u32) | UncalibratedAssertion(u32) | MutantDidNotFire(u32)`).
- **Theorems (`proofs/Tauten/`):**
  1. `bijection_check_ok_iff`: `bijection_check` returns `Ok` iff `pairs` defines a total bijection between `rust_variants` and `alloy_atoms` (implies `#rust_variants = #alloy_atoms`).
  2. `bijection_unmapped_rust_rejected`: Any `rv` absent from `pairs` yields `UnmappedRust`.
  3. `bijection_unmapped_alloy_rejected`: Any `aa` absent from `pairs` yields `UnmappedAlloy`.
  4. `calibration_admitted_iff`: `alloy_calibration_verdict` returns `Admitted` iff `has_inline_mutant == false`, all base assertions are UNSAT, every base assertion flips to SAT under the `fact`-stripped Non-Tautology Probe (`no_facts_probe_sat == true`), at least one `HappyPath` is SAT, every honest action is covered by a SAT `HappyPath`, and every assertion has at least one SAT single-guard perturbation mutant (`assertion_hash_matches == true && perturbed_guards == 1`).
  5. `calibration_tautology_and_vacuous_facts_rejected`: Whenever base facts are inconsistent (all `HappyPath` UNSAT) or any assertion stays UNSAT under the `fact`-stripped Non-Tautology Probe, `alloy_calibration_verdict` never returns `Admitted`.
- **Calibration (`TautenMachine.Calibrate` in `proofs/Audit.lean`):**
  - Single-session perturbation calibration (`0` failures) with explicit mutants dropping surjectivity, injectivity, `HappyPath` coverage, and `Mutant_*` requirement.
- **Tested and unproved:**
  - `receipt.json` `serde_json` parser, `tauten-alloy.lock` TOML/JSON codec, `alloy` subprocess invocation, `//* calibrates:` comment scanner, and `RefinementDriver` trace runner — tested via deterministic fixtures and planted-violation integration tests.

## Design

- **Reified-Action Model Convention:** Temporal `.als` models expose `var takenAction: one Action` (or 1-step `(pre, op, post)` for static relational models) so `receipt.json["commands"][cmd]["solution"][k]["instances"][i]` uniquely identifies each concrete step without Skolem heuristics.
- **Zero-Unstable Attributes:** `#[tauten::alloy(...)]` expands to `#[cfg_attr(not(doc), doc(alias = "tauten::alloy::..."))]` just like `#[tauten::must_finish]`, avoiding custom rustc tool attributes.
- **Runtime Crate Purity:** `crates/tauten/src/alloy_trace.rs` lives behind `#[cfg(any(test, feature = "test-support"))]` and preserves `#![forbid(unsafe_code)]`.
- **Container Pin (`#283`):** `ghcr.io/tauten-dev/tauten-lean` pins `org.alloytools.alloy.dist-6.2.0.jar` by SHA-256 alongside Lean 4.35.0, Charon (`8cae8fd`), and Aeneas (`c5eb4a2`).

## Compatibility and reversibility

- Workspaces without `[alloy]` in `tauten.v2.toml` experience zero behavioral or latency change in `cargo tauten check`.
- `tauten-alloy.lock` includes a `format_version = 1` header; older `cargo-tauten` binaries ignore unknown `[alloy]` sections or fail cleanly if strict config parsing is enabled.
- Fully reversible per layer without touching `TAU-E001` / `TAU-M002` / `proofs/`.

## Alternatives

1. **Extract Alloy `.als` automatically from Rust MIR (mirroring Aeneas):** Rejected (category error — OS adversaries do not exist in MIR, and extracting spec from code destroys falsifiability; see [`docs/model/alloy-rust-sync.md`](../model/alloy-rust-sync.md)).
2. **Fork Alloy's Java CLI or write a custom Rust `.als` parser:** Rejected; Alloy 6.2.0 natively emits complete compiler-resolved `receipt.json` via `-t json`.
3. **Reverse trace validation (`Rust -> Model` only, like Strop's `BridgeTrace.tla`):** Kept as a complementary E2E oracle for async/IPC wire logs, but insufficient as primary CI gate because unrecorded adversary branches are never explored.

## Evidence and tests

- Lean 4 proofs & `TautenMachine.Calibrate` (`0` failures) for `bijection_check` and `alloy_calibration_verdict`.
- Planted-violation fixtures for every rule `TAU-A101..A106` (unmapped variant, phantom atom, unbound action, vacuous contradictory `.als`, uncalibrated `check`, miswired Ring-2 driver, unrefused mutant exploit).
- Self-hosting conformance suite on `models/relational/TautenVerifier.als` in `v3.0-M4` ([#288](https://github.com/tauten-dev/tauten/issues/288)).

## Rollout

All four deliverables belong to milestone **`v3.0-M3: Mechanical Alloy 6 <-> Rust Synchronization`** (`#43`):
1. [#283](https://github.com/tauten-dev/tauten/issues/283): Pin Alloy 6.2.0 JAR + headless JRE + `minisat` JNI in `tauten-lean` container.
2. [#284](https://github.com/tauten-dev/tauten/issues/284): `#[tauten::alloy]`, `tauten-alloy.lock`, and Lean-proved `bijection_check` (`TAU-A101..A103`, closes `TB11`).
3. [#285](https://github.com/tauten-dev/tauten/issues/285): `cargo-tauten alloy` calibration gate + Lean-proved `alloy_calibration_verdict` (`TAU-A104..A105`, closes `TB12`).
4. [#286](https://github.com/tauten-dev/tauten/issues/286): `tauten::alloy_trace::RefinementDriver` live `HappyPath` + `Mutant_*` replay (`TAU-A106`, closes `TB13`).

## Unresolved questions

- **Owner question:** Should `cargo tauten alloy` default `happy_repeats` to `1` (fastest) or `4` (more diverse symmetry-broken instances per `HappyPath`)? Proposed default: `4` (configurable in `[alloy]`).

## Decision log

- **2026-12-31:** Drafted following live verification of Alloy 6.2.0 `-t json` `receipt.json` output and `TautenVerifier.als`; upgraded `TAU-A105` and `TautenVerifier.als` (`6` base commands + `5/5` Non-Tautology Probes + `13/13` single-line perturbation mutants in `models/relational/mutants/`) following Fable's 8-model adversarial Alloy soundness audit.
