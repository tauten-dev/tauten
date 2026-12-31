---
rfc: "2026-12-31-first-principles-model-and-completeness-basis"
title: "First-Principles Model of Tauten (M_tauten), Axioms TA1-TA8, TautenVerifier.als & TB01-TB20 Completeness Basis"
status: draft
implementation: not-started
authors:
  - carbon
  - curator
created: 2026-12-31
updated: 2026-12-31
issue: "https://github.com/tauten-dev/tauten/issues/290"
milestone: "v3.0-M4: Ergonomics, Ecosystem Migration & Coherence Audit"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
---

# RFC: First-Principles Model of Tauten ($\mathcal{M}_{\text{tauten}}$), Axioms `TA1–TA8`, `TautenVerifier.als` & `TB01–TB20` Completeness Basis

## Summary

This RFC establishes a first-principles mathematical specification of Tauten ($\mathcal{M}_{\text{tauten}}$) grounded in empirical findings across eight real adopter workspaces (`gripsack`, `tally`, `strop`, `haft`, `collet`, `alder`, `kerf`, `tympan`). It ships three durable artifacts directly in the repository:

1. **Canonical Model Documentation** ([`docs/model/the-model.md`](../model/the-model.md)): six physical substrates ($\mathcal{S}_1..\mathcal{S}_6$), eight concrete verifier-evasion adversaries (`TAdv1..TAdv8`), five explicit TCB host assumptions (`TH1..TH5`), eight falsifiable axioms (`TA1..TA8`) each paired with a degenerate-tool stress test, and the Non-Overlapping Verification Boundary Theorem distinguishing Tauten MIR/HIR, Alloy 6, TLA+/TLC, Lean 4, Kani/libFuzzer, and port conformance.
2. **Executable Alloy 6.2.0 Meta-Model** ([`models/relational/TautenVerifier.als`](../../models/relational/TautenVerifier.als) + [`models/relational/mutants/`](../../models/relational/mutants/)): calibrated strictly under both `TAU-A105` Alloy Soundness Laws (`5` UNSAT meta-theorems + `1` SAT unified 6-ring witness in base with zero inline `Mutant_*` asserts, `5/5` SAT `fact`-stripped Non-Tautology Probes, and `13/13` SAT byte-identical `assert` single-line perturbation mutants — including live reproductions of the real `v2.11.1` `StateCell::commit` cross-cell bug, Tympan `#502` `Line::draw_free` bypass, and tautological-assert / fake-inline-mutant calibration evasion).
3. **Executable Non-Circular Completeness Basis** ([`docs/basis/tools.toml`](../basis/tools.toml), [`docs/basis/tasks.toml`](../basis/tasks.toml), [`docs/basis/check_basis.py`](../basis/check_basis.py)): `TB01–TB20` real trench obligations scored honestly (`v2.11.1`: **7 PASS / 4 PARTIAL / 9 FAIL** $\to$ proposed `v2.12 / v3.0`: **20/20 PASS**), calibrated by six degenerate-verifier negative controls.

No Rust code under `crates/`, `proofs/`, or `lean/` changes under this RFC; companion draft RFCs cover [`v2.12` soundness/capabilities/ergonomics](2026-12-31-v2-12-soundness-capabilities-and-ergonomics.md) and [`v3.0` mechanical Alloy 6 $\leftrightarrow$ Rust synchronization](2026-12-31-mechanical-alloy-rust-synchronization.md). Self-hosting `TautenVerifier.als` and gating the completeness basis in Tauten's own CI are tracked in [#288](https://github.com/tauten-dev/tauten/issues/288) and [#289](https://github.com/tauten-dev/tauten/issues/289).

## Motivation

Tauten `2.0`–`2.11.1` evolved rapidly through real adopter burn-downs. While `tauten-analyzer-kernel` (`22` Lean theorems, `19/19` calibrated claims) and `ReadDirFd`/`WriteDirFd` are strong, an empirical audit across all eight adopter repositories exposed critical blind spots that ad-hoc lint additions failed to anticipate:

- **Silent cross-cell confused deputy inside Tauten itself (`TB08`):** `crates/tauten/src/stamped.rs:118-135` checks `rev` without `cell_id`, regressing v0.4.0 `#96`.
- **Dead-kernel verification theater (`TB09`–`TB10`):** Tympan `#502` (`Line::draw_free`) passed `TAU-E001`, `TAU-M002`, and `cargo tauten proofs` while bypassing Ring 0 completely.
- **Shadow-model drift (`TB11`–`TB13`):** Seven repositories maintain Alloy 6 models (`models/relational/*.als`), yet none have mechanical variant bijection, vacuity calibration, or live Rust trace replay.
- **MIR soundness gaps (`TB14`–`TB17`):** `deny_indexing` misses primitive `ProjectionElem::Index`; `rustix::termios` is lumped into `EFF_PROCESS`; `unmodeled_external_in_pure` is JSON-only; `CallKind::FnPtr` is unpropagated; local `..`/`_` partial-projection drift has no gate.
- **Code-golfing friction (`TAdv7`):** Hard per-file SLOC walls (`TAU-C003`) incentivize golfing rather than lowering cognitive complexity (`TAU-C001`/`TAU-C002`).

Writing down $\mathcal{M}_{\text{tauten}}$ first—with an executable Alloy meta-model and a non-circular `TB01–TB20` basis—ensures `v2.12` and `v3.0` close real physical adversaries rather than chasing synthetic checklists.

## Behaviour

- `docs/model/the-model.md` and `docs/model/alloy-rust-sync.md` serve as canonical architecture contracts alongside `docs/ROADMAP.md` and `proofs/TRUST.md`.
- `env -u DISPLAY -u WAYLAND_DISPLAY alloy exec -f -o /tmp/alloy-tauten models/relational/TautenVerifier.als` verifies all 6 base commands (`5` UNSAT meta-theorems + `1` SAT 6-ring witness, `exit 0`), and running `alloy exec` across `models/relational/mutants/M01..M13_*.als` verifies all 13 single-line perturbation mutants (`exit 0`).
- `python3 docs/basis/check_basis.py` validates `TB01–TB20` carrier composition, honest `v2.11.1` vs `v2.12/v3.0` accounting, all six degenerate-verifier negative controls, zero inline `Mutant_*` hygiene, and byte-for-byte `assert <Inv>` identity across `models/relational/mutants/M01..M13_*.als` (`exit 0`).
- As milestones `v2.12-M1`, `v2.12-M2`, and `v3.0-M3` ship, each completed issue updates its tool entry in `docs/basis/tools.toml` to shipped status with live evidence, advancing the shipped scorecard toward `20/20` (gated in [#288](https://github.com/tauten-dev/tauten/issues/288)).

## Proof obligations

None directly in this model/basis RFC: no Rust decision kernel code changes here. Decision-logic proof obligations for the concrete rules derived from `TA1–TA8` are specified in the two companion implementation RFCs:
- [`2026-12-31-v2-12-soundness-capabilities-and-ergonomics.md`](2026-12-31-v2-12-soundness-capabilities-and-ergonomics.md) (`stamp_verify`, `TAU-K001`/`TAU-K002` reachability, `EFF_TTY` bitmask).
- [`2026-12-31-mechanical-alloy-rust-synchronization.md`](2026-12-31-mechanical-alloy-rust-synchronization.md) (`bijection_check`, `alloy_calibration_verdict`).

Self-verification of this RFC's own artifacts:
- **Bounded Relational Meta-Model (`TH4`, `bounded-model`):** `models/relational/TautenVerifier.als` (`5` UNSAT assertions, `1` SAT 6-ring witness, `5/5` SAT Non-Tautology Probes, `13/13` SAT single-line perturbation mutants in `models/relational/mutants/`).
- **Executable Basis Check (`tested`):** `docs/basis/check_basis.py` verifies `TB01–TB20` and `6/6` degenerate controls.

## Design

- **Six Substrates ($\mathcal{S}_1..\mathcal{S}_6$) & Eight Axioms (`TA1..TA8`):** Defined in [`docs/model/the-model.md`](../model/the-model.md).
- **Non-Overlapping Verification Boundary Theorem:** Explicitly assigns each verification tool its orthogonal responsibility (MIR/HIR vs. Alloy 6 vs. TLA+/TLC vs. Lean 4 vs. Kani/libFuzzer vs. Port Conformance) so Tauten never duplicates effort or over-claims bounded results as deductive proofs (`TA8`).
- **Advisory SLOC Scale Bands:** Total-repo and total-crate SLOC are strictly advisory; per-function cognitive complexity (`TAU-C001`) and nesting depth (`TAU-C002`) remain hard gates.
- **Zero-Wiki Repo Storage:** Because `tauten.wiki.git` is not initialized on GitHub, canonical model docs live directly under `docs/model/` in git where PRs, diffs, and CI checks cover them.

## Compatibility and reversibility

Purely additive documentation, Alloy model, and basis files. Zero breaking changes to any `v2.11.1` CLI command, lockfile, or crate API. Fully reversible by removing `docs/model/`, `docs/basis/`, and `models/relational/TautenVerifier.als`.

## Alternatives

1. **Keep evolving via ad-hoc per-adopter RFCs without a unified model:** Rejected; failed to surface `stamped.rs`'s cross-cell regression (`TB08`), Tympan's `draw_free` bypass (`TB09`), and primitive `ProjectionElem::Index` (`TB14`).
2. **Use synthetic benchmark suites instead of `TB01–TB20`:** Rejected; synthetic suites hit ceiling effects (recorded in `docs/STATUS.md`), whereas `TB01–TB20` are non-circular obligations directly grounded in real defects across eight workspaces.
3. **Store model docs in GitHub Wiki:** Rejected; uninitialized on GitHub, outside git history/review, and uncheckable by CI.

## Evidence and tests

- Live Alloy 6.2.0 execution of `models/relational/TautenVerifier.als` (`6/6` base commands) + Non-Tautology Probes (`5/5` SAT) + `models/relational/mutants/M01..M13_*.als` (`13/13` SAT, `exit 0`).
- Live execution of `python3 docs/basis/check_basis.py`: `TB01–TB20` validated, `6/6` degenerate controls killed (`exit 0`).
- In `v3.0-M4` ([#288](https://github.com/tauten-dev/tauten/issues/288)), `TautenVerifier.als` becomes self-hosted under `cargo tauten alloy` with a live `RefinementDriver`.

## Rollout

1. Land model docs (`docs/model/`), `models/relational/TautenVerifier.als`, `docs/basis/`, and draft RFCs on `main` (this commit, tracking Epic [#290](https://github.com/tauten-dev/tauten/issues/290)).
2. Review by Fable / owner acceptance of RFCs A, B, and C.
3. Execute `v2.12-M1` ([#273](https://github.com/tauten-dev/tauten/issues/273)–[#278](https://github.com/tauten-dev/tauten/issues/278)), `v2.12-M2` ([#279](https://github.com/tauten-dev/tauten/issues/279)–[#282](https://github.com/tauten-dev/tauten/issues/282)), `v3.0-M3` ([#283](https://github.com/tauten-dev/tauten/issues/283)–[#286](https://github.com/tauten-dev/tauten/issues/286)), and `v3.0-M4` ([#287](https://github.com/tauten-dev/tauten/issues/287)–[#289](https://github.com/tauten-dev/tauten/issues/289)).

## Unresolved questions

- **Owner question:** Confirm acceptance of `TA1–TA8`, `TB01–TB20`, and the four-milestone `v2.12 / v3.0` roadmap sequencing in Epic [#290](https://github.com/tauten-dev/tauten/issues/290).

## Decision log

- **2026-12-31:** Drafted from Carbon's 8-repo bedrock critique and upgraded following Fable's 8-model Alloy soundness audit (`TautenVerifier.als` + `5/5` Non-Tautology Probes + `13/13` single-line perturbation mutants passing on Alloy 6.2.0).
