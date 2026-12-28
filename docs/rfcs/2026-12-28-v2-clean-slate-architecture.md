---
rfc: "2026-12-28-v2-clean-slate-architecture"
title: "Clean-slate v2 architecture: rustc_driver semantic passes, Sovel-salvaged primitives, and 60-second Lean proofs"
status: accepted
implementation: in-progress
authors:
  - owner
  - carbon
  - neon
created: 2026-12-28
updated: 2026-12-28
issue: "https://github.com/tauten-dev/tauten/issues/206"
milestone: "0.12.0"
supersedes:
  - "2026-12-18-bounded-evidence"
  - "2026-12-27-tested-laws"
  - "2026-12-27-unresolved-effect-rows"
  - "2026-12-27-wiring-witnesses-and-evidence-table"
superseded_by: []
blocked_on: []
---

# RFC: Clean-slate v2 architecture: `rustc_driver` semantic passes, Sovel-salvaged primitives, and 60-second Lean proofs

## Summary

After a two-pass architectural critique comparing `tauten` (`0.11.0`) against its predecessor `sovel` (`sovel-handover`, `0.1-draft.7`, 233,972 lines of Lean for 1/32 language obligations), tauten resets onto a **two-track clean-slate architecture**:

1. **Track 1 — Immediate Quick Wins (`0.12.0`):**
   - Replace `mutants.py`'s 600× Cargo+Charon+Aeneas+Lake re-extraction loop (2–3+ hours on tauten/Writfold, 330m timeouts on Strop) with a **~60-second in-Lean calibrator** ([2026-12-28-in-lean-proof-calibration](2026-12-28-in-lean-proof-calibration.md), [#208](https://github.com/tauten-dev/tauten/issues/208)).
   - Demote syntactic `TAU-N001` (`arithmetic_side_effects`, `integer_division`), `TAU-N002` (lossy `as`), and `TAU-P003` (`indexing_slicing`) out of `core` (`deny` only in `kernel` where Lean subsumption discharges them), ending the E1 `0/120` false-positive and silent-`saturating_sub`/`unwrap_or(0)` tax ([#207](https://github.com/tauten-dev/tauten/issues/207)).
   - Deprecate `TAU-F001` (`#[effects(..)]` nominal `syn` check) ahead of removal in v2 ([#207](https://github.com/tauten-dev/tauten/issues/207)).
   - Package `Tauten.Machine`, `Tauten.Durable`, `Tauten.Total`, `Tauten.Alloc`, and `Tauten.Calibrate` as a standalone Lake library (`TautenMachine`, [#209](https://github.com/tauten-dev/tauten/issues/209)).
2. **Track 2 — Clean-Slate v2 (`2.0-M1` through `2.0-M5`, built in isolation):**
   - **M1 ([#211](https://github.com/tauten-dev/tauten/issues/211)):** Build `crates/tauten-driver`, a thin `rustc_driver` MIR/`TyCtxt` fact-graph extractor reusing the exact nightly `rustc` already pinned for Charon (zero new toolchain, production builds remain on stable Rust).
   - **M2 ([#212](https://github.com/tauten-dev/tauten/issues/212), [#213](https://github.com/tauten-dev/tauten/issues/213), [#214](https://github.com/tauten-dev/tauten/issues/214), [#140](https://github.com/tauten-dev/tauten/issues/140), [#193](https://github.com/tauten-dev/tauten/issues/193)):** Compiler-resolved crate/module capability budgets (`[components.*]`), MIR closure/trait-object capability capture tracking (Sovel `A55/A68`), a small Lean-proved graph-propagation kernel, `#[must_finish]` linear completion (`A17/A18`), async `JoinHandle`/guard checks (`A08/A20`), transitive `tauten-persisted.lock` (`A32`), transitive `unsafe`/FFI audit (`A40/A43`), and a narrow `#[tauten::startup]` boundary (`A50/A54/A62`).
   - **M3 ([#215](https://github.com/tauten-dev/tauten/issues/215), [#216](https://github.com/tauten-dev/tauten/issues/216), [#217](https://github.com/tauten-dev/tauten/issues/217), [#13](https://github.com/tauten-dev/tauten/issues/13)):** Rebuild `crates/tauten` + `crates/tauten-macros` with Sovel's decidable scalar/`.len()` predicate DSL (`#[refined(value <= 100)]` with `const` constructors, Serde, clean Lean), static-only `#[requires]`/`#[ensures]` decoupled from `Result`, Lean-proved generational `Pool<T>` (`A05/A06/A07`) + `Brand<'id>` (`A03`) + `#[derive(Marked)]` replacing unsound `Evidence::redeem()`, and a gated Flux/Z3 SMT spike.
   - **M4 ([#218](https://github.com/tauten-dev/tauten/issues/218), [#219](https://github.com/tauten-dev/tauten/issues/219), [#133](https://github.com/tauten-dev/tauten/issues/133), [#203](https://github.com/tauten-dev/tauten/issues/203)):** Benchmark updated Charon/Aeneas (Hax 0.4) vs. a thin pure-functional THIR/MIR → Lean 4 emitter in `tauten-driver` for OCaml-like `#[tauten::pure]` modules on Writfold, plus auto-generated `Machine` driver conformance harnesses (`#[derive(Conform)]`).
   - **M5 ([#220](https://github.com/tauten-dev/tauten/issues/220), [#221](https://github.com/tauten-dev/tauten/issues/221)):** Delete legacy `syn` scanners, Clippy note scrapers, the 11,494-line `ship`-reuse regex mention tracker, trivial CLI-clerk kernel modules, and the 18 GB monolithic Docker image; ship `<15 MB` binaries + slim Lean image; evaluate replacing remaining Python scripts with compiled Rust `xtask` or Go.

## Motivation & Diagnosis

1. **Bureaucracy over programming model:** Out of 39,166 LOC across `crates/` and `proofs/`, only 2,389 LOC were `crates/tauten` + `tauten-macros` (with **0/4 adopters** depending on them), while 22,188 LOC were unproved checker/proof-record plumbing and 11,494 LOC existed solely to cache around 3-hour `mutants.py` runs.
2. **Proving the clerk while trusting `syn`:** `tauten-check-kernel` proved 20+ CLI-flag/enum helpers while `syn` scanning and Clippy note-scraping suffered structural blind spots (`Dir` name hijacking and closure whitewashing in `TAU-F001`, silent subsumption drops on generic `impl`s, nested struct blindness in `TAU-R005`).
3. **E1 false-positive & silent-corruption tax:** `TAU-N001`, `TAU-N002`, and `TAU-P003` produced `0/120` confirmed defects in E1 while pushing agents to silence lints with `saturating_sub` and `unwrap_or(0)`.
4. **Sovel's 234K-line lesson:** Never build or verify a custom programming language frontend (`sovelc` / Proposal E is explicitly rejected) and never spend Lean tokens on CLI compliance-clerk booleans or `tauten-checks.toml` stdout-scraping wrappers. Spend Lean proofs strictly on reusable domain/protocol kernels (`Tauten.Machine`, `Tauten.Durable`, `Pool<T>`) and the small v2 graph-propagation kernel, and require executable falsification on real adopter code before formalizing any new check.

## Proof Obligations & Honest TCB

- **`0.12.0` (`#207`, `#208`, `#209`):** `TAU-N001`/`TAU-N002`/`TAU-P003` level changes are rule-table edits (`rules.toml`); the existing proved `severity::severity` and `subsume::credit` kernel functions are unchanged. In-Lean calibration obligations are specified in [2026-12-28-in-lean-proof-calibration](2026-12-28-in-lean-proof-calibration.md).
- **`2.0-M2` (`#212`):** The pure fixed-point capability/capture propagation and component budget check over the Fact Graph will be extracted and proved in Lean (`tauten-analyzer-kernel`), explicitly conditional in `proofs/TRUST.md` on `tauten-driver`'s `rustc_driver` MIR fact extraction.
- **`2.0-M3` (`#216`):** `tauten::pool::Pool<T>` (non-wrapping generations, disjoint `edit_pair`) will be extracted and proved in Lean via Aeneas.
- **Unproved & tested:** `tauten-driver` MIR extraction, CLI rendering, and test harnesses remain tested (with real adopter rehearsals on Gripsack/Writfold/Strop) and labelled honestly as compiler/tested checks, never "proved".

## Decision Log

- **2026-12-28 (owner accepted):** Approved the two-track clean-slate reset after reviewing Carbon's Pass 1 (`tauten`) and Pass 2 (`sovel` × `tauten`) critiques. Superseded `2026-12-18-bounded-evidence` and all four `2026-12-27-*` RFCs; authorized clean-slate GitHub issue grooming and immediate execution starting with `0.12.0` speedups.
