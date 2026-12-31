---
rfc: "2026-12-31-closed-external-deps-and-aeneas-splitter"
title: "Lean-proved closed third-party dependency lists ([dependencies_policy] & external_deps) and compiled Rust per-module Aeneas splitter"
status: accepted
implementation: complete
authors:
  - owner
  - neon
  - carbon
created: 2026-12-31
updated: 2026-12-31
issue: "https://github.com/tauten-dev/tauten/issues/262"
milestone: "2.7.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Closed external dependencies & compiled Rust Aeneas splitter (`2.7.0`)

## Summary

Milestone `2.7.0` closes `#262` and `#263`, retiring ~1,970 lines of custom
Python architecture and proof-splitting scripts across Gripsack and Writfold:

1. **Lean-proved closed third-party dependency lists & global deny policy (`#262`):**
   - **Kernel first (`crates/tauten-analyzer-kernel`):** Add `id_in_list(id: u32, list: &[u32]) -> bool`
     and `ext_dep_permitted(pkg: u32, has_closed_list: bool, allowed: &[u32], denied: &[u32]) -> bool`
     (plus `ExtDepVerdict`: `Allowed`, `Denied`, `NotInClosedList`, decided by
     `ext_dep_check(pkg: u32, has_closed_list: bool, allowed: &[u32], denied: &[u32]) -> ExtDepVerdict`).
     Extract via Charon/Aeneas, prove `id_in_list_iff`, `ext_dep_check_spec`,
     and `ext_dep_permitted_iff` in `proofs/V2Proofs/Analyzer.lean` using only
     `[propext, Classical.choice, Quot.sound]`, and calibrate in `proofs/Audit.lean`
     (`19/19` kernel claims, `failures=0`).
   - **Config (`tauten.v2.toml`):**
     - `[components.<name>].external_deps: Option<Vec<String>>` — `None` means
       unconstrained; `Some([])` forbids all third-party crates; `Some([...])`
       is a closed allowlist of Cargo package names (normal + build deps,
       including target-specific tables and renamed packages resolved to their
       real Cargo package name; `dev-dependencies` documented out of scope).
     - `[dependencies_policy].deny: Vec<String>` — Cargo package names forbidden
       anywhere in the resolved workspace dependency graph (including transitive
       dependencies).
   - **Shell (`crates/tauten-analyzer/src/deps.rs`):**
     - Invokes `cargo metadata --format-version 1` **only** when at least one
       component sets `external_deps` or `[dependencies_policy].deny` is
       non-empty (zero cost otherwise).
     - Maps rustc crate names back to real Cargo package names via
       `packages[].targets[]`.
     - For crate-level components, checks normal+build `Cargo.toml` deps via
       `ext_dep_check` (`TAU-M004` for unlisted external dep, `TAU-M005` for
       globally denied package). For crates partitioned into multiple intra-crate
       components, checks each sub-component's MIR external crates (both
       `CallEdge.callee_crate` and leading segments of `TypeRef.adt_paths`)
       against its own `external_deps`, and checks the crate's `Cargo.toml`
       deps against the union of its claiming components' `external_deps`.
     - Labels verdicts honestly as `ClaimBasis::ProvedUnderAssumptions`.
2. **Compiled Rust per-module Aeneas splitter & `cargo tauten split-lean` / `proofs extract` (`#263`):**
   - Implement the complete per-module Aeneas Lean splitter in compiled Rust
     (`crates/tauten-driver/src/split_lean.rs`, zero Python), supporting:
     - Auto-detection of `<crate_snake>` / `<CratePascal>` from Aeneas output
       (no hardcoded crate name), with `Extern.lean` emitted iff external
       `[alloc::...]` / `[core::...]` helper declarations exist.
     - Per-module & per-submodule splitting (`foo::bar` -> `<Crate>/Foo/Bar.lean`),
       Tarjan SCC grouping (named after ancestor module when cyclic), shared
       `Types.lean` vs module-local `<Module>/Types.lean` for `@[discriminant]`
       enums, and source-position canonical ordering independent of Aeneas's
       declaration order.
     - Fail-closed conservation checking before any file is written: byte-for-byte
       declaration preservation, intra-file dependency order, acyclic module
       imports, and discriminant instance-name preservation / collision refusal.
     - Import narrowing (`--narrow-imports <files...>`) replacing umbrella
       `import Extracted.<Crate>` with exact per-file module imports.
   - CLI entrypoints (avoiding collision with existing MIR `cargo tauten extract`):
     - `cargo tauten split-lean <DIR> [--check] [--narrow-imports <FILES...>]`
     - `cargo tauten proofs extract [--check]` driven by `[proofs]` in
       `tauten.v2.toml` (`crate`, `extracted`, `split = "module" | "single"`),
       running shadow-workspace `charon` + `aeneas` + Rust splitter and
       checking drift (`--check`) or updating committed `extracted`.
   - Labelled honestly as a **tested conservation-checked parser** (not Lean-proved),
     with Lean's `lake build` elaboration as the final soundness check.

## Proof Obligations

- `crates/tauten-analyzer-kernel`: `id_in_list`, `ext_dep_check`,
  `ext_dep_permitted` extracted via Charon/Aeneas, proved in
  `proofs/V2Proofs/Analyzer.lean`, and calibrated in `proofs/Audit.lean`
  (standard 3 axioms only, `failures=0`).
- `#262` shell verified by unit tests + planted end-to-end `cargo metadata`
  reject fixtures (normal dep, build dep, renamed package, transitive deny,
  empty closed list, intra-crate MIR external crate).
- `#263` verified by porting all self-tests from both Gripsack and Writfold
  `split.py` forks into Rust unit tests + rehearsing against both Gripsack's
  and Writfold's real kernel extractions.

## Decision Log

- **2026-12-31 (accepted under owner delegation):** Curated into `2.7.0` via
  Carbon triage; CLI uses `cargo tauten split-lean` / `cargo tauten proofs extract`
  to avoid colliding with MIR `cargo tauten extract`.
