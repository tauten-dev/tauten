---
rfc: "2026-12-31-v2-12-soundness-capabilities-and-ergonomics"
title: "v2.12 / v3.0 Soundness Closures, Universal tauten::cap OS Primitives & Ergonomics"
status: draft
implementation: not-started
authors:
  - carbon
  - curator
created: 2026-12-31
updated: 2026-12-31
issue: "https://github.com/tauten-dev/tauten/issues/290"
milestone: "v2.12-M1: Critical Soundness & MIR Closures"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
---

# RFC: `v2.12 / v3.0` Soundness Closures, Universal `tauten::cap` OS Primitives & Ergonomics

## Summary

This RFC specifies the concrete bug fixes, MIR soundness closures, universal OS capabilities (`#![forbid(unsafe_code)]`), contract macro upgrades, and `tauten.v2.toml` ergonomics improvements discovered across eight real adopter workspaces (`gripsack`, `tally`, `strop`, `haft`, `collet`, `alder`, `kerf`, `tympan`). Together with the companion [Alloy 6 sync RFC](2026-12-31-mechanical-alloy-rust-synchronization.md), it closes `TB08–TB10` and `TB14–TB20` across three milestones:

- **`v2.12-M1` (Critical Soundness & MIR Closures, `#273`–`#278`):**
  1. Fix `StateCell`/`Stamped` cross-cell confused-deputy bug with per-cell `cell_id` + Lean-proved `stamp_verify` (`TB08`, `#273`).
  2. Catch primitive slice/array `ProjectionElem::Index` (`BoundsCheck`) under `deny_indexing = true` (`TAU-U004`, `TB14`, `#274`).
  3. Split `EFF_TTY` (`rustix::termios` / non-fork PTY ioctls) from `EFF_PROCESS` (`TB15`, `#275`).
  4. Promote `unmodeled_external_in_pure` to hard `TAU-E003` and track `CallKind::FnPtr` capability coercions (`TB16`, `#276`).
  5. Enforce zero dead-kernel bypass (`TAU-K001` `#[tauten::critical_driver]`) and live Ring-0 reachability (`TAU-K002`, `TB09`–`TB10`, `#277`).
  6. Add `TAU-S060` (`#[tauten::exhaustive]` / `[structure].deny_own_enum_wildcards = true`) banning silent `..`/`_` partial-projection drift (`TB17`, `#278`).
- **`v2.12-M2` (Universal OS Capabilities & Macros, `#279`–`#282`):**
  1. `WriteDirFd::stage_atomic` (`#[must_finish] AtomicFileFdTx`, `TB19`, `#279`).
  2. `cap::FlockDir` + `#[must_finish] FlockGuard` (`0700`/`0600`, `pass_on_exec`) and `Subprocess::clean_group_command` (`TB19`, `#280`).
  3. Feature-gated `cap::Pidfd` (3-step `pidfd_open` + `start_ticks` + `fdinfo`) and `cap::UnixSocketCap` / `PeerCred` (`TB18`, `#281`).
  4. Named integer `const` paths in `#[tauten::refined]` and multi-state `#[tauten::linear]` typestate macro (`TB20`, `#282`).
- **`v3.0-M4` (Ergonomics & Advisory SLOC Scale Bands, `#287`):**
  1. Optional `ring = 0..5` and `[component_groups]` shorthand in `tauten.v2.toml` compiling to exact inward `DepRule`s with `Ring4 ⊥ Ring3`.
  2. Demote `TAU-C003` (`max_file_prod_sloc`) default severity to advisory (`Severity::Warning` / `advise`) while keeping `TAU-C001` (cognitive complexity) and `TAU-C002` (nesting depth) as hard CI error gates.

## Motivation

Every item above directly addresses a concrete defect or repeated boilerplate observed in production repositories:

- **`stamped.rs` regression (`#273`):** `crates/tauten/src/stamped.rs:118-135` checks `stamped.rev == actual` without `cell_id`, letting `cell_a` commit to `cell_b` at equal `Rev` (`Mutant_V211RevOnlyStampAllowsCrossCellCommit`).
- **Primitive indexing hole (`#274`):** `slice[i]` lowers to MIR `ProjectionElem::Index` rather than `Index::index`, passing `deny_indexing = true` with zero errors.
- **`EFF_TTY` vs `EFF_PROCESS` (`#275`):** `collet`'s `seam` and `stride` had to allow `"process"` solely for `termios`, blinding Tauten to accidental `Command::new("sh")` calls.
- **Unmodeled externals & `FnPtr` (`#276`):** Unknown crates in `effects = []` components default to `0` effects unless `external_deps = []` is set, and `fn()` pointers drop all effect propagation edges.
- **Dead-kernel bypass (`#277`):** Tympan `#502` (`Line::draw_free`) emitted unchecked ops in a pure Ring-2 function without calling Ring 0 (`Mutant_DeadKernelDrawFreeBypass`).
- **Wildcard drift (`#278`):** Strop `POS-1` and Gripsack's enum rules manually guard against `..` and `_` swallowing newly added fields/variants.
- **Universal `cap` duplication (`#279`–`#281`):** `stage_atomic`, `FlockDir`, `clean_group_command`, `Pidfd`, and `UnixSocketCap`/`PeerCred` are each independently reimplemented across 2–4 adopter repos (and `UnixSocketCap` removes Strop's last `strict_ambient = false` carve-out).
- **Config & SLOC friction (`#287`):** `alder/tauten.v2.toml` is 362 lines of repetitive `allowed_deps`; rigid file SLOC CI walls (`TAU-C003`) incentivize golfing instead of reducing complexity (`TAdv7`).

## Behaviour

### New & Updated Rules

| Rule ID | Epistemic Grade | Default Severity | Meaning |
| :--- | :--- | :--- | :--- |
| **`TAU-U004`** *(upgraded)* | `compiler-mir` | Error (when `deny_indexing = true`) | Now catches both `Index::index` trait calls AND primitive MIR `ProjectionElem::Index` / `AssertKind::BoundsCheck`. |
| **`TAU-E001`** *(updated)* | `proved-under-assumptions` | Error | Adds `"tty"` (`EFF_TTY`) effect bit distinct from `"process"` (`EFF_PROCESS`). |
| **`TAU-E003`** *(hardened)* | `proved-under-assumptions` | Error | Blocking error on unmodeled external crate calls or unverified `FnPtr` capability coercions inside `effects = []` components. |
| **`TAU-K001`** *(new)* | `proved-under-assumptions` | Error | `#[tauten::critical_driver]` (or `[proofs].critical_drivers`) item in Ring 2 does not transitively call a proved Ring-0 kernel decision. |
| **`TAU-K002`** *(new)* | `proved-under-assumptions` | Error (when `require_live_callers = true`) | Proved Ring-0 kernel item has zero transitive callers from production Ring 4/5 entrypoints. |
| **`TAU-S060`** *(new)* | `compiler-mir` | Error | `#[tauten::exhaustive]` item (or component with `deny_own_enum_wildcards = true`) contains `..` struct rest pattern or `_` wildcard arm over a workspace-local ADT. |
| **`TAU-C003`** *(default changed)* | `heuristic` | Advisory Warning (`advise`) | Per-file SLOC becomes advisory by default (opt-in `sloc_severity = "error"` remains available, but total-repo/crate SLOC is never a hard CI failure wall). `TAU-C001`/`TAU-C002` stay hard errors. |

### `tauten.v2.toml` Shorthand (`#287`)

```toml
[component_groups]
pure_core = ["kernel", "manifest"]

[[components]]
name = "cli"
ring = 4          # Automatically allows rings 0, 1, 2 (strictly excluding ring 3 Host!)
effects = []
```

## Proof obligations

1. **`stamp_verify` (`#273`, `crates/tauten-pool-kernel`):**
   - Signature: `pub fn stamp_verify(expected_cell: u64, expected_rev: u64, stamp_cell: u64, stamp_rev: u64) -> bool`.
   - Theorems: `stamp_verify_iff`, `stamp_other_cell_refused`, `stamp_stale_rev_refused`, calibrated in `proofs/Audit.lean` (`0` failures).
2. **`EFF_TTY` bitmask extension (`#275`, `crates/tauten-analyzer-kernel`):**
   - Verify existing `propagate` / `budget_clean` bitmask theorems over the widened `u32` mask (adding `EFF_TTY` bit without collapsing `EFF_PROCESS`), re-calibrated in `proofs/Audit.lean`.
3. **Kernel-routing & live-caller reachability (`#277`, `crates/tauten-analyzer-kernel`):**
   - Functions: `critical_drivers_routed(edges, critical_ids, kernel_ids) -> Vec<u32>` and `dead_kernel_items(edges, entry_ids, kernel_ids) -> Vec<u32>`.
   - Theorems: `critical_routed_sound_iff`, `dead_kernel_empty_iff`, calibrated via `TautenMachine.Calibrate` (`0` failures).
4. **Tested and unproved:**
   - MIR `ProjectionElem::Index` extraction (`#274`), `ReifyFnPointer` edge extraction (`#276`), HIR wildcard pattern walking (`#278`), OS syscall wrappers in `tauten::cap` (`#279`–`#281`, discharged against Linux kernel integration tests per `TH2`), proc-macro expansion (`#282`), and TOML `ring = 0..5` desugaring into `DepRule` (`#287`).

## Design

- **Zero `unsafe` in `crates/tauten`:** All new `tauten::cap` primitives (`AtomicFileFdTx`, `FlockDir`, `FlockGuard`, `Pidfd`, `UnixSocketCap`, `PeerCred`, `SupervisedChild`) build exclusively over safe `rustix` / `std::os::unix`, preserving `#![forbid(unsafe_code)]`.
- **Feature Gating:** `Pidfd` (`feature = "pidfd"`), `UnixSocketCap` (`feature = "unix-socket"`), and `FlockDir` (`feature = "flock"` or `dir-fd`) stay opt-in so `default-features = false` preserves zero third-party runtime dependencies.
- **Explicit Scope Boundary:** Container sandboxing (`bwrap`/seccomp), Wayland protocols (`ext-session-lock-v1`), and TTY `poll(0)` frame-stamped state machines remain application-specific and are explicitly excluded from `tauten::cap`.
- **Ring Shorthand Desugaring (`#287`):** `ring = r` expands deterministically before kernel checking into `allowed_deps` containing all components with `ring' <= r` **except** that `ring = 4` never includes `ring = 3` (`Ring4 ⊥ Ring3`, Axiom `TA2`), and `ring = 0` enforces `external_deps = []` and `effects = []`.

## Compatibility and reversibility

- **Minor Breaking / Strictness Changes (documented in `CHANGELOG.md`):**
  - `EFF_TTY` split (`#275`): TUI crates migrating from `"process"` to `"tty"` gain stricter subprocess protection; existing `"process"` configs continue to compile unless they drop `"process"`.
  - Hard `TAU-E003` (`#276`) and primitive `TAU-U004` (`#274`): may surface previously hidden violations in pure components; existing ratchets (`--write-ratchet`) allow incremental burn-down without halting adopters.
  - `StateCell::commit` (`#273`): API signature unchanged; only cross-cell misuse (a bug) is now rejected.
  - `TAU-C003` advisory default (`#287`): relaxes friction; projects wanting hard per-file SLOC errors may opt in via `[structure].sloc_severity = "error"`.

## Alternatives

1. **Leave OS primitives (`FlockDir`, `Pidfd`, `stage_atomic`, `UnixSocketCap`) in each adopter repo:** Rejected under D-0123; four repos already duplicate fragile syscall flags and Strop carries a `strict_ambient = false` carve-out solely for Unix sockets.
2. **Use Clippy's `indexing_slicing` instead of MIR `ProjectionElem::Index`:** Rejected; Clippy is outside Tauten v2's unified MIR/ratchet pipeline and cannot integrate with `tauten.v2.toml` component scoping.
3. **Keep `TAU-C003` hard error:** Rejected; empirically produces code-golfing and broad `exclude_files` exemptions across adopters (`TAdv7`).

## Evidence and tests

- Lean proofs + `TautenMachine.Calibrate` (`0` failures) for `#273`, `#275`, `#277`.
- Planted-violation fixtures for `TAU-U004` primitive indexing, `EFF_TTY` vs `Command::new`, `TAU-E003` unmodeled crate & `FnPtr`, `TAU-K001` (`draw_free` repro), `TAU-K002`, and `TAU-S060`.
- Linux integration tests for `StateCell` cross-cell refusal, `AtomicFileFdTx`, `FlockDir`/`pass_on_exec`, `Pidfd` recycle refusal, `UnixSocketCap`/`PeerCred`, and `SupervisedChild` PGID reap.
- Trybuild compile-fail + runtime tests for `#[refined(const)]` and `#[tauten::linear]`.

## Rollout

- **`v2.12-M1` (`#41`):** `#273`, `#274`, `#275`, `#276`, `#277`, `#278` (closes `TB08`–`TB10`, `TB14`–`TB17`).
- **`v2.12-M2` (`#42`):** `#279`, `#280`, `#281`, `#282` (closes `TB18`–`TB20`).
- **`v3.0-M4` (`#44`):** `#287` (ring shorthand & advisory `TAU-C003`), `#288` (self-hosting), `#289` (coherence audit).

## Unresolved questions

- **Owner question:** Confirm `TAU-E003` hard-error promotion in `v2.12-M1` vs. one-release warning window (ratchet support already provides incremental burn-down).

## Decision log

- **2026-12-31:** Drafted from Carbon's 8-repo empirical audit and `TautenVerifier.als` meta-model findings.
