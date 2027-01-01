# Verification Boundaries, Charon/Aeneas Pitfalls & Calibration

Synthesized from Gripsack RFC `2026-12-27-verification-boundaries`, Tympan `AGENTS.md`,
Strop `AGENTS.md`, Writfold `AGENTS.md`, and Collet RFC-0006/0008.

## 1. Master Verification Boundary Matrix (Pre-RFC & Rings 0–4)

| Boundary | Failure Modes Ruled Out | Primary Tool | Calibration / Secondary Check |
|---|---|---|---|
| **Pre-RFC & Trust-Boundary Design** | Multi-step adversary exploits (2-PR trust-root takeover, key-rotation history downgrade, paired-node rewinds, tree-context ancestor escapes) | **Alloy 6** (`models/relational/*.als`, headless `alloy exec`) | **`TAU-A105` Two-Law Calibration:** (1) `fact`-stripped Non-Tautology Probe flips 100% of `check <Inv>` `UNSAT -> SAT`, (2) `models/relational/mutants/*.als` single-line perturbations run byte-identical `assert <Inv>` (`expect 1` = `SAT`; zero inline `Mutant_*` predicates) + `HappyPath_*` (`SAT`) |
| **Cross-Process × OS Kernel World** | OS concurrency, crash interleavings, live-process UAF, multi-process lock deadlock, inherited `flock` races across `exec`, timers, liveness | **TLA+ / TLC** (`models/protocols/*.tla` / `models/*.tla`) | Mandatory failing mutant per property (`models/mutants/*.cfg`) + barrier-synced Linux e2e |
| **Ring 0 (`*-kernel`)** | Unbounded algebraic & functional laws, edge refusals, overflow, slice OOB, order dependence, state-machine invariant breaks | **Lean 4** (Charon/Aeneas extraction *or* native differential oracle `*-calc`); axioms $\subseteq$ `{propext, Classical.choice, Quot.sound}` | **100% mutant kill** via in-Lean `Tauten.Calibrate` (`failures = 0`) |
| **Ring 0 × Single-Writer Crash World** | User data loss, partial published objects, premature temp deletion across power-loss subsets | **Lean 4** (`Tauten.Machine` + `FsSemantics.lean`) | Exhaustive cut/power-loss trace replay (`MemFs::explore` + `MemFs::inject`) |
| **Ring 1 (`*-manifest`, `*-model`)** | Malformed-input panics, chunk/UTF-8 boundary bugs, non-canonical ID sorting, span/diagnostic drift | **Tauten v2.11 (`effects = []`)** + **libFuzzer** | Surgical `#[cfg(kani)]` on canonicalizers & byte/UTF-8 boundaries + `every_code` diagnostic fixtures |
| **Ring 2 (`*-engine` parsers)** | Binary offset overflow, OOB reads, relocation corruption, chunk/UTF-8 boundary errors, symlink escape | **Surgical `#[cfg(kani)]`** + **Differential libFuzzer** (`MemFs` vs `RealFs`) | Tauten v2.11 `effects = []` + fault-injection suites |
| **Ring 3 (`*-host` adapters & FFI)** | Symlink/FIFO escape, redirect token leaks, `execve` pointer/NUL/budget UB | **Shared OS Conformance Suite** (`MemFs` + `RealFs`) + **Surgical Kani** on FFI layouts | Tauten v2.11 narrow `effects` + `#[tauten::startup]` + `deny_extern_c_unwind` + `rustls`-only |
| **Ring 4 (`*-cli`) & Whole-Workspace Architecture** | Ambient I/O, DAG inversions, persisted schema drift, dropped linear handles, excessive complexity/nesting, help/exit drift | **Tauten v2.11** (zero-ratchet MIR/HIR effect/DAG/startup/persisted/linear/complexity enforcement) | `tests/tauten-planted/` live gate + offline `e2e/` against fake TLS/proxy/release hosts |

### Advisory SLOC Scale Band Rule

Treat total and per-crate SLOC budgets in RFCs and design docs as **flexible architectural
scale bands** (order-of-magnitude sanity checks), **never** hard CI walls that trip
implementers or incentivize code golfing. Genuine modularity is enforced mechanically by
Tauten v2.11's per-function `max_cognitive_complexity`, `max_nesting_depth`, and ADT surface
checks (`TAU-C001`..`TAU-C004`).

## 2. Choosing Charon/Aeneas vs Native Lean Differential Oracle

| Criterion | Charon/Aeneas Extraction (`gripsack`, `strop`, `tympan`, `writfold`) | Native Lean 4 + `*-calc` Oracle (`collet`) |
|---|---|---|
| **Best for** | Decision kernels, barrier plans, integer geometry checkers, small slice/index algorithms where theorem must directly name shipped Rust. | Layout/drawing/parser calculi where imperative slice loops would incur 3–4× monadic WP proof bloat (Writfold stop rule: >1,000 SLOC of `UScalar`/`Slice.index_usize` plumbing). |
| **Drift guard** | `cargo tauten proofs extract --check` refuses any diff between Rust and `proofs/Extracted/`. | Compiled native Lean binary (`*-calc`) exercised against Rust via `proptest` in `tests/lean_differential.rs`. |
| **Shared rule** | **Prove checkers, test tables.** Never prove concrete keymap/flag tables in Lean—prove the generic checker sound, and run it in tests. | Same: prove algebraic laws (conservation, monotonicity, round-trip, non-injection); never prove tautological `f = copy_of_f` mirrors. |

## 3. Writing Kernel Rust That Translates Cleanly (Charon + Aeneas)

`cargo clippy` and `cargo test` accept Rust that Charon/Aeneas rejects or turns into
disallowed axioms. Run `cargo tauten proofs extract` early and avoid these pitfalls
(catalogued in Tympan & Gripsack):

| Do NOT write in Ring 0 | Why it fails extraction / audit | Write instead |
|---|---|---|
| Parameters or locals matching a kernel module name (`check`, `geom`, `route`, `scene`, `snap`, `print`) or Lean keywords (`given`) | Shadows the generated Lean namespace or fails Lean parse | Distinct names (`whole`, `rows`, `entry`) |
| `==` / `!=` on `Option` (directly or via `#[derive(PartialEq)]` on structs holding `Option`) | Aeneas emits an unmodeled axiom (rejected by axiom audit) | Explicit `match`, `matches!`, or a `same_*` helper |
| `?` on `Option` (`?` on `Result` is fine) | Emits an axiom | `match` or `if let` |
| `let x = a == b \|\| c == d;` (or `&&` of comparisons) | Aeneas emits `Prop` where `bool` is expected | Small helper function returning the boolean expression |
| Negated constant ranges like `(-LIMIT..=LIMIT).contains(&x)` | Charon rejects negated range bounds | Two explicit comparisons (`x >= -LIMIT && x <= LIMIT`) |
| Closures, iterator combinators, `Option::copied`, `i64::pow`, `as` casts, indexing `s[i]` | Unsupported or emits axioms / panics | Explicit `while` loops with `slice.get(i)`, `checked_*`, `match` |
| Derived `Debug` / test-only `PartialEq` | Pollutes extracted Lean | Exclude in `[package.metadata.charon] exclude = [...]` |

## 4. In-Lean Mutation Calibration (`Tauten.Calibrate`)

Every audited theorem must be calibrated against synthetic mutations in a single Lean
session (`proofs/Audit.lean`), replacing slow external Python mutant scripts:

- **Axiom check (`Lean.collectAxioms`):** Allow **only** `propext`, `Classical.choice`,
  `Quot.sound`. Reject `sorryAx`, `Lean.ofReduceBool`, `native_decide`, `bv_decide`.
- **Single-session calibration:** Call `runCalibration`, `runCalibrationMulti` (multi-library
  repos), or `runCalibrationChunks` (40-claim chunks for >500 claims, optionally sharded with
  `TAUTEN_CALIBRATE_SHARD=0/4..3/4`).
- **Gate contract:** `cargo tauten proofs` asserts `CALIBRATE_SUMMARY ... failures=0`. A
  claim with no killing mutant is never counted as proved.
