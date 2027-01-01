# Lean, Charon and Aeneas

How a kernel's decisions get proofs: which route, how to write Rust that translates, and how the
proofs are calibrated. Drawn from Gripsack, Tympan, Strop, Writfold and Collet.

## 1. Choosing Charon/Aeneas vs Native Lean Differential Oracle

| Criterion | Charon/Aeneas Extraction (`gripsack`, `strop`, `tympan`, `writfold`) | Native Lean 4 + `*-calc` Oracle (`collet`) |
|---|---|---|
| **Best for** | Decision kernels, barrier plans, integer geometry checkers, small slice/index algorithms where theorem must directly name shipped Rust. | Layout/drawing/parser calculi where imperative slice loops would incur 3–4× monadic WP proof bloat (Writfold stop rule: >1,000 SLOC of `UScalar`/`Slice.index_usize` plumbing). |
| **Drift guard** | `cargo tauten proofs extract --check` refuses any diff between Rust and `proofs/Extracted/`. | Compiled native Lean binary (`*-calc`) exercised against Rust via `proptest` in `tests/lean_differential.rs`. |
| **What to say** | "proved for the kernel function F under assumptions A" | "proved for the model M, tied to the code by differential tests" |
| **Shared rule** | **Prove checkers, test tables.** Never prove concrete keymap/flag tables in Lean—prove the generic checker sound, and run it in tests. | Same: prove algebraic laws (conservation, monotonicity, round-trip, non-injection); never prove tautological `f = copy_of_f` mirrors. |

## 2. Writing Kernel Rust That Translates Cleanly (Charon + Aeneas)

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
| `Cell`, `RefCell`, atomics, anything over `UnsafeCell` | Aeneas translates a write through `&self` as no write; a proof can then hold of the translation and fail of the code ([Aeneas #1525](https://github.com/AeneasVerif/aeneas/issues/1525)) | Pass the state in and return the new state |

## 3. In-Lean Mutation Calibration (`Tauten.Calibrate`)

Every audited theorem is calibrated in a single Lean session (`proofs/Audit.lean`) against
mutations of the function. The tool generates them; the author does not list them
([`Calibrate.lean`](https://github.com/tauten-dev/tauten/blob/main/lean/tauten-machine/TautenMachine/Calibrate.lean)):

- **Axiom check (`Lean.collectAxioms`):** Allow **only** `propext`, `Classical.choice`,
  `Quot.sound`. Reject `sorryAx`, `Lean.ofReduceBool`, `native_decide`, `bv_decide`.
- **Single-session calibration:** Call `runCalibration`, `runCalibrationMulti` (multi-library
  repos), or `runCalibrationChunks` (40-claim chunks for >500 claims, optionally sharded with
  `TAUTEN_CALIBRATE_SHARD=0/4..3/4`).
- **Gate contract:** `cargo tauten proofs` asserts `CALIBRATE_SUMMARY ... failures=0`. A
  claim that no generated mutation breaks is never counted as proved.
