# Flux / Z3 SMT Refinement Spike Report (`#217`)

**Decision:** **No-Go for v2.0** (parked with explicit reopen trigger in `#30`).
Rely on `overflow-checks = true` (`TAU-H001`) + Sovel-DSL `#[refined]` (`#215`)
+ Charon/Aeneas Lean 4 proofs for pure kernels (`tauten-analyzer-kernel`,
`tauten-pool-kernel`, adopter `*-kernel` crates).

## Empirical evidence from real adopters

Measured on the two primary arithmetic/indexing-heavy adopter crates:

| Crate | Files | LOC | `[..]` index exprs | Checked/sat arith | Slice/range ops | Loops |
|---|---:|---:|---:|---:|---:|---:|
| `gripsack-kernel` | 26 | 5,872 | 401 | 6 | 84 | 236 |
| `writfold-core` | 190 | 32,102 | 3,446 | 134 | 510 | 1,395 |

## Cost vs. precision assessment

1. **Nightly compiler pin conflict:** `flux-rs` pins its own moving `rustc`
   nightly (`rustc_private` driver), distinct from Charon's pinned nightly
   (`nightly-2026-09-17`) that `tauten-driver` already reuses for zero extra
   toolchain weight. Shipping a *third* Rust toolchain plus Z3 (`+400 MB` image
   weight and an independent breakage axis on every Rust bump) directly
   contradicts the v2 slimming goal (`#220`).
2. **Annotation burden on existing adopters:** Flux requires `#[flux::sig(...)]`
   liquid signatures on every loop-carrying helper and container API. Across
   `writfold-core`'s 190 files / 1,395 loops, annotating non-kernel application
   code would recreate the exact annotation friction `v2` eliminated by moving
   to MIR-inferred effects (`#212`).
3. **Overlap with existing proved guarantees:**
   - Pure kernels (`gripsack-kernel`, `tauten-analyzer-kernel`,
     `tauten-pool-kernel`) are ALREADY extracted via Charon/Aeneas and proved
     panic-free / bounds-safe in Lean 4 with standard axioms only and ~15s gate
     runtime — strictly stronger than bounded SMT liquid types.
   - Outside kernels, `overflow-checks = true` + `#[refined(expr)]` (with
     compile-time `lit<const V>()` and validating Serde `Deserialize`) covers
     scalar bounds with zero extra toolchain dependencies.

## Reopen trigger (recorded in `#30`)

Reopen an opt-in `smt-checked` lane only if:
- An adopter crate has a dense numerical/DSP/codec kernel (e.g. >500 unchecked
  arithmetic/index obligations where Aeneas extraction is impractical) AND
- Flux (or a successor SMT pass) tracks the same pinned `rustc` nightly as
  `tauten-driver` / Charon without adding a third toolchain.
