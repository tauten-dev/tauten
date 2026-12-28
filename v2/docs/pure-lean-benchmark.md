# Pure-Rust -> Lean 4 Benchmark (`#218`): Candidate 4A vs. Candidate 4B

Head-to-head empirical benchmark on unmodified real adopter crate
`writfold-domain` (`crates/writfold-domain`, 5 files: `ids.rs`, `plan_view.rs`,
`text.rs`, `units.rs`, `lib.rs`).

## Measured results (4 CPUs, offline `tauten:local`, Lean 4.35.0)

| Metric | Candidate 4A: Charon + Aeneas (`8cae8fd` / `c5eb4a2`) | Candidate 4B: `tauten-v2 emit-lean` (`tauten-driver/src/pure_lean.rs`) |
|---|---|---|
| Extraction wall time | `10.60s` (`36.7s` user CPU) | **`0.15s`** (**70x faster**) |
| Emitted Lean 4 LOC | `4,000` lines | **`253` lines** (**15.8x smaller**) |
| Extraction errors | `5` errors (`Interp.ml` internal errors on `TryFrom`/closure + binop on `text.rs`), partial output only | **`0` errors** (`22` ADTs + `29` pure functions emitted cleanly; impure/unsupported functions cleanly skipped) |
| Lean runtime dependencies | Full Aeneas + Mathlib | **Bare Lean 4** (zero external imports) |
| Lean 4.35.0 typecheck time | Does not typecheck without `-split-files` + manual external axioms | **`0.835s`** (`lean WritfoldDomain.lean`, exit 0) |
| Generated style | `Result` monad + `Usize` scalar wrappers + `WP.spec` | Direct OCaml-like `structure` / `inductive` / pure `def` (`rfl`/`simp`/`omega`) |

## Example output from Candidate 4B on `writfold-domain`

```lean
def ids_GitObjectFormat_width (self : GitObjectFormat) : Nat :=
  (match self with | GitObjectFormat.Sha1 => 40 | GitObjectFormat.Sha256 => 64)

def plan_view_Closed_word (self : Closed) : String :=
  (match self with | Closed.Passed => "passed" | Closed.Attested => "attested" | Closed.Waived => "waived")
```

## Decision

**Ship Candidate 4B (`tauten-v2 emit-lean`) alongside Charon + Aeneas (4A):**

1. **Use `tauten-v2 emit-lean` (4B)** for `#[tauten::pure]` value-oriented
   domain models, ADTs, and pure state machines (OCaml-like ergonomics, `<1s`
   end-to-end extraction + bare Lean typechecking, zero Aeneas/Mathlib
   boilerplate).
2. **Use Charon + Aeneas (4A)** for imperative `no_std` kernels with `&mut`,
   `Vec`, slices, and bit-exact integer overflow reasoning
   (`tauten-analyzer-kernel`, `tauten-pool-kernel`, adopter `*-kernel` crates).
3. **Honest TCB note:** `emit-lean` models Rust unsigned/signed integers as
   unbounded Lean `Nat`/`Int` (assuming `overflow-checks = true` or
   `saturating_*` at runtime); kernels requiring machine-width overflow proofs
   stay on Aeneas.
