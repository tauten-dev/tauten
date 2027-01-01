# tauten 2.0

**Compiler-resolved architecture enforcement and Lean 4 proofs for Rust.**

tauten 2.0 combines a `rustc_driver` MIR/`TyCtxt` analyzer (reusing Charon's
pinned nightly in an isolated target directory), Lean-proved `no_std` decision
kernels (`tauten-analyzer-kernel` and `tauten-pool-kernel`), an OCaml-like
pure-Rust-to-Lean-4 emitter (`cargo tauten emit-lean`), and a clean Sovel-grade
runtime library (`tauten` + `tauten-macros`).

Every verdict is labelled honestly as **proved-under-assumptions** (decided by
the Lean-proved kernel over MIR facts; see [proofs/TRUST.md](proofs/TRUST.md)),
**compiler-mir** (decided over `rustc`'s typed MIR), or **heuristic** (advisory
warnings that never block CI).

## Commands

```console
cargo tauten check       # Run all Lean-proved + MIR/HIR checks (effects, protocol, startup, persisted, modules, deps, structure)
cargo tauten init        # Infer workspace effects and generate starter tauten.v2.toml (--write, --agent-guide)
cargo tauten advise      # Non-blocking 3-phase "Road to Valhalla" MIR opportunity radar (--markdown, --json, --top)
cargo tauten proofs      # Run proofs/gate.sh (or `proofs extract [--check]` for Charon+Aeneas extraction)
cargo tauten split-lean  # Split single-file Aeneas Lean output into per-module files (--check, --narrow-imports)
cargo tauten audit       # Transitive unsafe & extern "C" reachability audit (TAU-U003)
cargo tauten effects     # Bottom-up MIR effect/capability propagation (--lock, --record)
cargo tauten startup     # Startup boundary & ambient authority report (--write-ratchet)
cargo tauten modules     # Intra-crate module dependency cycles & selective component boundaries
cargo tauten structure   # Compiler-native HIR/MIR complexity, SLOC, ADT surface & panic hotspots (--top, --write-ratchet)
cargo tauten persisted   # Transitive persisted ADT shape lock & TAU-P002 (--record, --write-ratchet)
cargo tauten emit-lean   # Emit idiomatic OCaml-style Lean 4 for pure Rust & contracts (<1s, --predicates-only)
cargo tauten extract     # Emit compiler-resolved .facts.json Fact Graphs
```

## Workspace layout

| Crate / Package | Role |
|---|---|
| `crates/tauten-analyzer-kernel` | Lean-proved `no_std` fixed-point effect propagation, budget checking, component/external dependency policy & unified shrink-only ratchet kernel |
| `crates/tauten-pool-kernel` | Lean-proved `no_std` generational slot/handle kernel (non-wrapping `u64` retirement, disjoint `valid_pair`) |
| `crates/tauten-facts` | Zero-`rustc_private` serde Fact Graph schema (`.facts.json`, v4: definitions and references joined by `DefPathHash`) |
| `crates/tauten-analyzer` | Sovel MIR/HIR analyzer (`TAU-E001..E003`, `TAU-R006`, `TAU-A020`, `TAU-A008`, `TAU-U003..U004`, `TAU-S050..S051`, `TAU-P001..P002`, `TAU-M001..M005`, `TAU-C001..C004`) + `advise` radar |
| `crates/tauten-driver` | `tauten-driver` (`rustc_driver` MIR extractor + `pure_lean` emitter), compiled Rust `split_lean`, and `cargo-tauten` / `tauten-v2` CLI |
| `crates/tauten-macros` | Sovel-DSL `#[refined(expr[, serde])]`, static-only `#[requires]`/`#[ensures]`, `#[derive(Marked)]`, `#[derive(Conform)]` |
| `crates/tauten` | Narrow unforgeable capabilities (`cap`, `#![forbid(unsafe_code)]`), Lean-proved `Pool<T>`, `Brand<'id>`, `Stamped`/`StateCell`, `Machine`/`Conform`, `durable`, `testing` |
| `crates/xtask` | Compiled Rust gate & repo checks (zero Python scripts) |
| `lean/tauten-machine` | Standalone Lean 4 Lake package (`TautenMachine.{Machine,Assumption,Alloc,Total,Calibrate}`) |
| `proofs/` | Charon/Aeneas extractions, Lean 4 proofs (22 theorems, standard 3 axioms only), and offline `proofs/gate.sh` |

## Proofs & verification

```console
cargo +nightly-2026-09-17 run -p xtask -- gate
proofs/gate.sh
```

- **22 Lean 4 theorems** across `tauten-analyzer-kernel` (17) and
  `tauten-pool-kernel` (5), using only `[propext, Classical.choice, Quot.sound]`.
- **19/19 kernel claims** calibrated in a single Lean session via
  `TautenMachine.Calibrate` (`0` failures, offline end-to-end).
- **First-principles model & roadmap (`v2.12 / v3.0` drafts):**
  [docs/model/the-model.md](docs/model/the-model.md) ($\mathcal{M}_{\text{tauten}}$),
  [docs/model/alloy-rust-sync.md](docs/model/alloy-rust-sync.md),
  [models/relational/TautenVerifier.als](models/relational/TautenVerifier.als) (Alloy 6.2.0, `13/13` verified),
  and [docs/basis/tasks.toml](docs/basis/tasks.toml) (`TB01–TB20` completeness basis).
- **World-modeling method (draft):**
  [docs/method/world-model-objectives.md](docs/method/world-model-objectives.md).
- See [docs/ADOPTING-2.0.md](docs/ADOPTING-2.0.md), [docs/RULES.md](docs/RULES.md),
  [proofs/TRUST.md](proofs/TRUST.md),
  [docs/MIGRATING-2.0.md](docs/MIGRATING-2.0.md),
  [docs/ROADMAP.md](docs/ROADMAP.md), and
  [docs/v2/pure-lean-benchmark.md](docs/v2/pure-lean-benchmark.md).

## License

Dual-licensed under MIT OR Apache-2.0.
