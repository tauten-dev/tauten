# tauten 2.0

**Compiler-resolved architecture enforcement and Lean 4 proofs for Rust.**

tauten 2.0 combines a `rustc_driver` MIR/`TyCtxt` analyzer (reusing Charon's
pinned nightly in an isolated target directory), Lean-proved `no_std` decision
kernels (`tauten-analyzer-kernel` and `tauten-pool-kernel`), an OCaml-like
pure-Rust-to-Lean-4 emitter (`cargo tauten emit-lean`), and a clean Sovel-grade
runtime library (`tauten` + `tauten-macros`).

Every verdict carries a label: **proved-under-assumptions** (decided by
the Lean-proved kernel over MIR facts; see [proofs/TRUST.md](proofs/TRUST.md)),
**compiler-mir** (decided by ordinary Rust code over compiler facts, with tests
as the evidence), or **heuristic** (advisory warnings that never block CI).
[docs/RULES.md](docs/RULES.md) says for each rule what is proved and what is
tested; some rules have no end-to-end test.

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

`check` fails, rather than passing, when it has not seen the whole workspace or has
no configuration ([what it refuses](docs/RULES.md#when-there-is-no-verdict)).

## Workspace layout

| Crate / Package | Role |
|---|---|
| `crates/tauten-analyzer-kernel` | `no_std` decision kernel: effect propagation, budget checking, component/external dependency policy & unified shrink-only ratchet. Lean proves each decision exactly, except that for propagation it proves only that the result has the input's length and keeps every direct effect, not that effects reach every caller ([#300](https://github.com/tauten-dev/tauten/issues/300)) |
| `crates/tauten-pool-kernel` | Lean-proved `no_std` generational slot/handle kernel (non-wrapping `u64` retirement, disjoint `valid_pair`) |
| `crates/tauten-facts` | Zero-`rustc_private` serde Fact Graph schema (`.facts.json`, v4: definitions and references joined by `DefPathHash`) |
| `crates/tauten-analyzer` | Sovel MIR/HIR analyzer (`TAU-E001..E003`, `TAU-R006`, `TAU-A020`, `TAU-A008`, `TAU-U003..U004`, `TAU-S050..S051`, `TAU-P001..P002`, `TAU-M001..M005`, `TAU-C001..C004`) + `advise` radar |
| `crates/tauten-driver` | `tauten-driver` (`rustc_driver` MIR extractor + `pure_lean` emitter), compiled Rust `split_lean`, and `cargo-tauten` / `tauten-v2` CLI |
| `crates/tauten-macros` | Sovel-DSL `#[refined(expr[, serde])]`, static-only `#[requires]`/`#[ensures]`, `#[derive(Marked)]`, `#[derive(Conform)]` |
| `crates/tauten` | Narrow unforgeable capabilities (`cap`, `#![forbid(unsafe_code)]`), `Pool<T>` over the Lean-proved slot kernel, `Brand<'id>`, `Stamped`/`StateCell`, `Machine`/`Conform`, `durable`, `testing` |
| `crates/xtask` | Compiled Rust gate & repo checks (no Python under `scripts/` or wherever a verdict of `check` is decided; it is allowed under `tools/` for measurement that is never labelled proved, with its tests in CI, as for the Alloy referee. `docs/basis/check_basis.py` and the measurement scripts under `docs/` are Python too and not part of the gate) |
| `lean/tauten-machine` | Standalone Lean 4 Lake package (`TautenMachine.{Machine,Assumption,Alloc,Total,Calibrate}`) |
| `proofs/` | Charon/Aeneas extractions, Lean 4 proofs (30 theorems, standard 3 axioms only), and offline `proofs/gate.sh` |

## Proofs & verification

```console
cargo +nightly-2026-09-17 run -p xtask -- gate
proofs/gate.sh
```

- **30 Lean 4 theorems** across `tauten-analyzer-kernel` (17) and
  `tauten-pool-kernel` (13), using only `[propext, Classical.choice, Quot.sound]`.
- **21/21 kernel claims** calibrated in a single Lean session via
  `TautenMachine.Calibrate`: each theorem fails for at least one generated
  change to its function. That shows the theorem depends on the function, not
  that it says enough ([#301](https://github.com/tauten-dev/tauten/issues/301)).
- **Earlier model documents, not evidence:**
  [docs/model/the-model.md](docs/model/the-model.md),
  [docs/model/alloy-rust-sync.md](docs/model/alloy-rust-sync.md),
  [models/relational/TautenVerifier.als](models/relational/TautenVerifier.als)
  and [docs/basis/tasks.toml](docs/basis/tasks.toml). No gate runs the model or
  its checks; they are kept for reference until the model is rebuilt.
- **Starting a project, a tool or a new verb:**
  [the six-step flow](skills/project-flow/references/flow.md); all method documents are listed in
  [docs/method/](docs/method/README.md).
- See [docs/ADOPTING-2.0.md](docs/ADOPTING-2.0.md), [docs/RULES.md](docs/RULES.md),
  [proofs/TRUST.md](proofs/TRUST.md),
  [docs/MIGRATING-2.0.md](docs/MIGRATING-2.0.md),
  [docs/ROADMAP.md](docs/ROADMAP.md), and
  [docs/v2/pure-lean-benchmark.md](docs/v2/pure-lean-benchmark.md).

## License

Dual-licensed under MIT OR Apache-2.0.
