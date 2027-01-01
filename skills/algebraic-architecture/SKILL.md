---
name: algebraic-architecture
description: >-
  Architect Rust workspaces with Ring 0..N pure-core/port/adapter separation,
  Tauten v2.11 zero-ratchet MIR/HIR enforcement, non-overlapping verification
  boundaries (Alloy 6 relational adversary models, TLA+/TLC, Lean 4 via
  Charon/Aeneas or native differential oracles, surgical Kani, libFuzzer,
  crash-exploring fakes), advisory SLOC scale bands, and zero-leftover epic
  decommissioning. Use when structuring crates, configuring tauten.v2.toml,
  writing kernel code for proofs, or planning architectural migrations.
---

# Algebraic Architecture & Verification Boundaries

> **Warning: the Alloy calibration instructions in this skill are superseded.** That covers
> the "Alloy 6" entry in "Step 3: Assign Each Verification Tool One Exact Boundary", and in
> `references/verification-boundaries-and-aeneas.md` the "Pre-RFC & Trust-Boundary Design"
> row of the "Master Verification Boundary Matrix", with all `TAU-A105` probe and mutant
> wording. The Lean calibration rules are not affected.
> Models that passed these steps were found to restate their premises, and a probe that
> strips the facts is passed by a fact and an assert with the same body.
> Instead, measure every Alloy file with `tools/alloy-referee/referee.py` through its
> `alloy-capped` runner, report its flags as measured, and follow
> `docs/method/world-model-objectives.md` (draft). Both paths are in the tauten repository.
> An agent does not mark an RFC accepted, close an issue as not planned, or schedule a
> feature's removal.

Every decision is a pure function over data and is proved; every effect is a small
command interpreted over narrow ports or capabilities. Code moves inward to gain
guarantees, dependencies point strictly inward, and no verification tool overlaps
another tool's job.

## Step 1: Lay Down the Ring 0..N Architecture

Partition crates (and intra-crate components) into strict rings with **inward-only**
dependencies:

| Ring | Role | Effects (`tauten.v2.toml`) | Rules |
|---|---|---|---|
| **Ring 0 (`*-kernel`)** | Pure decisions, barrier calculi, integer geometry | `effects = []`, `external_deps = []` | `no_std`, `#![forbid(unsafe_code)]`, zero deps, zero floats/panics/indexing; proved in Lean 4. |
| **Ring 1 (`*-manifest`, `*-model`, `*-schema`)** | Typed AST, closed newtypes, codecs, lowering | `effects = []` | Private newtype fields (valid by construction); no capability/port parameters; `#[tauten::persisted]` on wire/disk roots. |
| **Ring 2 (`*-engine`, domain crates)** | Drivers, pure interpreters, port traits + in-memory fakes | `effects = []` | Never names `std::fs`/`net`/`process`/`env`/clock or any Ring 3 adapter. Pass only the narrow ports a function needs (`FsRead` for read-only commands). |
| **Ring 3 (`*-host`, `io/*`)** | Narrow OS capability adapters (`*at` FS, `rustls`, `flock`, `/dev/tty`, `execve`) | Narrow explicit set | Isolate pure value logic into a `host_pure` sub-component locked to `effects = []`. Only `main` / `#[tauten::startup]` mints authority. |
| **Ring 4 (`*-cli`, `*-view`)** | CLI args, rendering, diagnostic formatting, pure views | `effects = []` | Never names `*-host`; writes only to an injected `Output` or `CellGrid` and returns `Result<Outcome, Report>`. |
| **Edge (binary `main`)** | Thin wiring | Minimal startup set | Mints capabilities once in `#[tauten::startup]`, wires adapters into Ring 4, static `musl` target, rustls-only. |

**Stage-crate rule (pipelines like Tympan):** Peer stage crates (`source`, `text`, `layout`,
`export`) depend on `*-model` (and `*-kernel`), never on each other; only `*-engine` wires
stages together.

## Step 2: Lock Everything with Tauten v2.11 (Zero-Ratchet Discipline)

Use `tauten.v2.toml` (see starter blueprint and trigger table in
[tauten-v2-blueprint.md](./references/tauten-v2-blueprint.md)):

1. **Purity & DAG:** Lock Rings 0, 1, 2, 4, `host_pure`, and pure test crates to
   `effects = []`. Set explicit `allowed_deps`, closed `external_deps`, and
   `[modules] require_component_coverage = true`.
2. **Global bans:** `[dependencies_policy] deny = ["openssl", "openssl-sys", "native-tls"]`
   so static `musl` binaries never break.
3. **Startup authority:** `[startup] enabled = true`, `strict_ambient = true`,
   `deny_test_mocks_in_prod = true` (`TAU-S050`/`TAU-S051`). Mint narrow `tauten::cap::*`
   capabilities once in `#[tauten::startup]` and pass only the slice each adapter uses.
4. **Persisted schemas:** Mark every on-disk/wire root ADT with `#[tauten::persisted]`,
   enable `[persisted] require_boundary_annotations = true` (`TAU-P001`/`TAU-P002`), list
   third-party read-only wire structs in `exempt_types` with reasons, and refresh
   `tauten-persisted.lock` via `cargo tauten persisted --record`.
5. **Protocols & structure:** Enable `[protocol] deny_join_handle_drop = true`,
   `deny_extern_c_unwind = true`, `#[tauten::must_finish]` on linear handles (`TAU-R006`),
   `#[tauten::non_suspendable]` across `.await` (`TAU-A008`), and `[structure]` ceilings
   (`max_cognitive_complexity`, `max_nesting_depth`, `max_struct_fields`,
   `max_enum_variants`, `max_inherent_methods`, `deny_panics = true`,
   `deny_indexing = true`, `allow_expect = false`). Enable `overflow-checks = true` in the
   release profile.
6. **Advisory SLOC Scale Band Rule:** Frame total and per-crate SLOC figures in RFCs and
   architecture docs as **flexible architectural scale bands**—never hard CI walls that
   trip implementers or incentivize code golfing. Let Tauten's per-function
   `max_cognitive_complexity` and `max_nesting_depth` checks enforce genuine modularity.
7. **Zero-ratchet rule:** Never widen an effect budget, add a baseline/ratchet, use
   `#[allow]` (only `#[expect(lint, reason = "...")]`, never in Ring 0), or mark a helper
   `#[tauten::startup]` to silence `TAU-S050`. Split over-budget code in the same change.
8. **Prove the gate is live:** Maintain a separate non-workspace `tests/tauten-planted/`
   fixture planting one violation per load-bearing rule (`TAU-E001`, `TAU-M002`, `TAU-M004`,
   `TAU-M005`, `TAU-A020`, `TAU-U003`) and assert `cargo-tauten check` reports them exactly.

## Step 3: Assign Each Verification Tool One Exact Boundary

Never duplicate proofs across competing provers or build unverified hand-mirrored shadow
models. See the full matrix and Charon/Aeneas rules in
[verification-boundaries-and-aeneas.md](./references/verification-boundaries-and-aeneas.md):

- **Alloy 6 (`models/relational/*.als` + `models/relational/mutants/*.als`):** Bounded
  multi-step relational & adversary design/trust-boundary counterexample hunting **before and
  alongside code** (2-PR trust-root takeovers, key-rotation epoch history, paired-node
  rewinds, tree-context ancestor escapes). Run headlessly via
  `alloy exec -f -o /tmp/alloy-out models/relational/<name>.als`; every model must pass
  both **`TAU-A105` calibration laws**: (1) **Non-Tautology Probe** (deleting `fact Traces` /
  domain axioms flips 100% of `check <Inv>` from `UNSAT` to `SAT`) and (2) **True Single-Line
  Perturbation Mutants** (`models/relational/mutants/*.als` running the **exact byte-identical
  `assert <Inv>`** with `expect 1` against one dropped/weakened guard—never fake inline
  `Mutant_*` predicates).
- **TLA+ / TLC (`models/protocols/*.tla`):** Strictly for OS concurrency, crash
  interleavings, locks (`flock` inheritance across `exec`), timers, and liveness. Every
  property must have a failing mutant in `models/mutants/*.cfg`. Retire a TLA+ model once
  Lean proves its single-writer safety half.
- **Lean 4 (sole deductive prover for unbounded Ring 0 algebraic & functional laws):**
  - *Default:* Extract shipped `no_std` Rust with `cargo tauten proofs extract` (Charon +
    Aeneas) and prove theorems directly over `proofs/Extracted/` (`gripsack`, `strop`,
    `tympan`, `writfold`).
  - *Pragmatic alternative (Collet):* For layout/drawing/parser calculi where Aeneas monadic
    slice-loop WP boilerplate would exceed ~1,000 SLOC of plumbing, write pure Lean 4 laws,
    compile them to a native oracle (`*-calc`), and lock Rust 1:1 with `proptest`
    differential tests.
  - *Non-negotiable axiom & calibration rules:* Only `{propext, Classical.choice, Quot.sound}`
    (zero `sorry`, `native_decide`, `bv_decide`, `ofReduceBool`). Calibrate every claim
    in-Lean via `Tauten.Calibrate` (`failures = 0`). **Prove checkers, test tables.**
- **Surgical `#[cfg(kani)]` + `libFuzzer`:** Strictly for bit-precise Ring 1–3 parsers
  (`elf`, binary relocation, chunk/UTF-8 boundaries), Ring 1/2 $\to$ Ring 0 canonicalizers,
  capability `Name` checks, and `unsafe` FFI layouts (`ExecPayload`). Zero Cargo
  dependencies for Kani harnesses.
- **Tauten v2.11 (`tauten.v2.toml`):** Zero-ratchet MIR/HIR enforcement of effect budgets,
  ring DAGs, `#[tauten::startup]` authority, persisted schemas, linear `#[tauten::must_finish]`
  obligations, and per-function cognitive-complexity/nesting bounds.
- **Crash-exploring fakes & OS conformance:** Run one shared conformance suite against both
  `MemFs` (with exhaustive cut/power-loss injection) and `RealFs`.
- **Loom:** Do **not** add Loom unless production code contains lock-free `std::sync::atomic`
  CAS loops, multi-lock `Condvar` coordination, or custom `unsafe` interior-mutable
  concurrency primitives.

## Step 4: Survival Rule & Zero-Leftover Decommissioning

- **The Survival Rule:** An artifact stays in the repo only if it is (1) a machine-checked
  proof about shipped code, (2) a test guarding user-visible behavior, or (3) a
  counterexample finder that caught a real bug. No committed logs, stale evidence indexes,
  or re-pin receipts.
- **Evolve in place; delete in the same PR:** Never leave shims, aliases, `_v2` parallel
  modules, or "old way / new way" code behind. When a new abstraction lands, migrate every
  caller and delete the old code, error code/fixture, mutant, and spec sentences in the same
  change.
- **Close epics with a Narrative & Coherence Sweep:** Before tagging a milestone, grep for
  superseded terminology, dead diagnostic codes, orphaned specs, and stale `AGENTS.md`
  claims so the repo reads as one single coherent design.

## References

- [tauten-v2-blueprint.md](./references/tauten-v2-blueprint.md) — `tauten.v2.toml` starter, Tauten v2 Agent Trigger Table, and rule cheat sheet (`TAU-E001`..`TAU-U004`).
- [verification-boundaries-and-aeneas.md](./references/verification-boundaries-and-aeneas.md) — Rings 0–4 Verification Matrix, Charon/Aeneas Rust pitfalls table, and `Tauten.Calibrate` workflow.
