# Migrating from tauten 0.12 to 2.0

tauten 2.0 is a clean-slate architectural foundation replacing legacy `syn`
scanners, Clippy note-scraping, regex `ship`-reuse tracking, and the 18 GB
multi-toolchain monolith with a `rustc_driver` MIR/`TyCtxt` analyzer, two
Lean-proved `no_std` kernels (`tauten-analyzer-kernel`, `tauten-pool-kernel`),
an OCaml-like pure-Rust-to-Lean-4 emitter (`emit-lean`), and a clean Sovel-grade
runtime library.

> Adopters staying on 0.12.x can continue pinning tag `v0.12.0` or branch `v0.12`.

## What changed

1. **Compiler-resolved Fact Graph (`tauten-driver` + `tauten-analyzer`)**:
   - Replaces `syn` AST regexes and Clippy `disallowed-methods` scraping with
     MIR/`TyCtxt` extraction on Charon's pinned nightly (`nightly-2026-09-17`),
     using an isolated `target/tauten-v2` so your stable builds are untouched.
   - Zero `#[effects]` attribute boilerplate: effects (`fs.read`, `fs.write`,
     `net`, `clock`, `env`, `process`, `unsafe`, `ffi`) are inferred bottom-up
     across calls, closure/coroutine captures, and `dyn Trait` coercions by
     `tauten-analyzer-kernel`. Lean proves that no direct effect is lost and that
     the budget comparison is exact, not yet that effects reach every caller
     ([#300](https://github.com/tauten-dev/tauten/issues/300)).
   - Declarative `[components.*]` budgets in `tauten.v2.toml` match crates OR
     intra-crate module paths (`my_crate::storage::**`), replacing rigid
     crate-only `kernel/core/edge` tiers.
2. **New Sovel MIR checks**:
   - `TAU-R006`: `#[must_finish]` linear completion on normal and `?` paths.
   - `TAU-A020`: silently dropped `JoinHandle` / `smol::Task`.
   - `TAU-A008`: lock guards (`MutexGuard`, `RwLock*Guard`, `Ref*`,
     `#[non_suspendable]`) held across `.await`.
   - `TAU-U003` + `cargo tauten audit`: `extern "C"` unwind check and exact
     transitive `unsafe`/FFI reachability report.
   - `TAU-S050` / `TAU-S051`: `#[tauten::startup]` boundary and anti-forging
     ban on test/mock constructors in production.
   - `TAU-P001`: transitive `tauten-persisted.lock` following nested local ADTs
     and reporting external/generic types honestly as unfollowed.
   - `TAU-M001`–`TAU-M003`: intra-crate module dependency cycles (Tarjan SCC
     with breaking edges), Lean-proved component boundaries, and shrink-only
     violation ratchets.
3. **Clean `tauten` runtime crate + `tauten-macros`**:
   - Narrow unforgeable capabilities (`tauten::cap::{ReadDir, WriteDir, HttpEndpoint, WallClock, MonotonicClock, Subprocess}`) with `RedirectPolicy` same-origin enforcement and `#[cfg(any(test, feature = "test-support"))]` test fakes.
   - `#[tauten::refined(value >= 1 && value <= 100, serde)]` decidable Sovel DSL
     with `const fn lit<const V>()`, validating Serde `Deserialize`, and
     `PREDICATE_LEAN`.
   - Static-only `#[requires]` / `#[ensures]` decoupled from `Result<T, E>` (no
     `ContractViolation`, no IIFE closure wrapper — works on `async fn`,
     `const fn`, and `impl Trait`).
   - Generational `tauten::pool::Pool<T>` over a Lean-proved slot kernel
     (`edit_pair`, non-wrapping `u64` slot retirement), zero-cost `tauten::brand::Brand<'id>`,
     `#[derive(Marked)]` + `StateCell`/`Stamped` (replacing unsound
     `Evidence::redeem()`), `#[derive(Conform)]` world-logged machine driver
     conformance, and `tauten::durable` (`PublishStorage`, `FakeFs`,
     `SharedManualClock`).
4. **Dual Lean 4 extraction**:
   - `cargo tauten emit-lean`: `<1s` OCaml-style pure-Rust -> bare Lean 4
     emitter for `#[tauten::pure]` value-oriented domain & state-machine crates.
     It is outside tauten's proofs ([proofs/TRUST.md](../proofs/TRUST.md)).
   - Charon + Aeneas + `TautenMachine.Calibrate`: ~15–20s offline proof gate for
     imperative `no_std` kernels (`proofs/gate.sh`).
5. **No Python in the gate**: the 0.x Python scripts under `scripts/` and
   `proofs/` are deleted and replaced by compiled Rust `crates/xtask`.
