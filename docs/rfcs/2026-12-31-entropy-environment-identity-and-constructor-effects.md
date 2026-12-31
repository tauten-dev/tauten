---
rfc: "2026-12-31-entropy-environment-identity-and-constructor-effects"
title: "Pure capability constructor effects, startup-minted Entropy, and Environment/Identity capabilities"
status: accepted
implementation: complete
authors:
  - owner
  - neon
  - carbon
created: 2026-12-31
updated: 2026-12-31
issue: "https://github.com/tauten-dev/tauten/issues/259"
milestone: "2.6.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Pure constructor effects, `Entropy`, `Environment`, and `Identity` (`2.6.0`)

## Summary

Following Carbon triage of `#259`–`#264`, milestone `2.6.0` ships the three
urgent, non-kernel-breaking host capability and effect fixes (`#264`, `#259`,
`#260`) so Gripsack (`gripsack#910`), Strop, and Writfold can adopt `2.6.0`
immediately and delete local host capability shims:

1. **Separate capability minting from capability usage in `TAU-E001` (`#264`):**
   - Pure zero-syscall constructors (`Subprocess::{any, allow}`,
     `WallClock::system`, `MonotonicClock::system`, `HttpEndpoint::new`,
     `Entropy::system`, `Identity::system`) and pure in-memory accessors
     (`Subprocess::is_allowed`, `ReadDir::root`, `WriteDir::root`,
     `WriteDir::as_read_dir`, `StagedWrite::target`, `ReadStream::label`,
     `HttpEndpoint::{origin, redirect_policy}`, `Environment::{var, var_str, iter, len, is_empty}`)
     carry `0` effect in `TAU-E001`.
   - `TAU-S050` continues to forbid calling any capability minter outside
     `#[tauten::startup]`.
   - Syscall-performing constructors (`ReadDir::open`, `WriteDir::open`,
     `WriteDir::open_existing`, `ReadStream::{open, stdin, open_or_stdin}`,
     `Environment::snapshot`) and all capability usage methods retain their
     OS effect bits, and `classify_capability_adt` preserves Sovel A55/A68
     closure-capture enforcement (except immutable `Environment`, which returns
     `0` so pure components can capture `&Environment` in closures).
2. **Startup-minted kernel randomness `tauten::cap::Entropy` (`#259`):**
   - Backed by `getrandom = { version = "0.4", features = ["std"] }` (keeping
     `#![forbid(unsafe_code)]` on `crates/tauten`, static-musl native, retrying
     `EINTR` and short reads).
   - `Copy + Clone + Send + Sync + Debug`, `const fn system() -> Self`,
     `fill(&self, &mut [u8]) -> Result<(), CapError>`, `u64(&self) -> Result<u64, CapError>`.
   - Test support (`#[cfg(any(test, feature = "test-support"))]`, banned in prod
     by `TAU-S051`): `Entropy::seeded(seed: u64) -> Self` (same type in prod
     and tests) plus `cap::testing::DeterministicEntropy` (zero-heap SplitMix64).
   - Effect class: `EFF_ENV` (consistent with `rustix::rand`).
   - Ambient & effects tables extended to cover `getrandom::*` (excluding
     `Error`), `rand::{rng, thread_rng, random*, fill}`, `OsRng`/`ThreadRng`,
     and `SeedableRng::{from_os_rng, try_from_os_rng, from_entropy}` while
     keeping deterministic seeded PRNGs pure.
3. **Startup-minted `tauten::cap::Environment` and `tauten::cap::Identity` (`#260`):**
   - `Environment`: `Clone + Send + Sync + PartialEq + Eq`, backed by
     deduplicated, sorted `Arc<[(OsString, OsString)]>` (non-UTF-8 safe),
     redacted `Debug` (prints variable names only, never values),
     `snapshot()`, `var(&self, impl AsRef<OsStr>) -> Option<&OsStr>`,
     `var_str(&self, impl AsRef<OsStr>) -> Option<&str>`, `iter()`, `len()`,
     `is_empty()`, and `Environment::from_pairs(...)` under `test`/`test-support`
     (banned in prod by `TAU-S051`).
   - `Identity`: `Copy + Clone + Send + Sync + Debug`, `const fn system() -> Self`,
     `pid(&self) -> u32`, and on Unix (`rustix` `process` feature only,
     zero-`unsafe`): `parent_pid`, `uid`, `effective_uid`, `gid`,
     `effective_gid` (each querying the OS anew), plus `Identity::fake_unix(...)`
     under `test`/`test-support` (banned in prod by `TAU-S051`).

## Proof Obligations

- `tauten-analyzer-kernel` (`16/16` calibrated claims in `proofs/V2Proofs/Analyzer.lean`)
  is unchanged; existing proofs remain fresh with `[propext, Classical.choice, Quot.sound]`.
- `#264`, `#259`, and `#260` are verified by unit tests in `crates/tauten`,
  `crates/tauten-analyzer`, and end-to-end MIR tests in `crates/tauten-driver`.

## Decision Log

- **2026-12-31 (accepted under owner delegation):** Groomed via Carbon triage;
  `#264`, `#259`, `#260` curated into `2.6.0`; `#262` and `#263` into `2.7.0`
  (proofs-first); `#261` into `2.8.0` (dedicated RFC first).
