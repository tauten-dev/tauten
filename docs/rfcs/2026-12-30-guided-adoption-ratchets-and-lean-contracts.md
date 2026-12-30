---
rfc: "2026-12-30-guided-adoption-ratchets-and-lean-contracts"
title: "Guided adoption without friction: proved shrink-only ratchets, MIR boundary nudges, Lean contract emission, and cargo tauten advise"
status: accepted
implementation: complete
authors:
  - owner
  - carbon
  - neon
created: 2026-12-30
updated: 2026-12-30
issue: "https://github.com/tauten-dev/tauten/issues/242"
milestone: "2.2.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Guided adoption without friction: proved shrink-only ratchets, MIR boundary nudges, Lean contract emission, and `cargo tauten advise`

## Summary

Tauten 2.1.0 enforces architectural boundaries, effects, protocols, persisted
locks, and structural budgets automatically inside the edit-compile loop
(`cargo tauten check`), but the user-space library (`crates/tauten` +
`crates/tauten-macros`) remains opt-in. As a result, agents default to plain
stdlib Rust (`std::fs`, unmarked serde structs, raw primitive config fields)
until manually audited.

Grounded in a Carbon architectural critique and empirical falsification across
all 7 active v2.1.0 adopter workspaces (`cadence`, `collet`, `frisket`,
`gripsack`, `strop`, `tympan`, `writfold`), this RFC closes the adoption loop
without introducing false-positive or ceremony friction:

1. **Lean-proved unified shrink-only ratchet (`#242`)**: centralize all
   ratchet decisions (`modules`, `structure`, `startup`, `persisted`) in
   `tauten-analyzer-kernel::ratchet_check` + `ratchet_ok` (`16/16` calibrated
   Lean claims), fixing a dead `= 0` ratchet entry bug in `modules.rs` and
   `structure.rs`.
2. **Per-component & ratcheted `strict_ambient` (`#243`)**: make `tauten::cap`
   the default path of least resistance for new code without big-bang rewrites,
   extend ambient detection to `tokio::{fs,net,process}`, and fix the
   `core::net`/`std::net::{IpAddr,SocketAddr*}` pure-type false positive.
3. **MIR serialization boundary omission check (`TAU-P002`) + `Diagnostic.help` (`#244`)**:
   extract `SerdeBoundaryFact` via instantiated `TyCtxt` trait predicates in
   `tauten-facts` v3 (catching both direct serde calls and generic wrappers),
   add opt-in ratcheted `TAU-P002`, and attach context-specific 1-line `help:`
   hints pointing to exact `tauten` primitives on existing diagnostics.
4. **Bucket C (`#[requires]`/`#[ensures]`) & `emit-lean` upgrades (`#245`, `#241`)**:
   fix the silent early-`return` postcondition bypass in `#[tauten::ensures]`,
   preserve `refined`/`requires`/`ensures` markers, unpoison contracted pure
   functions in `emit-lean`, emit Lean 4 `*_requires`/`*_ensures` predicates
   (`--predicates-only`), skip Serde derive `__Visitor`/`__Field` collisions,
   and fix Lean keyword (`at`, etc.) and `\u{..}` string escaping (`#241`).
5. **Non-blocking MIR opportunity radar (`cargo tauten advise`) & `init --agent-guide` (`#246`)**:
   provide a 3-phase "Road to Valhalla" burn-down report (`--markdown` /
   `--json`, always exit `0`) using high-precision MIR co-signals, plus a
   compact 1-page trigger table emitted by `cargo tauten init --agent-guide`.

## Proof Obligations First

1. **Kernel functions (`crates/tauten-analyzer-kernel/src/lib.rs`):**
   - `pub enum RatchetVerdict { Clean, Ratcheted, ExceededLimit, Regressed, StaleBaseline }`
   - `pub const fn ratchet_check(actual: u32, limit: u32, recorded: Option<u32>) -> RatchetVerdict`
     - `recorded == None`: `actual <= limit => Clean`, else `ExceededLimit`.
     - `recorded == Some(rec)`: `rec <= limit || actual < rec => StaleBaseline`,
       `actual > rec => Regressed`, else `Ratcheted`.
   - `pub const fn ratchet_ok(v: RatchetVerdict) -> bool`
     - `true` iff `Clean` or `Ratcheted`.
2. **Lean 4 theorems (`proofs/V2Proofs/Analyzer.lean`, standard 3 axioms only):**
   - `ratchet_check_spec`: total, panic-free exact characterization of all 5
     `RatchetVerdict` outcomes.
   - `ratchet_ok_iff`: `ratchet_ok (ratchet_check actual limit recorded) = true ↔ (recorded = none ∧ actual ≤ limit) ∨ (∃ rec, recorded = some rec ∧ limit < rec ∧ actual = rec)` (proving both no silent growth and strict zero-slack monotonic shrink).
3. **In-Lean calibration (`proofs/Audit.lean`):**
   - Register `ratchet-check` and `ratchet-ok` in `v2Specs` (total `16/16`
     calibrated claims, `CALIBRATE_SUMMARY ... failures=0`).
4. **Wiring & trusted shell (`proofs/TRUST.md`, `wiring_miswires.rs`):**
   - Shell extraction (`tauten-driver`), TOML loading, and `advise` heuristics
     stay honestly labelled `compiler-mir` or `heuristic` and are covered by
     unit, integration, and planted-miswire tests.

## Design

### 1. Per-Component & Ratcheted `strict_ambient` (`#243`)
- `[components.<name>]` gains `strict_ambient: Option<bool>` overriding
  `[startup].strict_ambient`.
- `[startup]` gains `ratchet_file: Option<String>` (`tauten-startup-ratchet.toml`)
  mapping `item_def_path -> count: u32` judged by `ratchet_check(actual, 0, recorded)`.
- `cargo tauten startup [--write-ratchet [PATH]] [--json]` reports ambient
  sites and writes/tightens the shrink-only ratchet.
- `AMBIENT_PREFIXES` adds `tokio::fs::`, `tokio::net::`,
  `tokio::process::Command::new`.
- Pure value types (`core::net::*`, `std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6, AddrParseError}`) are excluded from
  both `effects.rs` (`EFF_NET`) and `startup.rs` (`AMBIENT_PREFIXES`).

### 2. MIR Serialization Boundary Check (`TAU-P002`) & `Diagnostic.help` (`#244`)
- `tauten-facts` `FORMAT_VERSION` bumps from `2` to `3`, adding
  `SerdeDirection { Serialize, Deserialize }` and
  `SerdeBoundaryFact { callee, direction, adt_paths, span }` on `ItemFacts`.
- `tauten-driver/src/extract.rs` inspects each non-macro-derived MIR
  `TerminatorKind::Call` (excluding calls inside `impl`s of
  `Serialize`/`Deserialize`/`Visitor`/`Encode`/`Decode`/`Message`),
  instantiates `tcx.predicates_of(callee_def_id).instantiate(tcx, args)` (plus
  1-hop supertraits), matches known serialization traits (`serde`, `bincode`,
  `rkyv`, `prost`), and records `type_ref(tcx, self_ty).adt_paths`.
- `[persisted]` gains:
  - `require_boundary_annotations: bool` (default `false`)
  - `warn_only: bool` (default `false`)
  - `exempt_types: Vec<String>` (audited path globs for intentional ephemeral
    or external protocol DTOs; no `#[tauten::ephemeral]` source bypass attr)
  - `ratchet_file: Option<String>` (`tauten-persisted-ratchet.toml`, judged by
    `ratchet_check(1, 0, recorded)`)
- `TAU-P002` skips every ADT already covered in
  `PersistedReport.lock.shapes[*].covered_adts`.
- `Diagnostic` gains `help: Option<String>` rendered as `help: ...`, with
  concrete `tauten` primitive guidance on `TAU-E001`, `TAU-S050`, `TAU-A008`,
  `TAU-R006`, `TAU-U004`, `TAU-C004`, and `TAU-P002`.

### 3. Bucket C (`#[requires]`/`#[ensures]`) & `emit-lean` (`#245`, `#241`)
- `#[tauten::ensures]` wraps `#orig_block` in `'__tauten_ensures: { ... }` and
  rewrites non-nested `return expr` to `break '__tauten_ensures expr` (never
  descending into inner `fn`/closures/`async` blocks), closing the early-return
  postcondition bypass while preserving `async fn`, `const fn`, `impl Trait`,
  and `?`.
- `#[refined]`, `#[requires]`, and `#[ensures]` emit `doc(alias = "tauten::*")`
  markers and bind typed `__tauten_requires` / `__tauten_ensures` locals inside
  `cfg!(debug_assertions)` (unconditional in `const fn`).
- `pure_lean.rs`:
  - Strips contract check blocks and peels `'__tauten_ensures:` labeled blocks
    so contracted `#[tauten::pure]` functions emit cleanly.
  - Emits companion Lean 4 `*_requires` / `*_ensures : ... -> Bool` predicates
    even when the function body itself is imperative (if signature + predicate
    are pure).
  - Supports local pure helper calls with topological function ordering.
  - Skips automatically derived / macro-generated Serde `__Visitor`/`__Field`
    items, escapes `at` and other Lean 4 keywords, converts `\u{..}` escapes to
    `\uXXXX` (`#241`), and adds `--predicates-only`.

### 4. `cargo tauten advise` & `init --agent-guide` (`#246`)
- `cargo tauten advise [--markdown] [--json] [--top N] [--no-extract]` always
  exits `0` and emits a 3-phase "Road to Valhalla" report:
  - **Phase 1 — Boundary & Policy Locks (`compiler-mir`):** `ADV-POLICY`,
    `ADV-PERSISTED`.
  - **Phase 2 — Ratchet & Ambient I/O Burn-Down (`compiler-mir`):**
    `ADV-RATCHET`, `ADV-CAP`.
  - **Phase 3 — Domain Primitives & Lean Proofs (high-precision co-signals):**
    `ADV-MUST-FINISH`, `ADV-REFINED`, `ADV-STAMPED`, `ADV-POOL`,
    `ADV-PURE-LEAN`.
- `cargo tauten init --agent-guide` outputs a concise 1-page decision table
  mapping common Rust patterns to `tauten` primitives.

## Rejected Ideas (Recorded in `#30`)

- **Blocking `Result`-swallowing lint (`let _ = <Result>`, `.ok()`, `unwrap_or_default`):**
  Empirical 7-repo scan found 1,326 legitimate `.ok()` combinators and 347
  legitimate `let _ =` sites (`write!` to `String`, best-effort channel sends,
  cleanup). Combined with `TAU-U004`, banning them traps agents into ugly
  silent workarounds.
- **Blocking `>= 2 bool` params or `max_fn_params` on `pub fn`:**
  Hits 40+ Charon/Aeneas Lean-proved decision kernels in `writfold-core` where
  flat `bool` propositions are idiomatic; `max_fn_params` duplicates Clippy.
- **`#[tauten::ephemeral]` source bypass attribute for `TAU-P002`:**
  Zero-friction escape hatch for agents; exemptions belong in audited
  `tauten.v2.toml` `[persisted].exempt_types`.

## Decision Log

- **2026-12-30 (accepted under owner delegation):** Following the Carbon
  critique round and 7-repo empirical falsification, accepted under the owner's
  2026-12-30 directive to curate RFCs/issues/milestones and ship `v2.2.0`
  immediately, then file "Road to Valhalla" adopter trackers. Owner may amend
  or reverse any part.
