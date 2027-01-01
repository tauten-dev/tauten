# Trust Boundary for tauten v2 Proofs

Every proof in `v2/proofs/` is checked by Lean 4.35.0 over the Charon + Aeneas
extraction of pure `no_std` Rust kernel crates in `v2/crates/`, using only
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound` —
never `sorry`, `bv_decide`, `native_decide`, or `ofReduceBool`), and calibrated
in-session via `TautenMachine.Calibrate` (`lean/tauten-machine`).

## What is proved

* **`tauten-analyzer-kernel`** (`V2Proofs/Analyzer.lean`, `#212`):
  * `mask_at_spec`: OOB-safe bitmask indexing.
  * `apply_edge_spec`: length preservation, bitwise monotonicity, edge closure.
  * `propagate_pass_spec`: length preservation, monotonicity, and fixed-point
    edge closure over every in-bounds edge when a pass returns `false`.
  * `copy_masks_spec`, `propagate_spec`, `propagate_total`: termination,
    panic-freedom, length preservation, and preservation of all direct effect
    bits across arbitrary cyclic call/capture graphs.
  * `forbidden_bits_spec`, `forbidden_bits_zero_iff`, `violations_spec`,
    `budget_clean_iff`: exact soundness and completeness of component effect
    budget checking.
  * `dep_allowed_iff`: exact soundness and completeness of cross-component
    dependency checking.
  * `ratchet_check_spec`, `ratchet_ok_iff`, `ratchet_admit_iff` (`#242`):
    exact soundness, completeness, zero-slack monotonic shrinking (catching
    dead `<= limit` baseline entries), and no-growth guarantee for unified
    shrink-only ratchets across `modules`, `structure`, `startup`, and
    `persisted`.
* **`tauten-pool-kernel`** (`V2Proofs/Pool.lean`, `#216`, Sovel `A05`/`A06`/`A07`):
  * `find_free_spec`: never returns an `Occupied` or `Retired` slot.
  * `is_live_iff`: exact characterization of live generational handles.
  * `alloc_slot_spec`: allocates without reusing `Retired` slots and leaves
    unrelated slots untouched.
  * `free_slot_spec`: invalidates freed handle, advances generation strictly by
    `+1` without wrapping below `u64::MAX`, and permanently retires the slot at
    `u64::MAX` (`A06`).
  * `valid_pair_iff`: exact disjointness and liveness precondition for
    `Pool::edit_pair(a, b)` (`A05`).

## What is trusted (NOT proved in Lean)

End-to-end verdicts produced by `tauten-v2` are **proved under assumptions**
whose trusted computing base is:

1. **`tauten-driver` (`rustc_driver` MIR/`TyCtxt` extractor)**: assumed to
   accurately extract call edges, closure/coroutine captures, `dyn Trait`
   coercions, `unsafe` sites, `Drop` sites, and coroutine `.await`-live types
   from rustc's typed MIR. Calls and types are joined to their definitions by
   rustc's `DefPathHash`, assumed free of collisions; a reference into the
   workspace that does not resolve is an error (`TAU-I001`). Not followed:
   methods chosen by the caller's caller, through a type parameter or a trait
   object, and functions passed by name (pinned by
   `gap_callees_bound_by_the_callers_caller_are_not_followed` in
   `tauten-driver/tests/cross_crate_identity.rs`).
2. **Effect catalog and configuration mapping (`tauten-analyzer`)**: assumed to
   map stdlib/capability canonical `DefPath`s and `[components.*]` patterns to
   the integer indices and bitmasks passed to `tauten-analyzer-kernel`.
3. **External crates & FFI**: calls into unanalyzed external/FFI code whose
   effects are not in the catalog are reported honestly as unmodeled /
   `extern "C"` rather than claimed pure.
4. **Charon, Aeneas, Lean 4 kernel, and rustc**: standard formal-methods TCB.

## Wiring Audit (`#133`)

For every Lean-proved v2 kernel decision, the table below traces the CLI/API
entry point, the shell input projection, the proved kernel call, and the exact
test that fails under a shell miswire (dropped input, swapped arguments, or
ignored verdict):

| Proved kernel decision | Entry point | Input projection (shell) | Proved claim | Miswire-catching tests |
|---|---|---|---|---|
| Effect/capability propagation & budget (`TAU-E001`) | `tauten-v2 check` / `effects` (`tauten_analyzer::effects::analyze_effects`) | `tauten-driver` MIR `calls`, `captures`, `dyn_coercions`, `unsafe_sites` -> `(direct, edges, budgets)` | `propagate_spec`, `propagate_pass_spec`, `violations_spec`, `budget_clean_iff` | `tauten-driver/tests/sovel_checks.rs`, `tauten-analyzer/tests/wiring_miswires.rs` |
| Cross-component dependency check (`TAU-M002`) | `tauten-v2 check` / `modules` (`tauten_analyzer::modules::analyze_modules`) | `tauten-driver` MIR `calls` + `AdtFacts` field types -> `(from_comp, to_comp, DepRule)` | `dep_allowed_iff` | `tauten-driver/tests/sovel_checks.rs`, `tauten-analyzer/tests/wiring_miswires.rs` |
| Unified shrink-only ratchet admission (`TAU-M002`, `TAU-C001..C004`, `TAU-U004`, `TAU-S050`, `TAU-P002`) | `tauten-v2 check` / `{modules,structure,startup,persisted}` | Observed counts + `[*.ratchet_file]` TOML baselines -> `(actual, limit, recorded)` | `ratchet_check_spec`, `ratchet_ok_iff`, `ratchet_admit_iff` | `tauten-analyzer/tests/wiring_miswires.rs` (`ratchet_check_wiring_catches_dead_zero_entries_and_growth`) |
| Generational `Pool<T>` lifecycle & `edit_pair` | `tauten::pool::Pool::{insert, get, get_mut, remove, edit_pair}` | `Pool.meta: Vec<SlotMeta>` + `Handle.raw: RawHandle` | `alloc_slot_spec`, `free_slot_spec`, `is_live_iff`, `valid_pair_iff` | `tauten/src/pool.rs` unit tests, `tauten-pool-kernel` unit tests |
| State machine driver conformance (`#[derive(Conform)]`) | `tauten::machine::verify_driver_conformance` | `WorldDriver::drain_world_log` (world-owned log, never driver-reported) | Model invariants + world-log equality | `tauten/tests/conform_and_laws.rs` (`HonestDriver` vs `LyingDriver`), `tauten/src/durable.rs` (3 planted faults) |

**Planted-miswire audit summary:**
- Dropped edge / capture input -> caught by `wiring_miswires.rs` & `sovel_checks.rs` (`sneaky_closure_leak`).
- Swapped `(from, to)` propagation edge -> caught by `wiring_miswires.rs` & `sovel_checks.rs`.
- Ignored `budget_clean` / `dep_allowed` verdict -> caught by `wiring_miswires.rs` & `sovel_checks.rs`.
- Lying driver omitting a `Machine` command while returning `Ok` -> caught by `conform_and_laws.rs` (`LyingDriver`) and `durable.rs` (`publish-before-sync`, `missing-dir-sync`, `failure-reported-as-success`).
- Zero `"none"` entries remain in the v2 wiring table.

