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
   from rustc's typed MIR.
2. **Effect catalog and configuration mapping (`tauten-analyzer`)**: assumed to
   map stdlib/capability canonical `DefPath`s and `[components.*]` patterns to
   the integer indices and bitmasks passed to `tauten-analyzer-kernel`.
3. **External crates & FFI**: calls into unanalyzed external/FFI code whose
   effects are not in the catalog are reported honestly as unmodeled /
   `extern "C"` rather than claimed pure.
4. **Charon, Aeneas, Lean 4 kernel, and rustc**: standard formal-methods TCB.
