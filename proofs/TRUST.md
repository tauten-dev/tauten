# Trust Boundary for tauten v2 Proofs

Every proof in `proofs/V2Proofs/` is checked by Lean 4.35.0 over the Charon + Aeneas
extraction (`proofs/Extracted/`) of the two pure `no_std` Rust kernel crates,
`crates/tauten-analyzer-kernel` and `crates/tauten-pool-kernel`, using only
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
    bits across arbitrary cyclic call/capture graphs. **Not proved:** that the
    result of `propagate` is closed under the edges, that is, that a caller
    carries its callee's effects. `propagate_pass_spec` gives closure only for a
    single pass that returns `false`, and no theorem connects it to the loop
    ([#300](https://github.com/tauten-dev/tauten/issues/300)).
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
  * `id_in_list_iff`, `ext_dep_check_spec`, `ext_dep_permitted_iff` (`#262`):
    exact allow/deny decision for external packages, given their ids.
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
* **`tauten-pool-kernel`, handles** (`V2Proofs/Handle.lean`, `#339`):
  * `handle_verify_iff`, `handle_other_pool_refused`: a handle is accepted iff its pool
    identity is the expected one and it is live.
  * `handle_only_issuer`: so only the pool that issued a handle accepts it, **proved
    under the assumption** that pools which have issued a handle have distinct
    identities
    ([below](#what-the-library-assumes)).
* **`tauten-pool-kernel`, stamps** (`V2Proofs/Stamp.lean`, `#273`):
  * `stamp_verify_iff`, `stamp_other_cell_refused`, `stamp_stale_rev_refused`: a
    stamp is accepted iff its cell identity and its revision are both the expected
    ones.
  * `stamp_only_issuer`: so only the cell that issued a stamp accepts it, **proved
    under the assumption** that distinct cells have distinct identities.
  * `stamp_refused_after_change` (`#335`): a stamp issued before a change of its cell
    is refused after it at any two revisions, **proved under the assumption** that a
    cell also has another identity after each change.

  Both assumptions are about Rust code that is not extracted
  ([below](#what-the-library-assumes)).

## What is trusted (NOT proved in Lean)

End-to-end verdicts produced by `tauten-v2` are **proved under assumptions**
whose trusted computing base is:

1. **`tauten-driver` (`rustc_driver` MIR/`TyCtxt` extractor)**: assumed to
   accurately extract call edges, closure/coroutine captures, `dyn Trait`
   coercions, `unsafe` sites, `Drop` sites, indexing expressions, and coroutine `.await`-live types
   from rustc's typed MIR. Calls and types are joined to their definitions by
   rustc's `DefPathHash`, assumed free of collisions; a reference into the
   workspace that does not resolve is an error (`TAU-I001`).
   Async bodies are read after rustc's optimizations, which the driver sets to
   `mir-opt-level` 0, an unstable option. It is assumed that no pass left at that
   level removes code that a rule looks for.
   `the_profile_does_not_change_the_findings` in
   `crates/tauten-driver/tests/panic_lowerings.rs` compares the findings of `dev`,
   `--release` and three values of `opt-level`.
   What it does not see is listed [below](#what-the-analyzer-does-not-see).
2. **Effect catalog and configuration mapping (`tauten-analyzer`)**: assumed to
   map stdlib/capability canonical `DefPath`s and `[components.*]` patterns to
   the integer indices and bitmasks passed to `tauten-analyzer-kernel`. The
   catalog and the patterns match paths as text; the two ends of a call edge are
   matched by identity
   ([#298](https://github.com/tauten-dev/tauten/issues/298)).
3. **External crates & FFI**: calls into unanalyzed external code whose effects
   are not in the catalog count as having no effect. `cargo tauten effects` and
   the JSON report list those crates as unmodeled for components with
   `effects = []`, but `cargo tauten check` passes
   ([#276](https://github.com/tauten-dev/tauten/issues/276)).
4. **Charon, Aeneas, Lean 4 kernel, and rustc**: standard formal-methods TCB.
   This includes Aeneas's hand-written Lean models of the library functions the
   kernels call (`Vec::push`, slice access, `saturating_add`).
5. **From kernel result to exit code (`tauten-analyzer`, `tauten-driver`)**:
   ordinary Rust turns kernel results into diagnostics, and `cargo tauten check`
   exits on the number of error diagnostics. The proved `budget_clean` value is
   printed; it does not decide the exit code.

6. **Coverage (`tauten-analyzer::coverage`, `tauten-facts::load_run`)**: ordinary
   Rust decides that the facts describe the whole workspace, and refuses to give a
   verdict otherwise ([list](../docs/RULES.md#when-there-is-no-verdict),
   [#299](https://github.com/tauten-dev/tauten/issues/299)). It trusts
   `cargo metadata` for the members and their targets, and Cargo's messages for the
   compilations. It detects changes, by length and a 64-bit FNV-1a hash, in the files
   that the compiler read for a crate itself. This finds accidents and not forgery: whoever
   can write to the facts directory can write a passing verdict. For everything else it
   trusts Cargo's decision what to compile again.

### What the library assumes

`stamp_only_issuer` and `stamp_refused_after_change` are about four numbers given to
`stamp_verify`. The identities are an input, and that they are distinct is a
hypothesis. Charon and Aeneas do not extract `tauten::stamped::StateCell`, which
supplies them, so the following is tested and not proved:

| Assumption | Tests (`crates/tauten/src/stamped.rs`, `crates/tauten/tests/library_primitives.rs`) |
|---|---|
| Distinct cells have distinct identities. They come from one process-wide atomic counter of 64 bits. | `threads_that_make_cells_get_distinct_identities` (16 threads, 320 000 cells), `an_identity_is_64_bits_wide`, `a_clone_of_a_cell_is_another_cell`, `each_use_of_a_constant_cell_is_another_cell` |
| A cell keeps its identity from the first stamp until its next change, also if threads take the first stamp together. | `the_first_identity_a_cell_takes_stands`, `threads_that_stamp_a_new_cell_agree_on_its_identity`, `a_refused_stamp_leaves_the_others_valid` |
| It gives the identity up before each change, whatever the change does. | `a_stamp_is_refused_after_an_older_state_is_put_back`, `…_after_the_state_is_rebuilt_from_the_initial_revision`, `stamps_are_refused_after_two_cells_swap_their_states`, `a_stamp_is_refused_after_a_mutation_that_unwinds`, `a_commit_that_unwinds_cannot_be_replayed`, `a_change_at_the_last_revision_makes_stamps_stale` |
| `commit` passes the cell's own identity and revision, and those of the stamp. | `a_stamp_is_refused_by_another_cell_at_the_same_revision`, `derive_marked_and_state_cell_reject_stale_stamps` |

The tests sample; they do not show that no schedule of threads breaks the first two.
The first would stop being true after 2^64 identities. A change through a shared
reference (a `Cell`, a lock or an atomic inside the state) is not noticed.

`handle_only_issuer` has the same form, and `tauten::pool::Pool` is not extracted either:

| Assumption | Tests (`crates/tauten/src/pool.rs`, `crates/tauten/tests/issuers.rs`) |
|---|---|
| No two pools share an identity other than 0. Each takes one at its first insert, from a process-wide atomic counter of 64 bits of their own. A pool cannot be cloned. | `threads_that_make_pools_get_distinct_identities` (16 threads, 320 000 pools), `an_identity_is_64_bits_wide`, `each_use_of_a_constant_pool_is_another_pool`, the `compile_fail` example in `pool` |
| No handle has identity 0, which is that of every pool before its first insert. Only `insert` makes a handle. | `a_pool_without_identity_has_issued_no_handle` |
| A pool keeps its identity from the first handle on, and it moves with the entries. | `a_pool_keeps_its_identity_through_every_change`, `swapped_and_taken_pools_keep_their_handles` |
| `contains`, `get`, `get_mut`, `remove` and `edit_pair` pass the pool's own identity and slots, and the identity in the handle. | `a_handle_is_refused_by_another_pool`, `two_foreign_handles_are_refused_as_a_pair`, `a_handle_that_differs_in_one_bit_is_another`, `a_removed_entry_is_not_contained` |

The calibration of `stamp_verify` and `handle_verify` in `proofs/Audit.lean`, like that of every claim,
tries one change only: the body replaced by a panic. It shows that the theorems depend
on the function, not how much they say about it
([#301](https://github.com/tauten-dev/tauten/issues/301)).

### Who checks the issuer

Types of `crates/tauten` that hand out something to be given back later
([#339](https://github.com/tauten-dev/tauten/issues/339)):

| Handed out | By | Does the receiver check that it is the issuer? | Test |
|---|---|---|---|
| `pool::Handle` | `Pool::insert` | yes, at run time | `a_handle_is_refused_by_another_pool` |
| `stamped::Stamped` | `StateCell::stamp` | yes, at run time | `a_stamp_is_refused_by_another_cell_at_the_same_revision` |
| `brand::Id` | `BrandedVec::push`, `Brand::tag` | **only the `with_brand` scope**, at compile time. Two vectors of one brand, or a vector and its clone, accept each other's ids, and `tag` makes an id from any value ([#367](https://github.com/tauten-dev/tauten/issues/367)) | the `compile_fail` example in `brand`, `vectors_of_one_brand_accept_each_others_ids` |
| `cap::StagedWrite` | `WriteDir::stage` | nothing to check: it holds its own target, and no directory is asked at the commit | `a_staged_write_goes_to_the_directory_that_staged_it` |

| `std::time::Instant` | `MonotonicClock::now` | **no**: `elapsed_since` accepts any `Instant`, and gives zero for one in the future. All clocks read the same clock of the system, so an `Instant` of another `MonotonicClock` gives the right duration | `a_clock_accepts_any_instant` |

Everything else in the library is a capability that is used directly (`ReadDir`,
`WriteDirFd`, `WallClock` and so on), or a plain value with a public constructor or no
issuer (`EntryName`, `FileId`, `DirStat`, `Rev`). The temporary names of `PublishStorage`
are strings that the caller chooses.

### What is outside the run

`check` passes without having looked at:

- build scripts (`build.rs`), which the driver does not analyse;
- tests, examples and benchmarks, unless `--all-targets` is given (`TAU-U004` does not
  report them even then);
- doc tests, which are never compiled;
- targets whose `required-features` are off, which a note on stderr names;
- code compiled out by `cfg`: other features, other platforms, `debug_assertions` in the
  other profile;
- with `--no-extract`, changes that are not in a source file of a member: features or
  dependencies in `Cargo.toml`, build scripts and what they read, environment
  variables, the toolchain.

Without `--no-extract` too, `check` uses an old result when one of these changes and its
file is not newer than the last build, because Cargo compares times:

- a build script, or a file that a build script reads;
- a path dependency outside the workspace, for example a macro that it exports.

This happens when a build directory outlives a checkout, as with a cache in CI. The module
`known_gaps` in `crates/tauten-driver/tests/check_fails_closed.rs` has a test for each.

### What the analyzer does not see

Each of these can make `cargo tauten check` pass although the effect happens. A
test in `crates/tauten-driver/tests/cross_crate_identity.rs` pins each one, and
fails when it is closed. In the examples a pure component calls into a crate
`store` that writes files.

Pinned by `gap_effects_reached_without_a_direct_call_are_not_followed`:

| Not followed | Example |
|---|---|
| A function passed by name | `v.iter().for_each(store::write_one)` (the closure `\|x\| store::write_one(x)` is followed) |
| A function pointer | `(store::HOOK)(&1)`, where `HOOK: fn(&u32) = write_one` |
| A method chosen by a type argument | `store::Service(store::DiskRepo).run()`, where `run` calls `self.0.save()` |
| A method behind a trait object | `let r: Box<dyn Repo> = Box::new(store::DiskRepo); r.save()` (followed only for closures and for types that hold a capability) |
| `Drop` implementations | `let _guard = store::Guard;` |
| Initialisers of `LazyLock` and the like | `*store::LAZY` |
| A method that the standard library calls | `store::Rows.count()`, which calls `Rows::next` (a `for` loop is followed) |

`TAU-U004` does not see arithmetic that overflows or divides by zero, library functions
that panic, or a panicking function passed by name. It leaves out `assert!` and the
inside of macros ([list](../docs/RULES.md#what-tau-u004-covers)); the owner decided on
2027-01-01 that `assert!` ([#345](https://github.com/tauten-dev/tauten/issues/345)) and
macros of the same crate ([#346](https://github.com/tauten-dev/tauten/issues/346)) are to be
reported. Pinned by
`gap_arithmetic_and_library_panics_are_not_found` and
`asserts_and_the_inside_of_macros_are_not_reported` in
`crates/tauten-driver/tests/panic_lowerings.rs`.

Pinned by `gap_a_library_and_a_binary_of_one_name_share_a_lock_entry`: the effects
lock is keyed by crate name, so a library and a binary that are both called `app`
share an entry. An effect new to one is hidden if the other already has it.

### `emit-lean` is a second translator, outside these proofs

`cargo tauten emit-lean` (`crates/tauten-driver/src/pure_lean.rs`) translates
Rust to Lean by its own hand-written rules, not through Charon and Aeneas. No
theorem here covers it, and none of tauten's own proofs use it. It maps every
unsigned integer to `Nat` and every signed one to `Int`, so wrapping and
overflow are absent, and `a - b` on unsigned values gives `0` in Lean where
Rust panics or wraps. A theorem about its output is a theorem about a model of
the Rust code, not about the compiled program. The owner decided on 2027-01-01 that the
command stays as a modelling aid whose output is labelled "model"; the label is not
printed yet ([#308](https://github.com/tauten-dev/tauten/issues/308)). Retiring the
command is the direction, to be decided after
[#300](https://github.com/tauten-dev/tauten/issues/300).

## Wiring Audit (`#133`)

For every Lean-proved v2 kernel decision, the table below traces the CLI/API
entry point, the shell input projection, the proved kernel call, and the tests
that exercise the path. No miswire has been applied to the shell itself to
confirm that a test fails ([#303](https://github.com/tauten-dev/tauten/issues/303)):

| Proved kernel decision | Entry point | Input projection (shell) | Proved claim | Tests on the path |
|---|---|---|---|---|
| Effect/capability propagation & budget (`TAU-E001`) | `tauten-v2 check` / `effects` (`tauten_analyzer::effects::analyze_effects`) | `tauten-driver` MIR `calls`, `captures`, `dyn_coercions`, `unsafe_sites` -> `(direct, edges, budgets)` | `violations_spec`, `budget_clean_iff` (exact budget decision on the masks given); `propagate_spec` (length, and no direct effect lost). That effects reach every caller is not proved ([#300](https://github.com/tauten-dev/tauten/issues/300)) | `tauten-driver/tests/sovel_checks.rs`, `tauten-analyzer/tests/wiring_miswires.rs` |
| Cross-component dependency check (`TAU-M002`) | `tauten-v2 check` / `modules` (`tauten_analyzer::modules::analyze_modules`) | `tauten-driver` MIR `calls` + `AdtFacts` field types -> `(from_comp, to_comp, DepRule)` | `dep_allowed_iff` | `tauten-driver/tests/sovel_checks.rs`, `tauten-analyzer/tests/wiring_miswires.rs` |
| External dependency check (`TAU-M004`, `TAU-M005`) | `tauten-v2 check` (`tauten_analyzer::deps`) | Cargo metadata + MIR crate references -> `(pkg, has_closed_list, allowed, denied)` | `ext_dep_check_spec` | `tauten-driver/tests/v22_guided_adoption.rs` |
| Unified shrink-only ratchet admission (`TAU-M002`, `TAU-C001..C004`, `TAU-U004`, `TAU-S050`, `TAU-P002`) | `tauten-v2 check` / `{modules,structure,startup,persisted}` | Observed counts + `[*.ratchet_file]` TOML baselines -> `(actual, limit, recorded)` | `ratchet_check_spec`, `ratchet_ok_iff`, `ratchet_admit_iff` | `tauten-analyzer/tests/wiring_miswires.rs` (`ratchet_check_wiring_catches_dead_zero_entries_and_growth`) |
| Generational `Pool<T>` lifecycle & `edit_pair` | `tauten::pool::Pool::{insert, get, get_mut, remove, edit_pair}` | `Pool.meta: Vec<SlotMeta>` + `Handle.raw: RawHandle`, and the pool identity of each | `alloc_slot_spec`, `free_slot_spec`, `is_live_iff`, `valid_pair_iff`, `handle_verify_iff`, `handle_only_issuer` (distinct identities other than 0 assumed) | `tauten/tests/issuers.rs`, `tauten/src/pool.rs`, `tauten-pool-kernel` unit tests ([by assumption](#what-the-library-assumes)) |
| Stamp acceptance | `tauten::stamped::StateCell::commit` | The cell's identity and current revision, and those in the `Stamped` -> four `u64` | `stamp_verify_iff`, `stamp_only_issuer`, `stamp_refused_after_change` (distinct identities assumed) | `tauten/tests/library_primitives.rs`, `tauten/src/stamped.rs` ([by assumption](#what-the-library-assumes)) |
| State machine driver conformance (`#[derive(Conform)]`) | `tauten::machine::verify_driver_conformance` | `WorldDriver::drain_world_log` (world-owned log, never driver-reported) | Model invariants + world-log equality | `tauten/tests/conform_and_laws.rs` (`HonestDriver` vs `LyingDriver`), `tauten/src/durable.rs` (3 planted faults) |

**What the miswire tests show:**
- `wiring_miswires.rs` calls the kernel with a dropped edge and with a swapped
  `(from, to)` edge, shows that the answer changes, and checks that the real
  shell gives the right answer on the matching fixture. It also checks the
  kernel's `budget_clean` and `dep_allowed` verdicts directly.
- `sovel_checks.rs` checks the real shell end to end (`sneaky_closure_leak`).
- Lying driver omitting a `Machine` command while returning `Ok` -> caught by `conform_and_laws.rs` (`LyingDriver`) and `durable.rs` (`publish-before-sync`, `missing-dir-sync`, `failure-reported-as-success`).

