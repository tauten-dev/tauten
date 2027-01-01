# Surfaces in detail

Part of the [world inventory](../world-inventory.md); read at `71ab0b7`, nothing run. Ids `U` and `K` are
those of the main document. Everything the repository holds is listed here or named as not read.
Rules are in [rules.md](rules.md), pairings in [joins.md](joins.md), what was removed in
[removed.md](removed.md).

## 1. Library: public functions (U1, U3)

`lib/` is `crates/tauten/src/`. The crate forbids `unsafe` (`lib/lib.rs:15`). It gives back errors and
does not print.

| Type | Functions |
|---|---|
| `cap::ReadDir` | `open`, `root`, `resolve`, `metadata`, `symlink_metadata`, `exists`, `read`, `read_bounded`, `read_to_string`, `read_to_string_bounded`, `sub_dir` |
| `cap::WriteDir` | `open`, `open_existing`, `root`, `as_read_dir`, the reading functions above, `stage`, `stage_with_permissions`, `commit_all`, `write`, `remove_file`, `sub_dir`; implements `PublishStorage` |
| `cap::StagedWrite` | `target`, `set_permissions`, `commit`; dropping it removes the temporary file |
| `cap::ReadStream` | `open`, `stdin`, `open_or_stdin`, `label`, `read_bounded`, `read_to_string_bounded`; `from_bytes` with `test-support`; `io::Read` |
| `cap::HttpEndpoint`, `RedirectPolicy` | `new`, `origin`, `redirect_policy`, `url_for`, `check_redirect` |
| `cap::WallClock`; `MonotonicClock` | `system`, `now`; `system`, `now`, `elapsed_since` |
| `cap::Subprocess` | `allow`, `any`, `is_allowed`, `command`, `run`, `run_os` |
| `cap::Entropy` (`entropy`) | `system`, `fill`, `u64`; `seeded` with `test-support` |
| `cap::Environment` | `snapshot`, `var`, `var_str`, `iter`, `len`, `is_empty`; `from_pairs` with `test-support`; `Debug` prints names only |
| `cap::Identity` (`identity`) | `system`, `pid`, and on Unix `parent_pid`, `uid`, `effective_uid`, `gid`, `effective_gid`; `fake_unix` with `test-support` |
| `cap::ReadDirFd` (`dir-fd`, Unix) | `open`, `open_search`, `open_dir`, `open_dir_rel`, `open_dir_following`, `open_file`, `open_file_with_stat`, `open_file_following`, `open_file_with_stat_following`, `open_file_raw`, `open_beneath`, `stat`, `lstat`, `stat_following`, `read_link`, `read_dir`, `resolve` |
| `cap::WriteDirFd` | all of `ReadDirFd`, and `as_read_dir`, `create_dir_all`, `create_file_new`, `mkdir`, `rmdir`, `unlink`, `symlink`, `link_to`, `rename_to`, `rename_noreplace_to`, `rename_exchange_to`, `set_mode`, `sync` |
| `cap::EntryName`, `DirStat`, `OpenBeneathFlags`, `DirFdError` | `new`, `as_os_str`, `as_bytes`, `into_os_string`; `from_fd`; `read_file`, `read_dir`, `create_new`, `no_symlinks`, `no_xdev`; `raw_os_error`, `io_kind` |
| `cap::CapError`, `FileId`, `FileInfo`, `read_stream_bounded` | `io_kind`; data; a free function |
| `cap::testing` (`test-support`) | `ManualClock`: `at`, `now`, `advance`; `FakeEnv`: `from_pairs`, `get`; `DeterministicEntropy`: `new`, `fill`, `u64` |
| `pool::Pool`, `Handle` | `new`, `len`, `is_empty`, `insert`, `contains`, `get`, `get_mut`, `remove`, `edit_pair`; `index`, `generation` |
| `brand::Brand`, `Id`, `BrandedVec` | `with_brand`; `tag`; `get`, `into_inner`; `new`, `push`, `get`, `get_mut` |
| `stamped::StateCell`, `Stamped`, `Rev`, `Marked`, `StaleStamp` | `new`, `read`, `revision`, `stamp`, `mutate`, `commit`; `revision`, `payload`, `into_payload`; `raw`, `next`, `INITIAL` |
| `machine::Machine`, `WorldDriver`, `Conform`, `ConformanceError` | the traits; `verify_driver_conformance` |
| `durable::PublishStorage` | `write_temp`, `sync_temp`, `rename`, `sync_dir`, `read`; `publish_atomic` |
| `durable::FakeFs`, `FailPoint`, `FsOp`, `StorageError` | `new`, `fail_next`, `take_log`, `last_call_failed`, `verify_publish_conformance` |
| `durable::SharedManualClock` | `at_secs`, `now`, `advance` |
| `testing` | `SeedRng`: `new`, `next_u64`, `range_usize`, `range_u64`; `sample_refined_u64`, `check_contract_law`, `check_machine_invariants` |

`refined` generates `check`, `try_new`, `get`, `into_inner`, `PREDICATE_LEAN`, for integers also
`lit::<V>()`, and with `serde` a checking `Deserialize`. Its language: `value` (or `v`), `.len()`,
`.is_empty()`, integer, Boolean and character literals, comparison, logic, `+ - * %`. A named constant or a
closure is refused (`crates/tauten-macros/src/lib.rs:83-173`; constants are in a draft RFC, `TB20`).

## 2. Command line (U4–U11, U14)

Two names for one program: `cargo-tauten` and `tauten-v2`. Flags per subcommand (`cli:81-128`); all that read
facts also take `--manifest-path`, `--facts-dir`, `--target-dir`, `--all-targets`, `--no-extract`, and after
`--` arguments for Cargo; those with a policy take `--config`, `--no-config`, `--json`.

| Subcommand | Own flags |
|---|---|
| `extract`, `check`, `audit` | none |
| `effects` | `--lock [PATH]`, `--record` |
| `startup`, `modules` | `--write-ratchet [PATH]`, `--allow-increase` |
| `persisted` | the same, and `--record` |
| `structure` | the same as `startup`, and `--top N` |
| `advise` | `--top N`, `--markdown` |
| `init` | `--write`, `--force`, `--agent-guide` |
| `emit-lean` | `--out-dir`, `--predicates-only` |
| `split-lean DIR` | `--check`, `--strict-discriminant-names`, `--import-root`, `--crate-name`, `--narrow-imports`, `--json` |
| `proofs` | `--script`, `--update`, `--check-record`, `--json` |
| `proofs extract` | `--check`, `--crate`, `--extracted`, `--split module\|single`, `--import-root`, `--no-sequential`, `--config`, `--manifest-path`, `--json` |
| `--version`, `--help` | |

`--script`, `--update`, `--check-record` and `--out-dir` are accepted and not in the usage text
(`cli:718-748`).

**Variables it reads:** `TAUTEN_DRIVER_BIN`, `TAUTEN_DRIVER_TOOLCHAIN`, `RUSTUP_TOOLCHAIN`,
`CARGO_TARGET_DIR`, `CARGO_NET_OFFLINE`. Between its own processes: `TAUTEN_FACTS_DIR`,
`TAUTEN_FACTS_STAMP`, `TAUTEN_EMIT_LEAN_DIR`, `TAUTEN_EMIT_LEAN_PREDICATES_ONLY`.

**Facts** (`crates/tauten-facts/src/lib.rs`, format 5): per crate its items with kind, signature, markers,
test flag; calls (direct, through a pointer, a closure or `dyn`); index sites; captures; `dyn` coercions;
`unsafe` sites by kind; drops; types live at an `.await`; serialisation calls; types with variants and
fields; complexity per body and lines per file; source files with a hash. Not recorded: serde attributes,
arithmetic, calls of library functions that panic as such.

## 3. Configuration `tauten.v2.toml` (U6)

`an/config.rs`. `tauten.toml` is read if the first is absent.

| Table | Keys, with defaults |
|---|---|
| `[components.<name>]` | `match`, `effects`, `allow_unsafe` (false), `strict_ambient`, `allowed_deps`, `external_deps` (unset: not checked) |
| `[dependencies_policy]` | `deny` |
| `[proofs]` | `crate`, `extracted`, `split`, `sequential` |
| `[effects.extern]` | pattern = list, or `{effects, ambient, suggest}` |
| `[protocol]` | `must_finish`, `non_suspendable`, `deny_join_handle_drop` (true), `deny_extern_c_unwind` (true) |
| `[startup]` | `enabled` (false), `strict_ambient` (false), `entry`, `deny_test_mocks_in_prod` (true), `ratchet_file` |
| `[persisted]` | `types`, `lock_file`, `require_boundary_annotations` (false), `warn_only` (false), `exempt_types`, `ratchet_file` |
| `[modules]` | `cycle_warn_lines` (10,000), `cycle_warn_share` (0.5), `require_component_coverage` (false), `ratchet_file` |
| `[structure]` | `warn_only` (false), `max_cognitive_complexity`, `max_nesting_depth`, `max_file_prod_sloc`, `max_struct_fields`, `max_enum_variants`, `max_inherent_methods` (all unset), `declarative_file_max_cognitive` (10), `deny_panics`, `allow_expect`, `deny_indexing` (false), `exclude_files`, `declarative_files`, `exempt_adts`, `ratchet_file`, `ratchet` |
| `[advise.accepted."<target>"]` | `rule`, `reason` |

Files it keeps beside it: `tauten-effects.lock`, `tauten-persisted.lock`,
`tauten-{modules,startup,persisted,structure}-ratchet.toml`. With the defaults, `check` reports at most
`I001`, `R006`, `A020`, `A008`, `U003`, `S051`, `S050` if a startup item exists, `P001` if a type is marked,
`E001` for `#[pure]`, and the warning `M001`.

## 4. Proved kernels and proofs (U12)

| Function | Theorems |
|---|---|
| `mask_at`, `apply_edge`, `propagate_pass`, `copy_masks` | `…_spec` each |
| `propagate` | `propagate_spec` (no direct effect lost), `propagate_total` |
| `forbidden_bits`, `violations`, `budget_clean` | `forbidden_bits_spec`, `forbidden_bits_zero_iff`, `violations_spec`, `budget_clean_iff` |
| `dep_allowed` | `dep_allowed_iff` |
| `ratchet_check`, `ratchet_ok` | `ratchet_check_spec`, `ratchet_ok_iff`, `ratchet_admit_iff` |
| `id_in_list`, `ext_dep_check`, `ext_dep_permitted` | `id_in_list_iff`, `ext_dep_check_spec`, `ext_dep_permitted_iff` |
| `find_free`, `is_live`, `alloc_slot`, `free_slot`, `valid_pair` | `find_free_spec`, `is_live_iff`, `alloc_slot_spec`, `free_slot_spec`, `valid_pair_iff` |
| `stamp_verify` | `stamp_verify_iff`, `stamp_other_cell_refused`, `stamp_stale_rev_refused`, `stamp_only_issuer`, `stamp_refused_after_change` |

Files: `proofs/V2Proofs/{Analyzer,Pool,Stamp}.lean`, `proofs/Extracted/`, `proofs/Audit.lean` (axioms, 20
claims, calibration), `proofs/gate.sh` (`--update`; cache in `TAUTEN_LAKE_CACHE`), `proofs/TRUST.md` (what is
proved, trusted, assumed by the library, outside a run, not seen; a wiring table of each caller and its
test).

## 5. Lean package `TautenMachine` (U13)

`lean/tauten-machine/TautenMachine/`; also prebuilt in the image at `/opt/tauten-machine`.

| Module | Gives |
|---|---|
| `Machine` | `Machine` (pure step), `RMachine` (step that can fail, as Aeneas emits), `World`; reachability for each, with a world, with crashes; `inv_of_step`, `sys_inv_of_step`, `rsys_inv_of_step`, `rsys_inv_of_spec`, `rreachable_of_model`, `rsys_of_model`, `*_crash_*`; runs over a list of events; quiet runs: `rsys_quiet_bounded`, `_converges`, `_can_finish`; `Discharged` |
| `Assumption` | `@[tauten_assumption "…"]` |
| `Alloc` | `SliceFits`, `VecFits` and what they imply, `satisfiable` |
| `Total` | `report`: which functions have a theorem of totality, and under which allocation bound |
| `Calibrate` | `ClaimSpec`; `runCalibration`, `…Multi`, `…Chunks`; `TAUTEN_CALIBRATE_SHARD=k/n`; perturbations (constant results, swapped branches, flipped Booleans, swapped constructors; the body replaced by a panic); a test for vacuous statements. tauten's own gate uses it; #301 says what a passing calibration shows |

## 6. Templates

In `skills/`, all Markdown or TOML to copy and fill in:
`project-flow/references/{decision-brief,rfc-sections,amendment}-template.md`,
`world-charter/references/{inventory,charter}-template.md` with their rules and an example,
`objective-check/references/{writers-packet,check-report}-template.md`,
`rust-architecture/references/ring-layout.toml`. `docs/rfcs/0000-template.md` for RFCs. Generated by the
command: the starter configuration and the agent guide.
**There is no proofs template and no project scaffold in 2.x.** An adopter writes `proofs/gate.sh`,
`Audit.lean` and the Lake files itself; `docs/ADOPTING-2.0.md:248-281` describes them. 0.12.0 had both
([removed.md](removed.md)).

## 7. Skills and method (U16)

| Skill | Steps | Gives |
|---|---|---|
| `project-flow` | 1, 4, 6 | the flow, the brief, the RFC sections, the amendment, the menu of objectives with shapes and tools |
| `world-charter` | 2 | inventory and charter |
| `objective-check` | 3 | one check, its report, notes on Alloy |
| `rust-architecture` | 5 | rings, configuration, evidence by ring; what does not translate to Lean |
| `second-opinion`, `ask.sh` | 2, 4 | a design put to a model of another maker, in two rounds |
| `world-first-modeling`, `algebraic-architecture` | — | pointers to the above since `a96ce92` |

`second-opinion` has one more pointer, for sessions in this repository. `docs/method/` is an index to the flow.

## 8. Alloy tools and models (U15)

- `referee.py`: mutates every clause, runs Alloy, writes `report.json`, `report.md`, `cache.jsonl`, `mutants/`.
  `reader.py` with `AlsTree.java` prints a model's tree through Alloy's own parser; `tree.py`, `treecheck.py`
  check every generated file as a tree; `jvm.py` finds a Java; `alloy-pin.json` pins 6.2.0 by hash.
- `alloy-capped`: memory and CPU limits through systemd. Variables: `ALLOY_BIN`, `ALLOY_MEM_MAX`,
  `ALLOY_CPU_QUOTA`, `ALLOY_SLICE`, `ALLOY_CAPPED_STRICT`.
- `tests/`: 30 small models, expected trees, `compare_reports.py`, `run_tests.py`
  (`--no-alloy` in CI, so CI solves nothing).
- `models/relational/TautenVerifier.als`, 13 mutants: marked "not evidence"; CI only parses them.

## 9. Gates, images, releases (U17–U19)

- `xtask`: `gate`, `check-rules`, `check-workflows`, `binary-size` (15 MiB), `package [--tag]`,
  `release [--images --push --gh-release]`.
- `compose.yaml`: services `gate`, `proofs`, `dev`; variables `TAUTEN_IMAGE`, `TAUTEN_CPUS`,
  `TAUTEN_MEMORY`, `TAUTEN_JOBS`, `TAUTEN_GATE_ROOT`. `docker/entry.sh` drops root.
- Images: `tauten-lean` (Lean 4.35.0, Aeneas `c5eb4a2`, Charon `8cae8fd`, the nightly, the command,
  `TautenMachine`), `tauten-cli` (the command and the nightly). The base `proofs-toolchain` is built
  elsewhere. No image holds Alloy, TLC, loom, Kani or cargo-mutants.
- `ci.yml`: jobs `gate` and `alloy-reader`. `release.yml`: on a tag, gate and proofs, tarball with hash,
  GitHub release, both images.
- Leftover: `.cargo/mutants.toml` configures `scripts/mutants` and names `scan.rs`; neither exists.

## 10. Measurement scripts and records

| Where | What | State |
|---|---|---|
| `docs/measurements/gate-schedule/` | four Python scripts and their tables: what a gate cost in three projects | 0.x, 2026-12-09 |
| `docs/dry-runs/mutation-calibration-2026-12-09.md` with `collect.py`, two tables | cost and yield of mutating the test suite | 0.x |
| `docs/v2/pure-lean-benchmark.md` | `emit-lean` against Aeneas on one crate | 2.0 |
| `docs/v2/flux-smt-spike.md` | Flux and Z3 | 2.0, parked #30 |
| `docs/v2/durable-mapping.md` | two adopters' file publication against `PublishStorage` | 2.0; "`SimFs` / `DirLock` remains out of scope (`#17`)" |
| `docs/basis/` | `tools.toml` (25 shipped or planned tools, 6 weakened ones), `tasks.toml` (`TB01`–`TB20`), `check_basis.py` | "NOT EVIDENCE"; no gate |
| `docs/model/the-model.md` | six substrates, eight adversaries, five host assumptions, eight axioms, a table of which tool owns which claim | the same banner |
| `docs/model/alloy-rust-sync.md` | design for Alloy and Rust in step | draft |

## 11. Process documents

`README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `GOVERNANCE.md`, `CHANGELOG.md`, `docs/ROADMAP.md`,
`docs/RULES.md` with `rules.toml`, `docs/ADOPTING-2.0.md`, `docs/MIGRATING-2.0.md`,
`docs/OWNER-DECISIONS.md`, `docs/rfcs/` (49 RFCs, a registry and a template), three issue templates,
`docs/archive/` (22 files of 0.x), `assets/brand/`.
