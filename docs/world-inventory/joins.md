# Joins: a construct in user code and the check or proof that knows it

Part of the [world inventory](../world-inventory.md). Same commit (`71ab0b7`), same rules: evidence
only. Nothing was run; every row is `[read]` unless it says otherwise. Ids `K`, `U`, `X` are defined
there.

**How a check recognises something.** There are five ways in the code:

| Way | Where | Consequence |
|---|---|---|
| Marker attribute | the macro leaves `#[doc(alias = "tauten::<name>")]` (`crates/tauten-macros/src/lib.rs:577-617`); the driver collects every alias that begins with `tauten::` (`crates/tauten-driver/src/extract.rs:655-703`) | the alias written by hand has the same effect as the macro |
| Path of the definition, as text | lists in `crates/tauten-analyzer/src/{effects,startup,protocol}.rs` | the driver writes every tauten definition below `tauten::`, however it is imported (`effects.rs:850-856`); a user's own type with the same role is unknown |
| Configuration entry | `tauten.v2.toml` (`crates/tauten-analyzer/src/config.rs:22-31`) | works without the library |
| Naming convention | `*_check`, `__tauten_requires`, `__tauten_ensures` (`pure_lean.rs:141`, `:638-639`); finisher and field names in `advise.rs:150-231` | a user's own function with such a name matches too |
| Direct call | library code calls a function of a proved kernel crate | no recognition is needed; the join is a Rust call |

No join uses a marker trait. `Marked` and `Conform` are traits, and no rule reads them; `advise` finds
impls of `Marked` by path text (`advise.rs:373-380`).

## 1. Joins that exist

"Alone" says what each side gives without the other.

| id | Construct in user code | Check or proof that knows it, and how | Construct alone | Check alone | Only the pair | The same thing without the construct |
|---|---|---|---|---|---|---|
| J1 | Constructors of the capability types (`ReadDir::open`, `WallClock::system`, 22 paths) | `TAU-S050`, list of exact paths (`startup.rs:48-71`, `:525`) | Private fields: a value comes only from a public constructor, which any code can call. Path confinement in `ReadDir`/`WriteDir` | Knows which functions mint; applies if `[startup].enabled`, any startup item, or any strict component exists (`:464-468`) | Capabilities are made in startup items only, so a function without one in its arguments did not make one | Raw `std::fs`, `net`, `env`, `process`, time: a finding only with `strict_ambient` (`:549`); else a line in the `startup` report |
| J2 | Methods of the capability types | `TAU-E001`, table per type and method below `tauten::cap::` and `tauten::dir_fd::` (`effects.rs:866-949`) | The I/O and its error type | A budget over calls it knows | `WriteDir::read` counts as `fs.read`, `WriteDir::write` as `fs.write`; pure accessors count as nothing | `std` calls are in the same catalog. A call into an external crate that is not in it counts as no effect (#276) |
| J3 | A capability held in a closure, an async block or a `dyn` value | `TAU-E001`, by type, also nested in the user's own types (`effects.rs:1098-1134`, `:1397-1423`) | nothing | Closure bodies are followed anyway | Holding is counted, before any call | A `dyn` value of a type that holds no capability is not followed (#318, `proofs/TRUST.md:167`). `StagedWrite` is not in the table; `Environment` is 0 on purpose (`:1130`) |
| J4 | `#[tauten::startup]` on a function or module, or `[startup].entry` | `TAU-S050` and `TAU-U004` exempt the item and what is nested in it (`startup.rs:484`, `structure.rs:272`) | nothing at run time or compile time | Without any startup item, every minter is a finding once the boundary is on | The place where authority enters is named in the source | Refused (`TAU-S050`). Nothing limits how many items carry the marker, or that it is an entry point |
| J5 | Test doubles of `cap` (`ManualClock`, `FakeEnv`, `Entropy::seeded`, `Environment::from_pairs`, `Identity::fake_unix`, `ReadStream::from_bytes`) | `TAU-S051`, by text (`startup.rs:31-45`) | Compiled only under `test` or the feature `test-support` (`cap.rs:833-1497`) | Flags the names, and other names such as `::MockClock::` | If a production build turns the feature on, the call is still reported | A user's own fake is unseen unless its path matches the text. `FakeFs` and `SharedManualClock`: neither side, X2 |
| J6 | `#[tauten::must_finish]`, or `[protocol].must_finish` | `TAU-R006`, over the drops in MIR (`protocol.rs:158-170`, `:254-285`) | nothing | `TAU-A020` does the same for `JoinHandle` by a built-in list (`protocol.rs:19`) | Dropping the value on a normal or `?` path is an error, where Rust's `#[must_use]` warns only on an unused result | Unchecked. `ADV-MUST-FINISH` names candidates from `Drop` plus a method name such as `commit`. Not seen: unwinding, the type's own `Drop`, values inside `Arc`, `Rc`, `MutexGuard` or `ManuallyDrop` (`extract.rs:1462-1499`) |
| J7 | `#[tauten::non_suspendable]`, or `[protocol].non_suspendable` | `TAU-A008`, over types live across `.await`, also nested (`protocol.rs:161-172`, `:324`) | nothing | 14 guard types of `std`, `parking_lot`, `lock_api`, `core::cell` are known without a marker (`:29-44`) | The user's own guard is treated like a lock guard | Unchecked; Tokio's guards are not in the built-in list |
| J8 | `#[tauten::persisted]`, or `[persisted].types` | `TAU-P001`, compares the nested shape with the lock file (`persisted.rs:139`, `:412`) | nothing | `TAU-P002` finds unmarked types that cross a `serde`, `bincode`, `rkyv` or `prost` boundary, if `require_boundary_annotations` is on | A change of a field name or type, at any depth in the workspace, needs a recorded lock | Silent, unless `TAU-P002` is on. With the marker, a changed serde attribute is not seen (#362) |
| J9 | `#[tauten::pure]` on a function or module | `TAU-E001`: budget 0 for that item, whatever its component allows (`effects.rs:1442-1445`) | nothing | Budget per component | Purity per function, inside a component with effects | The component's budget applies, or "all effects" if no component claims the module (`:1431`) |
| J10 | `#[tauten::refined(..)]` | `emit-lean`: the generated `check` function (`*_check` in Lean), by attribute text and name (`pure_lean.rs:141`, `:197-201`) | `try_new`, a `const` constructor and serde refuse a bad value. Two gaps: #333, #336 | Translates any function it can | The predicate that runs is the one that theorems are about, as a model with unbounded integers (`proofs/TRUST.md:188-198`) | Nothing. `ADV-REFINED` names fields called `port`, `width`, `max_*` and so on |
| J11 | `#[tauten::requires]`, `#[tauten::ensures]` | `emit-lean`: the locals the macro binds (`pure_lean.rs:633-645`) | `assert!` in debug builds; always in a `const fn` (`tauten-macros/src/lib.rs:394-408`) | nothing | The contract is available in Lean as `*_requires` and `*_ensures`. No proof links it to the function body | Nothing. No rule reads the two markers |
| J12 | `Pool<T>` | `alloc_slot_spec`, `free_slot_spec`, `is_live_iff`, `valid_pair_iff`: `Pool` calls the extracted functions | Safe Rust; example tests | Proved for those functions of `tauten-pool-kernel` | A removed slot's old handle is refused by a decision that is proved; `Pool` itself is not extracted | Unchecked. `ADV-POOL` is advice. A handle of another pool is accepted (#339) |
| J13 | `StateCell::commit` and `Stamped` | `stamp_verify_iff`, `stamp_only_issuer`, `stamp_refused_after_change`: `commit` calls `stamp_verify` (`stamped.rs:234`) | The only way to write after a wait through a stamp; `mutate` stays public | Proved for `stamp_verify`, assuming distinct identities | A stale or foreign stamp is refused, if the identities are distinct, which example tests sample (`proofs/TRUST.md:113-118`) | **Unchecked.** No rule reports a hand-written revision compare. `TAU-A008` names the types in a help text (`protocol.rs:343`); `ADV-STAMPED` is advice |
| J14 | Patterns under `[effects.extern]` | `TAU-E001`, `TAU-S050` (`ambient = true`), `TAU-E003` for a misspelt effect | n/a (configuration) | The built-in catalog | Effects of a crate tauten does not know are counted | No effect; in the JSON list of unmodeled crates, for pure components (#276) |
| J15 | `[components]` with `effects`, `allowed_deps`, `external_deps` | `TAU-E001`, `M002`, `M004`, and the kernel functions `violations`, `dep_allowed`, `ext_dep_check` | n/a | Nothing is refused without a component | The layout becomes a check. Each key is separate: a component without `allowed_deps` has no dependency rule | A module that no component claims has every effect, unless `require_component_coverage` (`TAU-M003`) |
| J16 | The ring layout of the skill (kernel, model, engine, host, cli) | The same rules, after the user has written the rings as `allowed_deps` | A convention: "not something tauten checks by name" (`skills/rust-architecture/SKILL.md:17-18`) | Knows component names, not rings | Dependencies point inward | No rule needs the layout. Every rule works on any layout |
| J17 | A kernel crate named in `[proofs]` | `proofs extract`: Charon, Aeneas, `split-lean`, comparison with the committed Lean | Ordinary Rust | Translates what it is given | The committed Lean is the translation of the current source | No proof about the crate |
| J18 | The same crate as a component with `effects = []` | `TAU-E001`, `M004`, `U004` on the functions that are also proved | The proof excludes panics and overflow for the functions it covers | The rules cover every function of the crate, in MIR | Both say something about the same source. **Neither reads the other's result**: no rule knows which functions are proved, or that a caller uses them (#277). Interior mutability is outside both (#354) | Each half works without the other |
| J19 | `CALIBRATE_SUMMARY … failures=0` printed by the project's Lean audit | `cargo tauten proofs`, by searching the script's output (`tauten-v2.rs:2557`, `:2603-2607`) | Each listed theorem fails when its function is replaced by a panic (#301) | The exit code of the script | A script that exits 0 after a failed calibration is caught | A script without the line passes, and so does one with zero claims (#334) |
| J20 | Ratchet files | `M002`, `S050`, `P002`, `C001`–`C004`, `U004`, and `ratchet_check` | A list of counts | A fixed limit | Old violations pass, new ones fail, and an entry that is too high fails; the decision is proved for `ratchet_check` | The plain limit |
| J21 | `proofs/Extracted/<Crate>.lean` exists | `advise` leaves the crate out of `ADV-PURE-LEAN`, by file name (`advise.rs:299-330`) | n/a | n/a | Advice is not repeated for a crate that is already extracted | An advice line |
| J22 | `Machine`, `WorldDriver`, `#[derive(Conform)]` | No rule. The pair is inside the library: `verify_driver_conformance` compares the world's log with the pure step (`machine.rs:69`) | A trait | n/a | Example tests for the event lists the user writes | Unchecked. The help of `TAU-C004` names `Machine` (`structure.rs:906`, `:938`) |
| J23 | `PublishStorage`, `publish_atomic` | `FakeFs::verify_publish_conformance` in tests; `TAU-E001` and `S050` name it in help texts only | The order write, sync, rename, sync directory | Does not see it | none in `check`. 0.12.0 had a proof of its state machine ([removed.md](removed.md)). `publish_atomic` with a `WriteDir` counts as no effect (#364) | `WriteDir::write` does the same and is counted (J2) |

### Joins between tauten's own parts

| id | One side | The other | Joined by | If they part |
|---|---|---|---|---|
| J24 | `TautenMachine.Machine` (`RMachine`, `World`) | a step function that Aeneas extracted | the project writes the instance in Lean and proves a `…_of_spec` premise (Gripsack `proofs/Model/`, Tympan) | no check that the Rust driver runs that step |
| J25 | `@[tauten_assumption]`, `Alloc`, `Total.report` | the project's audit | the project's own `Audit.lean` reads them (Tympan; tauten's own audit does not) | assumptions stay in prose, as in `proofs/TRUST.md` |
| J26 | `ClaimSpec` list in `Audit.lean` | extracted functions | names, by hand | a function without a claim is not reported (#301) |
| J27 | the callers in the analyzer and the library | proved kernel functions | Rust calls; the wiring table in `proofs/TRUST.md:200-223`, by hand, each with a test | the table can be out of date (#302, #277) |
| J28 | rule codes in the analyzer | `rules.toml`, `docs/RULES.md` | `xtask check-rules`: each code of `rules.toml` occurs in both as text | a code missing from `rules.toml` passes (#302) |
| J29 | library version | checker version | a sentence (`docs/ADOPTING-2.0.md:232-237`) | a new capability type is unknown to an older checker, in silence |
| J30 | `tauten-lean` image | the project's Lean package and the pinned tools | `/opt/tauten-machine`, versions in a tag | proofs build against another version |
| J31 | `init --agent-guide` | the project's `AGENTS.md` | a copy | the copy ages; the table carries the version 2.11 (`cli:697`, #289) |
| J32 | `objective-check` | `alloy-capped`, `referee.py`, then a test on the product | the skill's steps | nothing in `cargo tauten` reads a check report |
| J33 | `#[persisted]` | `TAU-P002` | a marked root covers the types below it | a type that crosses a boundary and is neither covered nor exempt is a finding, if the rule is on |
| J34 | `#[refined(.., serde)]` | `TAU-P001`, `P002` | none found: the lock holds the name and inner type, not the predicate [inferred] | a changed predicate changes what old bytes are accepted, and no rule reports it. A fixture settles it |

## 2. Joins that a document states and the code lacks

| id | Stated | Where | In the code | Issue |
|---|---|---|---|---|
| MJ1 | `TAU-A008` enforces `Marked`, `StateCell`, `Stamped` | agent guide, `tauten-v2.rs:707` | help text only (J13) | #363 |
| MJ2 | `TAU-S051` enforces `FakeFs` and `SharedManualClock` in tests only | agent guide, `tauten-v2.rs:701`; `crates/tauten/Cargo.toml:12-13`; `docs/ADOPTING-2.0.md:230` | no pattern and no `cfg` | #361 |
| MJ3 | `emit-lean` is for `#[tauten::pure]` code | `docs/MIGRATING-2.0.md:56-57`; `pure_lean.rs:10` | the attribute is not read | #363 |
| MJ4 | `HttpEndpoint` is the construct for HTTP I/O | agent guide, `tauten-v2.rs:700`; suggestion for `std::net`, `startup.rs:404` | it builds and judges URLs and sends nothing; calls of an HTTP client crate are judged by the catalog alone | #363 |
| MJ5 | `#[requires]`/`#[ensures]` are static | `README.md:48`, `docs/ADOPTING-2.0.md:244` | run-time assertions; no static check | #363 |
| MJ6 | The Rust `Machine` is "compatible with `TautenMachine`" | `crates/tauten/src/machine.rs:12-13` | no code connects the trait with the Lean `Machine`; whether `emit-lean` translates an impl of `step` is unknown (a run on a fixture settles it) | none |
| MJ7 | `PREDICATE_LEAN` is the Lean form of a refined predicate | agent guide, `tauten-v2.rs:705`; `docs/MIGRATING-2.0.md:45` | a string that nothing in tauten reads except tests; `emit-lean` makes its own translation | #308 names it as the second emitter |
| MJ8 | A driver of a proved kernel is reported if it bypasses it (`TAU-K001`, `TAU-K002`, `#[tauten::critical_driver]`) | draft RFC `2026-12-31-v2-12-soundness-capabilities-and-ergonomics.md:63-64` | not built | #277 |
| MJ9 | A Rust enum is locked to its Alloy signature (`#[tauten::alloy]`, `TAU-A101`–`A106`) | draft RFC `2026-12-31-mechanical-alloy-rust-synchronization.md:26`, `:75` | not built | #284, #285, #286 |
| MJ10 | `..` and `_` over a type marked `#[tauten::exhaustive]` are reported (`TAU-S060`) | same draft RFC as MJ8, `:65` | not built | #278 |
| MJ11 | `#[must_finish]` on library types: an atomic file transaction, a lock guard | same draft RFC, `:33-34` | no type of the library carries the marker; `StagedWrite` removes its file on drop and `TAU-R006` is silent (`cap.rs:301-366`) | #279, #280 |

## 3. Constructs with no check, and checks with no construct

- **Construct, no rule and no proof:** `brand`; `Machine`/`WorldDriver`/`Conform`; `publish_atomic`;
  `FakeFs`; `SharedManualClock`; `tauten::testing`; `EntryName`. What they give comes from the type
  system or from tests.
- **Construct with a proof and no rule:** `Pool`, `StateCell`.
- **Construct with a marker that only `emit-lean` reads:** `refined`, `requires`, `ensures`.
- **Check with no library construct:** `TAU-A020` (joined threads and tasks), `TAU-U003` (unwinding
  out of `extern "C"`), `TAU-U004` (panics and indexing), `TAU-C001`–`C004`, `TAU-M001`–`M005`,
  `TAU-I001`, `TAU-E002`. They read plain Rust, Cargo or the configuration. The help texts of `U004`,
  `C004` and `P002` name `refined`, `Pool` or `Machine` (`structure.rs:872`, `:906`, `:1046`;
  `persisted.rs:608`).
