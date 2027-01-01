# The rules, one by one

Part of the [world inventory](../world-inventory.md); read at `71ab0b7`, nothing run. Severity, proved part
and kind of test are copied from `docs/RULES.md:36-59`. `an/` is `crates/tauten-analyzer/src/`, `ext` is
`crates/tauten-driver/src/extract.rs`. "On when" names what has to be written before the rule can report.
Ways round that a rule offers itself are in the last column; `exclude` in the source of an adopter is
`exclude_files`.

Label: **PUA** proved-under-assumptions, **MIR** compiler-mir, **H** heuristic. "PUA (ratchet)" means
only the ratchet decision is proved.

| Rule | Label | Facts it reads | On when | A pass means | Recognises in user code | Tested | Way round it offers |
|---|---|---|---|---|---|---|---|
| `I001` | MIR | references by `DefPathHash` against definitions (`an/identity.rs`) | always | Every reference to a workspace function or type found its definition in the facts | nothing | end to end | none |
| `E001` | PUA until #348 | calls, captures, `dyn` coercions, unsafe sites; the catalog (`an/effects.rs`) | a component claims the module, or `#[pure]` | No item in the component was found to have an effect outside its `effects` | capability types, `#[pure]`, `[effects.extern]` | end to end | wider `effects`; `allow_unsafe`; `"…" = []` in `[effects.extern]` |
| `E002` | none printed | effects as inferred, against the lock | only `effects --lock` | The effects per component equal the recorded ones | nothing | untested | `--record` |
| `E003` | MIR | `[effects.extern]` (`an/effects.rs:1298`) | that table exists | Every effect name in it is known | nothing | unit | none |
| `R006` | MIR | drops on non-unwind paths, elaborated MIR (`ext:1269-1292`) | a type is marked | No value of a marked type is dropped on a normal or `?` path outside its own `Drop` | `#[must_finish]`, `[protocol].must_finish` | end to end | `mem::forget` or a move in the finisher |
| `A020` | MIR | the same drops | on by default | No `JoinHandle`, smol or async `Task` is dropped there | path suffixes (`an/protocol.rs:19`) | end to end | `deny_join_handle_drop = false` |
| `A008` | MIR | types live at each `.await` (`ext:1342`) | always, for built-in guards | No such guard lives across an `.await` | 14 guards, `#[non_suspendable]`, `[protocol].non_suspendable` | end to end | none |
| `U003` | MIR | exported `extern "C"` functions and whether their MIR may unwind (`ext:767`) | on by default | No exported `extern "C"` function can unwind | `extern "C"` with an export attribute | end to end | `deny_extern_c_unwind = false`, `catch_unwind` |
| `U004` | MIR; PUA (ratchet); H with `warn_only` | macro-aware panics, `unwrap`, `expect`, index expressions (`ext:1293-1309`) | `deny_panics`, `deny_indexing` | None of [the listed forms](../RULES.md#what-tau-u004-covers) in production code | `#[startup]` exempts | end to end | `allow_expect`, `exclude_files`, ratchet, `warn_only` |
| `S050` | MIR; PUA (ratchet) | calls of minters and of ambient functions (`an/startup.rs:48-86`) | any startup item, `enabled`, or strict component; ambient only with `strict_ambient` | No capability is made outside startup; with `strict_ambient`, no listed ambient call there | `#[startup]`, `[startup].entry`, `ambient = true` | end to end | the marker itself; ratchet; `strict_ambient = false` per component |
| `S051` | MIR | calls matching text patterns (`an/startup.rs:31-45`) | on by default | No call to a listed fake in production code | `cap`'s fakes by text | unit | `deny_test_mocks_in_prod = false` |
| `P001` | MIR | names and types of fields, followed through workspace types | a type is marked | No marked shape differs from the lock | `#[persisted]`, `[persisted].types` | end to end | `--record` |
| `P002` | MIR; PUA (ratchet); H with `warn_only` | calls whose bounds are `serde`, `bincode`, `rkyv`, `prost` traits (`ext:1712-1842`) | `require_boundary_annotations` | Every local type that crosses such a call is covered by a marked shape or exempt | `#[persisted]` | unit | `exempt_types`, ratchet |
| `M001` | H | module graph, strongly connected components | always; 10,000 lines and half the crate | nothing: a warning | nothing | untested | the two thresholds |
| `M002` | PUA until #348 | calls and types across components; `Cargo.toml` edges | `allowed_deps` on a component | No edge leaves for a component that is not listed | component names | end to end | wider list; ratchet |
| `M003` | MIR | modules against component patterns | `require_component_coverage` | Every non-test module belongs to a component | nothing | unit | none |
| `M004` | PUA | `cargo metadata`, and per component the crates named in MIR | `external_deps` | No third-party package outside the list, and no dead entry | package names | end to end | wider list |
| `M005` | PUA | the resolved graph of normal and build dependencies | `[dependencies_policy].deny` | No denied package, direct or not | package names | end to end | none |
| `C001` | MIR; PUA (ratchet); H with `warn_only` | cognitive complexity from HIR | a limit is set | No function above the limit or its recorded count | nothing | end to end | ratchet, `exclude_files`, `warn_only` |
| `C002` | as C001 | nesting depth | a limit is set | the same, for depth | nothing | end to end | as C001 |
| `C003` | as C001 | lines per file without tests | a limit is set | the same, for file length | nothing | end to end | `declarative_files`, a low complexity (`≤ 10`), ratchet |
| `C004` | as C001 | fields, variants, methods over all `impl` blocks | a limit is set | the same, for type size | nothing | end to end | `exempt_adts`, ratchet |

What no rule reports, and is told only in other output: external crates with unknown effects
(`unmodeled_external_in_pure`, in `effects` and JSON); types a persisted shape could not follow (in the
lock); targets that Cargo left out (`note: not analysed`).

## Advice (`advise`, exit 0 always)

| Hint | Fires on | Points to | Silenced by |
|---|---|---|---|
| `ADV-POLICY` | `strict_ambient`, `deny_panics`, `deny_join_handle_drop` or `P002` switched off, and a crate without effects that has no `effects = []` (`an/advise.rs:394-475`) | configuration | switching it on |
| `ADV-PERSISTED` | types that cross a serialisation call and are not marked (`:488`) | `#[persisted]` | marking |
| `ADV-RATCHET` | entries left in any of the four ratchets, smallest first (`:528-622`) | the matching `--write-ratchet` | removing them |
| `ADV-CAP` | ambient calls (`:645`) | `tauten::cap` | `[startup]` policy |
| `ADV-MUST-FINISH` | a type with `Drop` and a consuming method named like a finisher (`:699`) | `#[must_finish]` | marking |
| `ADV-REFINED` | raw scalar or `String` fields with bounded names in stored types (`:736`) | `#[refined]` | `[advise.accepted]` |
| `ADV-STAMPED` | a revision field without an impl of `Marked` (`:766`) | `Marked`, `StateCell` | the impl, or accepted |
| `ADV-POOL` | an index-and-generation table with insert and remove (`:799`) | `Pool` | accepted |
| `ADV-PURE-LEAN` | pure functions outside locked components (`:912`, `:926`) | `emit-lean` | `proofs/Extracted/`, accepted |
