# What tauten once had and no longer has

Part of the [world inventory](../world-inventory.md); read at `71ab0b7` and at the tags named. Nothing run.
"Unreleased" is the top section of `CHANGELOG.md`, on `main` and not in 2.11.1.

## 1. Removed or replaced within 2.x

Found by comparing each 2.x tag with the next (`git diff --diff-filter=D`, and removed `pub` lines in the
library, the macros and the command), and by reading the changelog. No subcommand, no rule code and no public
type of the library has been removed since 2.0.0.

| When | What | Why | In its place |
|---|---|---|---|
| 2.1.0 | `compose.proofs.yaml`, `.github/workflows/proofs.yml` | duplicates (#238) | `compose.yaml`, `ci.yml` |
| 2.1.0 | markers that vanished before the driver saw them | had no effect without configuration (#236, #237) | `doc(alias)` |
| 2.3.0 | `WriteDir::write` that truncated in place | documents said atomic (#248) | temporary file, sync, rename |
| 2.3.0 | `--write-ratchet` that raised limits without a word | #252 | refusal, `--allow-increase` |
| 2.3.0 | triggers of `ADV-REFINED` (`_ms`, `_bytes`, `version`), `ADV-STAMPED` (`version`, `seq`), and `ADV-PURE-LEAN` in locked components | nothing to do there (#250, #254) | `[advise.accepted]` |
| 2.4.0 | following a symbolic link at the last path component | escape from the root (#255) | parent confined, entry not followed |
| 2.5.0 | process identity counted as `process` | #258 | counted as `env` |
| 2.6.0 | an effect for making a capability | #264 | effect 0, `TAU-S050` |
| 2.11.0 | `WriteDirFd::open` counted as `fs.write` | #271 | `fs.read` |
| unreleased | default policy when no configuration exists (`V2Config::load_or_default`) | green without a policy (#299) | exit 2, or `--no-config` |
| unreleased | a capability type recognised by the end of its name | #298 | definition in `tauten` |
| unreleased | joining definitions by printed path; facts formats 1 to 4 | #298, #274 | `DefPathHash`, format 5 |
| unreleased | `Stamped` equal across cells; a stamp valid again after a change back; `&StateCell` in a `const` | #273, #335 | identity per cell and change |
| unreleased | flags a subcommand did not use, such as `persisted --lock` | #299 | exit 2 |
| `a96ce92` | five reference files of two skills: a 2.x blueprint, verification boundaries, algebraic patterns, an Alloy guide, a template for a completeness basis | nine models written that way certified themselves (`objectives.md`) | the six-step flow |
| `d0bfd21` | the referee's own tokenizer and splitter | disagreed with Alloy (#296) | Alloy's parser |
| `e7c36d3` | 20 documents of 0.x in `docs/` | described removed code (#311) | `docs/archive/` |

## 2. Removed by the 2.0 rewrite (0.12.0 to 2.0.0)

Source: `git show v0.12.0:…`, `CHANGELOG.md:698-702`, `docs/MIGRATING-2.0.md`, the 2.0 RFC `:39`, which
calls them "legacy" or "trivial CLI-clerk". Gone with the code unless a successor is named.

**Commands**

| 0.12.0 | Did | Successor in 2.x |
|---|---|---|
| `check --package`, `--assume-tier`, `--format` | structural scan and Clippy, by tier | `check` |
| `baseline` | one file of accepted findings | four ratchets |
| `verify --level fast\|ship\|full`, `ship` | one command for check and proofs at three costs | none; `cargo tauten ci` is #307 |
| `new` | a workspace with kernel, core and edge, one proved claim | none |
| `init --proofs <crate>` | the proof tier: gate, `Audit.lean`, Lake files, container | none; `init` writes configuration only |
| `proofs` with `claims.toml` | one outcome per claim: proved, drift, build-failed, audit-failed, mutant-survived, tool-missing | the exit status of the project's script |
| `proofs --plan`, `try`, `draft`, `extract`, `reconcile`, `export` | plan, developer loop, drafted claims, translation, merges, claims shipped with a crate | `proofs extract` |
| `proofs --check-record`, `claims.json` | a record: theorem, axioms, tools, level, input hashes; freshness per claim | none; the flag is left (#334 and the main document, T1) |
| `obligations` | lints discharged by proofs | none |
| `mutants` | the test suite against mutants, survivors may only shrink | none (#303 for tauten itself) |
| `generated` | committed generated files equal the generator's output | none; `proofs extract --check` for Lean |
| `persisted --accept` | what happens to stored bytes when a shape changes | `--record`, without a disposition |
| `explain`, `profile` | a rule's text; the Clippy profile of a tier | `docs/RULES.md` |
| `tools`, `tools run` | installed versions against a lock; a command in the image under limits and a shared lock | none |

**Library and macros**

| 0.12.0 | Gave | Successor |
|---|---|---|
| `cap::Authority::acquire`, `#[derive(Cap)]` | one origin of authority; bundles | capabilities made one by one in startup items |
| `#[effects(..)]` | the effects in the signature, compared with its parameters (`TAU-F001`) | inferred effects |
| `origin::Evidence`, `Permit`, `Proposition`, `#[evidence]` | the result of a check borrows what was checked, so that it cannot change before the act | `StateCell`, `Stamped`; "unsound `Evidence::redeem()`" is the reason given (`docs/MIGRATING-2.0.md:52`). Nothing for `Permit` |
| `Stamped` with subject, incarnation, revision, proved `stamp::verify` (0.4.0, #96) | foreign stamps refused | lost in 2.0.0; back on `main` (#273) |
| `#[newtype]`, `refine::Frozen` | a wrapper; only frozen inner types may be refined | none (#336 for the second) |
| `#[requires]`, `#[ensures]` with `old()`, in every build, as an error value | contracts that hold in release | assertions in debug builds |
| `machine::replay`, `run`, `Divergence` | a recorded run against the pure step | `verify_driver_conformance` |
| `publish::{step, create_step, Phase}` | the state machine of an atomic publication, pure, proved in `proofs/Tauten/Durable.lean` | `durable::publish_atomic`, tested, no proof |
| `#[derive(Bindings)]` | compares a recorded set of inputs with the current one, field by field, also fields added later | none |
| `no_std` without `std` | usable in a kernel | 2.x: not checked |

**Proofs:** `proofs/Tauten/` had 35 files and `claims.toml` 76 claims. Among them: `Durable`
("Atomic publish, proved: old-or-new and durable under named FS laws", over a file system model with
crashes and named assumptions) and `Publish`, `Refined` and `Contracts` (what the macros generate, for listed instances),
`Stamped`, `MachineWorld`, `Badge`, `Provenance`, `Binding`, `Registry`, `Subsume`, `Ratchet`, `Layer`,
`Effects`. 2.x has 27 theorems over 20 functions. `TautenMachine` carried over five modules.

**Rules.** 0.12.0 had 45 codes. **Some codes now mean another rule:** `TAU-P001`, `P002`, `E001`, `E002`,
`E003`, `M001`, `C001`, `C002`; the drafts for `TAU-K001` and `K002` would do the same.

| 0.12.0 | Now |
|---|---|
| `P001`, `P002`, `P003`, `P004` unwrap, panic, indexing, panics in fallible functions | `TAU-U004`, if switched on |
| `U001` unsafe outside the edge | effect `unsafe`, `TAU-E001` |
| `A001`, `A002` ambient authority, authority minted outside the edge | `TAU-S050` |
| `F001`, `K001` declared effects; kernel purity | `TAU-E001` |
| `C001`, `C002` structured concurrency, async hazards | `TAU-A020`, `TAU-A008`, for dropped handles and held guards |
| `T001`–`T004` tiers, directions, closed lists, layers | `TAU-M002`, `M003`, `M004` |
| `K004` proved code translates | `proofs extract` |
| `R001` tight baseline | every ratchet |
| `R005` persisted shape | `TAU-P001`, without serde attributes (#362) |
| `N001`–`N004` arithmetic, lossy casts, floats; `H001` overflow checks in release | none (#340) |
| `E001`, `E002`, `E003` ignored results, typed errors, reasons for discards | none |
| `M001` wildcard arms over own enums | none; draft `TAU-S060` (#278) |
| `A000` APIs a project bans | none; `[dependencies_policy].deny` is by package |
| `G001` global state, `L001` unbounded loops, `O001` console output, `P005` process exit and leaks | none by name |
| `K002`, `K003` `core` paths, `no_std` attributes; `D001` documented API; `U002` documented unsafe; `S001`, `S002` stubs | none |
| `X001`–`X004` exceptions need a reason | none; the skill asks for it (`SKILL.md:41`) |
| `R002`, `R003`, `R004` weakened or stale claims, stale agent profile | none |

**Around it:** the image `ghcr.io/tauten-dev/tauten` (full and lite) with Kani, TLC, cargo-mutants and
cargo-deny, and its lock `tools.lock.toml`; recipes for Kani, loom and TLC by hand
(`docs/archive/ADOPTING.md`); `playground/scenarios`, a runner of scenarios that shrink and replay; `bench/`,
a benchmark of agents with and without tauten; fixtures of 50 rejected and 8 accepted crates; `scripts/gate`,
which also ran `cargo deny` and mutation of the scanner.

## 3. Designed and superseded, never built

`cargo tauten bounded` (TLC, Kani, loom, with negative controls); `tested` laws as recorded evidence; wiring
witnesses for the callers of proved functions; component contracts between a provider and a consumer;
scenario environments in containers; cheaper reruns of proofs; unresolved effect rows. Each has its RFC in
`docs/rfcs/`, dated 2026-11-27 to 2026-12-27, `superseded` by the 2.0 RFC or still `draft`.
