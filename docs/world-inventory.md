# World inventory: tauten

Read at:        `tauten-dev/tauten`, `main` at `71ab0b7`, a fresh worktree of that commit, 2027-01-01
Binary used:    none
Same as code?   no binary was compared; `main` is ahead of the last release, 2.11.1
Ran:            nothing of tauten: no build, gate, proof or `check`. Only `git`, `grep`, `gh`, and a script that parses the adopters' configuration and lock files
Not looked at:  the website repository; the bodies of `docs/archive/` and of most 0.x RFCs (titles and registry only); the bodies of the Lean proofs; the referee's Python beyond its README; the products themselves, except for their use of tauten
Written by:     a survey agent, in one session (this repository names no model or vendor in its documents)
Evidence only. Chooses nothing, proposes nothing.

Marks: `[read]` the cited line was read; `[doc]` a document says so and the code was not followed;
`[inferred]`; `[run]` with its command. An unmarked row is `[read]`. A cited test exists; it was not
seen to pass. Line numbers are those of `71ab0b7`. `lib/` is `crates/tauten/src/`, `an/` is
`crates/tauten-analyzer/src/`, `drv/` is `crates/tauten-driver/src/`, `cli` is `drv/bin/tauten-v2.rs`.

**Contents.** T1 surfaces and constructs · A–K as in the template · T2 the 2.0 rewrite, intended and built ·
T3 what adopters use · T4 known failures and open decisions · T5 kinds of guarantee · T6 what was removed.

| File | Holds |
|---|---|
| [surfaces.md](world-inventory/surfaces.md) | every public function, flag, key, fact, theorem, template, script, image, document |
| [rules.md](world-inventory/rules.md) | the 22 rules and 9 hints, one by one |
| [joins.md](world-inventory/joins.md) | what in user code each check or proof knows |
| [claims.md](world-inventory/claims.md) | every kind of guarantee tauten states anywhere |
| [removed.md](world-inventory/removed.md) | what 2.x dropped, and what the 2.0 rewrite dropped |
| `docs/world-inventory/products.md` | the products' side, taken separately in its own pull request; not on this commit |

**Where the template does not fit a tool that checks other tools.**

- *Two worlds.* The world it acts on is another repository's source and that repository's policy. The
  world it reports on is a verdict that someone else relies on. Section A lists both.
- *Verbs (C1).* Half of what ships is no verb: a library linked into the user's program, macros, a Lean
  package, skills. They have no exit status. T1 lists them.
- *Composition (D)* asks for output that flows from verb to verb. Here the weight is in a construct in
  source code and a check that recognises it. That is the joins file.
- *Refusing states (E).* A finding is a refusal by design, and its way out is a change of the user's code
  or policy. The states where tauten itself stops are listed apart.
- *Safety (G)* assumes the harm is done by a verb. The harm here is a green result that is wrong.

## T1. Surfaces and constructs

### Surfaces

"A pass" is what a green result establishes, in one sentence.

| id | Surface | The user writes | tauten does | A pass means |
|---|---|---|---|---|
| U1 | Library `tauten` | Rust that uses its types | runs inside the user's program | It compiles; there is no other verdict |
| U2 | Macros `tauten-macros` | 10 attributes and derives | generates code, or leaves a marker (`crates/tauten-macros/src/lib.rs:577-617`) | The input had an accepted form |
| U3 | Test support | tests with fakes, `tauten::testing` | fakes, planned failures, seeded samples | The user's examples held |
| U4 | Fact extraction, `extract` | nothing | a `rustc` driver on `nightly-2026-09-17` writes calls, types, drops, captures, markers as JSON, format 5 (`crates/tauten-facts/src/lib.rs:25`) | Every library and binary of the workspace was compiled and recorded |
| U5 | Rules, `check` | policy | 22 rule codes (`docs/RULES.md:36-59`), one of which, `TAU-E002`, `check` never reports | No error finding in the code that was compiled, under this policy, within [the listed gaps](../proofs/TRUST.md#what-the-analyzer-does-not-see) |
| U6 | Configuration `tauten.v2.toml` | 10 tables (`an/config.rs:22-31`) | refuses unknown keys, empty files, components that match nothing | n/a |
| U7 | Locks: effects, persisted | `--record` after review | compares the current inference with the file | Nothing recorded has changed |
| U8 | Ratchets: modules, startup, persisted, structure | `--write-ratchet` | refuses growth and entries that are too high | No count is above its recorded value |
| U9 | Reports: `audit`, `startup`, `modules`, `structure`, `effects`, `persisted` without a lock or ratchet flag | nothing | prints what the rules see | As U5, for their own rules |
| U10 | Advice: `advise`, `init`, `init --agent-guide` | nothing | nine `ADV-` hints; a starter configuration; a table for `AGENTS.md` | Nothing: `advise` exits 0 (`cli:2278`) |
| U11 | Proof commands: `proofs`, `proofs extract`, `split-lean` | `proofs/gate.sh`, `[proofs]` | runs the project's script; runs Charon and Aeneas and compares | `proofs`: the script exited 0 and printed no failing calibration line. `proofs extract --check`: the committed Lean is today's translation |
| U12 | tauten's own proofs, two kernel crates, 20 functions | n/a | 27 theorems, 20 claims (`proofs/Audit.lean:22-50`, `:60-124`) | Each theorem holds for its kernel function, under [TRUST.md](../proofs/TRUST.md) |
| U13 | Lean package `TautenMachine`: Machine, Assumption, Alloc, Total, Calibrate | Lean that imports it | step machines with crashes, audits, calibration | The user's theorem is checked by Lean; a calibrated theorem fails if its function panics (#301) |
| U14 | `emit-lean` | pure Rust, contracts | its own translation to Lean with unbounded integers | A file was written; functions it cannot translate are counted in a comment (`drv/pure_lean.rs:168-171`) |
| U15 | `tools/alloy-referee`, `alloy-capped` | an Alloy 6 model | mutates every clause and runs Alloy; caps memory and CPU | No verdict: "evidence for a reviewer" (its README, `:13-17`) |
| U16 | Skills (five, and two old names) and the six-step flow | briefs, charters, reports | text for agents and people | n/a. Steps 4 to 6 have not been run (`docs/method/README.md`) |
| U17 | `xtask` | n/a | `gate`: rule table, three forbidden words in workflows, no Python in `scripts/`, `cargo test`, binary size (`crates/xtask/src/main.rs:369-401`) | tauten's tests pass |
| U18 | Images `tauten-cli`, `tauten-lean` | `docker run` | carry the binaries, the nightly, and in `tauten-lean` Lean, Aeneas, Charon and U13 (`docker/Dockerfile`) | n/a |
| U19 | CI and release workflows | n/a | gate, size, proofs; referee tests that solve nothing; on a tag, tarball and images | The gate passed on that commit |

Not a surface: **receipts and run records.** tauten 2.x writes none. `proofs/gate.sh` ends with one line
(`:90`). `proofs --check-record` still exists and tests only that the script is a file (`cli:2523`).
The referee writes `report.json`. Tympan keeps its own `proofs/claims.json`, written by its own script.

**For TLC, loom and Kani** there is no command, configuration or image content. The skill names them as
tools for some claims (`skills/rust-architecture/SKILL.md:55-59`). `cargo tauten bounded` was designed in
`docs/rfcs/2026-12-18-bounded-evidence.md`, superseded by the 2.0 RFC.

### Constructs of the library (34, with the features as one)

| ids | Construct | What it gives by itself | Where |
|---|---|---|---|
| K1 | `#[refined(expr[, serde])]` | a value checked at construction; `lit::<V>()` at compile time | macros `:74-376` |
| K2, K3 | `#[requires]`, `#[ensures]` | `assert!` in debug builds, always in `const fn` | macros `:386-489` |
| K4 | `#[derive(Marked)]` | access to the `Rev` field | macros `:497` |
| K5 | `#[derive(Conform)]` | an empty impl; the trait has the methods | macros `:558`, `lib/machine.rs:113` |
| K6–K10 | `#[startup]`, `#[must_finish]`, `#[non_suspendable]`, `#[persisted]`, `#[pure]` | nothing: markers | macros `:621-641` |
| K11, K12 | `cap::ReadDir`, `WriteDir` with `StagedWrite` | I/O confined below one root; atomic replacement | `lib/cap.rs:301`, `:368`, `:486` |
| K13 | `cap::ReadStream` | standard input, pipes, bounded reads | `:844` |
| K14 | `cap::HttpEndpoint`, `RedirectPolicy` | builds and judges URLs of one origin; sends nothing | `:945-1018` |
| K15–K19 | `cap::WallClock`, `MonotonicClock`, `Subprocess`, `Entropy`, `Environment` | narrow access to the system | `:1060-1319` |
| K20 | `cap::Identity` | user and process ids | `:1387` |
| K21, K22 | `cap::ReadDirFd`, `WriteDirFd` | Unix directories held by descriptor | `lib/dir_fd.rs:394`, `:668` |
| K23 | `cap::EntryName` | one path component | `lib/dir_fd.rs:128` |
| K24 | `cap::read_stream_bounded` | a read with a limit | `lib/cap.rs:137` |
| K25 | `pool::Pool<T>`, `Handle<T>` | slots with generations | `lib/pool.rs:22`, `:55` |
| K26 | `brand::Brand`, `Id`, `BrandedVec` | ids of one `with_brand` call are refused by another, at compile time | `lib/brand.rs:60` |
| K27 | `stamped::StateCell`, `Stamped`, `Rev`, `Marked` | a commit is refused if the cell changed | `lib/stamped.rs:41-246` |
| K28 | `machine::Machine`, `WorldDriver` | compares a driver's world log with the pure step | `lib/machine.rs:13-100` |
| K29 | `durable::PublishStorage`, `publish_atomic` | the order write, sync, rename, sync directory | `lib/durable.rs:39-60` |
| K30, K31 | `durable::FakeFs`, `SharedManualClock` | fakes, in every build | `lib/durable.rs:94`, `:233` |
| K32 | `testing::{SeedRng, check_contract_law, …}` | seeded samples for tests | `lib/testing.rs:13-117` |
| K33 | `cap::testing` and the seeded or fake constructors | fakes, only with `test-support` | `lib/cap.rs:1497` |
| K34 | Features `entropy`, `identity`, `dir-fd`, `serde`, `test-support` | fewer dependencies | `crates/tauten/Cargo.toml:10-21` |

### The layers, and what passes between them

```
user's source ──uses──> U1 library, U2 macros ──calls──> tauten-pool-kernel ──proved in──> U12
     │                        │ markers, paths
     └──compiled by── U4 driver ──facts──> U5 rules <──policy── U6, U7, U8
                              │                 └──calls──> tauten-analyzer-kernel ──proved in──> U12
                              └── U14 emit-lean ──Lean──> the project's own proofs (U11, U13)
user's kernel crate ──Charon, Aeneas──> U11 ──> the project's own proofs
```

Three routes cross from user code to a verdict: a marker or path that a rule knows, a call into a proved
kernel, and a translation to Lean. They do not read each other's results, with one exception: `advise`
looks for files in `proofs/Extracted/`. The pairings, one by one, are in
[joins.md](world-inventory/joins.md): 23 with user code (J1–J23), 11 between tauten's own parts (J24–J34),
and 11 that a document states and the code lacks (MJ1–MJ11).

## A. Entities

| id | Entity | Definition | Code type | Prose | In |
|----|--------|------------|-----------|-------|----|
| N1 | Workspace | Cargo members and their targets | `CargoMetadata`, `an/deps.rs:46` | `docs/RULES.md:132` | both |
| N2 | Compilation unit | one compilation of a target in one run of Cargo | `Unit`, `an/coverage.rs:69` | `docs/RULES.md:140` | both |
| N3 | Definition | function, type or module, by `DefPathHash` | `DefKey`, `crates/tauten-facts/src/lib.rs` | `proofs/TRUST.md:67` | both |
| N4 | Fact file | what the driver saw in one unit; outlives the run | `CrateFacts` | `proofs/TRUST.md:99-104` | both |
| N5 | Marker | a `doc(alias)` on an item | `attrs`, `drv/extract.rs:655` | `docs/ADOPTING-2.0.md:234` | both |
| N6 | Component | named set of module patterns with a budget | `ComponentConfig`, `an/config.rs` | `docs/ADOPTING-2.0.md:185` | both |
| N7 | Effect | one of eight bits: `fs.read`, `fs.write`, `net`, `clock`, `env`, `process`, `unsafe`, `ffi` | `an/effects.rs:20-40` | `docs/ADOPTING-2.0.md:49` | both |
| N8 | Catalog | table from path to effect | `an/effects.rs`, text match | `proofs/TRUST.md:77` | both |
| N9 | Capability | a value that gives access to one part of the system | K11–K22 | `docs/MIGRATING-2.0.md:42` | both |
| N10 | Startup item | the place where capabilities are made | `an/startup.rs:455` | `docs/RULES.md:47` | both |
| N11 | Policy | the configuration | `V2Config` | `docs/ADOPTING-2.0.md` | both |
| N12 | Lock | recorded effects or shapes | `EffectsLock`, `PersistedLock` | `docs/RULES.md:40`, `:49` | both |
| N13 | Ratchet | recorded counts that may only shrink | `StructureRatchet` and three more | `docs/ADOPTING-2.0.md:181` | both |
| N14 | Finding | rule, severity, label, place | `Diagnostic`, `an/lib.rs` | `docs/RULES.md` | both |
| N15 | Label | proved-under-assumptions, compiler-mir, heuristic | `ClaimBasis`, `an/lib.rs:53` | `docs/RULES.md:7-15` | both |
| N16 | Kernel function | pure Rust that is translated and proved | two kernel crates | `proofs/TRUST.md:10` | both |
| N17 | Extracted Lean | the committed translation | `proofs/Extracted/` | `proofs/TRUST.md:3` | both |
| N18 | Claim | a kernel function with its theorems | `ClaimSpec`, `Calibrate.lean:39` | `AGENTS.md` | both |
| N19 | Assumption | a named condition of a theorem | `@[tauten_assumption]`, `Assumption.lean` | `proofs/TRUST.md:106` | both; tauten's own proofs do not use the attribute |
| N20 | Ring | layer of crates, 0 to 4 | none | `skills/rust-architecture/SKILL.md:20` | prose only |
| N21 | Receipt of a proof run | a record tied to a commit | none | `docs/archive/` | prose only |
| N22 | Adopter | a project that uses tauten | none | `docs/rfcs/`, #309 | prose only |

## B. Outside actors

| id | Actor | What it can change, and when | What tauten does today |
|---|---|---|---|
| A1 | An agent that wants green: edits policy | budget, `exempt_types`, `exclude_files`, `warn_only`, `strict_ambient = false` | Nothing compares a policy with an earlier one. Ratchets refuse growth without `--allow-increase` (`cli:632-691`), and nothing limits who passes the flag |
| A2 | The same: edits markers | adds `#[startup]`, removes `#[must_finish]` or `#[persisted]` | No rule notices a marker that went away. The skill forbids marking a helper as startup (`SKILL.md:41-42`) |
| A3 | The same: re-records | `--record` for either lock | Overwrites, without a check of growth (`cli:1656-1667`, `:1869-1877`) |
| A4 | The same: writes facts | a fact file by hand | "whoever can write to the facts directory can write a passing verdict" (`proofs/TRUST.md:102-103`) |
| A5 | The same: writes the proof script | `proofs/gate.sh` | `proofs` trusts its exit status; no calibration line is a pass (#334; PR #351 open, and it says a printed summary still passes) |
| A6 | A new rustc nightly | paths, MIR, private interfaces | One nightly is pinned (`rust-toolchain.toml:3`, `cli:350`). A new lowering of indexing was the cause of #274; PR #332 added tests per lowering |
| A7 | A new Charon, Aeneas or Lean | the translation, the models of library functions | The image is pinned by digest in `docker/Dockerfile` and by tag in the workflows (#306). A changed translation fails the comparison (`proofs/gate.sh:42`) |
| A8 | Cargo | which targets it compiles; what it holds for fresh, by time | Members come from `cargo metadata`, units from Cargo's messages; a gap is an error (PR #321). Old file times are a documented gap with tests (`proofs/TRUST.md:144-151`) |
| A9 | Another checkout's or version's facts | the facts directory | Refused, exit 1 (`docs/RULES.md:125-130`; tests in `crates/tauten-driver/tests/check_fails_closed.rs`) |
| A10 | CI that keeps a build directory | old results | A rule in prose, "Nothing enforces this" (`docs/RULES.md:153-158`). Strop keeps a Docker volume for it, Gripsack a build cache that it re-times by content (T3) |
| A11 | A library of another crate | effects tauten does not know | Counted as none; listed in JSON for pure components (#276, #304) |
| A12 | Adopter configuration that does not match the code | dead components, misspelt keys | Refused, exit 2 (`docs/RULES.md:116-121`) |
| A13 | A library newer than the checker | capability types the checker does not know | "not guaranteed" (`docs/ADOPTING-2.0.md:232-237`). Nothing compares the two versions |
| A14 | Another thread or a reused value at run time | state between a read and a commit | `StateCell` refuses a changed cell; a change through `Cell`, a lock or an atomic is not noticed (`proofs/TRUST.md:121-122`) |
| A15 | A kill or power loss during a file write | temporary files, order of writes | K12 and K29 sync, then rename. What a real kill leaves was not looked for |
| A16 | GitHub CI, and the project's own Buildbot | whether a release was gated | Releases wait for the Buildbot, where tauten is not enrolled (`AGENTS.md`, #343). GitHub's workflow still publishes on a tag (`release.yml`) |

## C. Verbs

**C1. As shipped** (`cli:81-128` for the list). All read the workspace, the configuration and, except with
`--no-extract`, run Cargo and write facts below `target/tauten-v2`. Exit 0, 1 on findings or refusal, 2 on
usage or configuration, 101 from Cargo.

| id | Verb | Writes besides facts | Emits | Changes or observes | Exit 0 means |
|---|---|---|---|---|---|
| V1 | `extract` | — | fact files | observes † | compiled |
| V2 | `check` | — | findings | observes † | no error finding |
| V3 | `audit` | — | unsafe and `extern "C"` report | observes † | no `TAU-U003` (`cli:1632`) |
| V4 | `effects` | with `--lock --record` the lock | effects per component | both | no `E001`, `E003`; with `--lock` no `E002` |
| V5 | `startup` | `--write-ratchet` | ambient sites | both | no finding of its rules |
| V6 | `persisted` | `--record`, `--write-ratchet` | shapes | both | no finding of its rules |
| V7 | `modules` | `--write-ratchet` | cycles, boundaries | both | no finding of its rules |
| V8 | `structure` | `--write-ratchet` | hotspots | both | no finding of its rules |
| V9 | `advise` | — | hints | observes † | nothing: 0 once facts are loaded |
| V10 | `init` | `--write`: the configuration | starter configuration | both | written or printed |
| V11 | `init --agent-guide` | — | a fixed table (`cli:693-716`) | observes | printed |
| V12 | `emit-lean` | Lean files in `--out-dir` | count | changes | at least one file |
| V13 | `proofs` | what the script writes | the script's output, one line | both | script exit 0 and no failing calibration line |
| V14 | `proofs extract` | `proofs/Extracted/`; nothing with `--check` | differences | both | written, or equal |
| V15 | `split-lean` | split files; nothing with `--check` | differences | both | every declaration kept |

† writes the facts directory. Not part of the command: `xtask` (6 subcommands), `referee.py`, `reader.py`,
`alloy-capped`.

**C2.** *In prose, not shipped:* `cargo tauten ci` (#307), `cargo tauten alloy` (#285), `cargo tauten
bounded` (superseded RFC), `TAU-K001`, `K002`, `S060`, `A101`–`A106`, `#[critical_driver]`,
`#[exhaustive]`, `#[alloy]`, `#[linear]`, `FlockDir`, `Pidfd`, `UnixSocketCap`, `stage_atomic` (draft RFCs
of 2026-12-31; frozen, `docs/ROADMAP.md:14`). *Shipped, not in prose outside `--help`:* `--check-record`
appears in no 2.x guide and not in `--help`, and neither do
`--script`, `--update` and `--out-dir` in `--help`; `TAUTEN_DRIVER_BIN`, `TAUTEN_DRIVER_TOOLCHAIN` (`cli:46`,
`:349`) were found in no guide.

**C3. Where prose and code disagree.** All `[read]`; none reproduced.

| id | Prose says | Code does | Filed as |
|----|------------|-----------|----------|
| X1 | `#[requires]`, `#[ensures]` are "static-only" (`README.md:48`) | run-time assertions (macros `:394-408`) | #363 |
| X2 | `test-support` gates `FakeFs`; `TAU-S051` bans it and `SharedManualClock` (`crates/tauten/Cargo.toml:12`, `cli:701`) | no `cfg`, no pattern (`an/startup.rs:31-45`) | #361 |
| X3 | `emit-lean` is for `#[tauten::pure]` (`docs/MIGRATING-2.0.md:57`) | the attribute is not read (`drv/pure_lean.rs:110-155`) | #363 |
| X4 | `TAU-A008` enforces `Stamped` (`cli:707`) | no rule reads it | #363 |
| X5 | `HttpEndpoint` for HTTP I/O (`cli:700`) | sends nothing (`lib/cap.rs:961-1018`) | #363 |
| X6 | "Any nested local ADT mutation now triggers `TAU-P001`" (`docs/ADOPTING-2.0.md:138`) | names and types only, no serde attributes (`crates/tauten-facts/src/lib.rs:423-433`) | #362 |
| X7 | `publish_atomic` with `WriteDir` is under `E001` and `S050` by the guide and help texts (`cli:701`, `an/effects.rs:1603`) | the call has no effect bits and is not listed as unknown (`an/effects.rs:853`, `:1366-1369`) | #364 |
| X8 | README: facts "v4", 22 theorems, 19 claims (`:45`, `:52`, `:61-63`) | 5, 27, 20 | #363, #305 |
| X9 | `ConformanceHarness`, `sample_u64_range` (`lib/machine.rs:5`, `lib/testing.rs:7`) | no such names | #363 |
| X10 | the Lean package is taken at `v0.12.0` or `v2.0.3` (`lean/tauten-machine/README.md:23`, `lakefile.toml:11`) | 2.11.1 is released | #363 |
| X11 | the command line's header lists 11 rules (`cli:7-8`) | 22 | #363 |
| X12 | `TAU-E001` and `M002` are `compiler-mir` until #300, by decision (`docs/RULES.md:20-22`) | printed as proved-under-assumptions | #348 |
| X13 | the local gate runs in `tauten-lean:v2.0.3` (`compose.yaml:12`) | CI uses another image | #306 |
| X14 | the agent guide gives `PREDICATE_LEAN` as what ties a refined type to Lean (`cli:705`) | only tests read it | #308 |

## D. Composition

| id | Producer | Consumer | Documented at | Tried? |
|---|---|---|---|---|
| P1 | `check` | `effects --no-extract --lock`, `persisted --no-extract` | `docs/ADOPTING-2.0.md:79` | not run; Collet's CI does it with `persisted --no-extract --lock`, which `main` refuses and 2.11.1 does not ([doc], `docs/ADOPTING-2.0.md:65`, PR #321) |
| P2 | `persisted --record`, `effects --lock --record` | `check`, `effects --lock` | `:135`, `:209` | not run |
| P3 | `--write-ratchet` | the matching rule | `:99`, `:119`, `:154`, `:164` | not run |
| P4 | `init --write` | `check` | `:35-36` | test in `tests/init_and_proofs.rs` [read, not run] |
| P5 | `init --agent-guide` | the project's `AGENTS.md` | `:175` | all four adopters hold a version of the table |
| P6 | `proofs extract` | the project's `gate.sh`, then `proofs` | `:256-273` | Strop's gate does it |
| P7 | Aeneas | `split-lean` | `:259` | test `v27_split_lean_cli_split_check_and_narrow_imports` |
| P8 | `emit-lean --predicates-only` | the project's Lean | `:274-281` | Collet does it (`proofs/emit.sh`) |
| P9 | `refined`, `requires`, `ensures` | P8 | `:277-279` | test in `tests/pure_lean_emit.rs` |
| P10 | Library `2.x` | checker `2.y`, `x ≤ y` | `:232-237` | not run |
| P11 | `alloy-capped` | `referee.py` | referee README `:42` | not run |
| P12 | Objective check (step 3) | test on the binary (step 5) | `skills/project-flow/references/flow.md` | once, Collet O1 [doc] |
| P13 | `check --json` | a project's own test of the gate | none | Gripsack compares it with nine planted findings (`scripts/tauten_planted.py`) |

## E. Refusing states

tauten stops without a verdict:

| id | State | Reached by | Way out offered | By hand | Issue |
|---|---|---|---|---|---|
| R1 | No, empty or unknown configuration | a fresh project, a misspelt key | `--no-config` if there is no file; the message names the key | edit | #299, `fixed in 7dc1825`; not released |
| R2 | A component matches nothing | a renamed module | the message names it | edit | as R1 |
| R3 | Facts missing, stale, foreign, or of another version | `--no-extract`, a shared directory | extract again | delete the directory | as R1 |
| R4 | A member was not compiled | `-- --exclude`, `-p` | none for `check` | drop the argument | as R1 |
| R5 | The facts directory is locked | another run | waits; exit 1 if it cannot lock | — | — |
| R6 | `proofs` finds no script | no `gate.sh` or `run.sh` | `--script` | write one | — |
| R7 | `split-lean` would lose a declaration | a form it does not parse | refuses | — | #263, closed |
| R8 | The configuration exists | `init --write` again | `--force` | — | — |

tauten refuses the user's code or files:

| id | State | Way out offered | Issue |
|---|---|---|---|
| R9 | An error finding | help text; for many rules a ratchet or an exemption | — |
| R10 | `TAU-I001`, a reference that does not resolve | rebuild; no exemption | #298, `fixed in 4cbd4bd` |
| R11 | Lock drift | `--record` | — |
| R12 | A ratchet that would grow | `--allow-increase` | #252, closed |
| R13 | A ratchet entry higher than the code needs | `--write-ratchet` | — |
| R14 | Library: a stale or foreign stamp, a dead handle, a value outside its predicate, a path outside the root | an error value | #273, `fixed in a2cad4f`; #339 open |
| R15 | No release | enrolment in the Buildbot | #343 open |

## F. Converging verbs

| id | Verb | Claims | Where |
|---|---|---|---|
| C1 | `--record`, `--write-ratchet` | the next comparison is equal | `docs/ADOPTING-2.0.md:209` |
| C2 | `check` | the same code gives the same findings, whatever the optimisation | `docs/RULES.md:90-94`; test `the_profile_does_not_change_the_findings` |
| C3 | `proofs extract` | `--check` after it finds no difference | `docs/ADOPTING-2.0.md:258` |
| C4 | `split-lean` | no declaration lost or changed | its own text: "fail-closed conservation-checked parser (not Lean-proved)" |
| C5 | ratchets | counts only shrink; the decision is proved for `ratchet_check` | `proofs/TRUST.md:29-33` |
| C6 | referee | two runs on one model give the same report | its README `:232` |
| C7 | `StateCell::commit`, `publish_atomic` | a refused or failed call leaves the old value or file | example tests in `library_primitives.rs`, `durable.rs` |

## G. Evidence for each menu entry

#### Safety
Ingredient present: yes, with the harm read as a wrong green (N4, N14; A1–A11).
Failures in the history it would have caught:
  - a stamp of one cell was accepted by another (#96 in 0.4.0, lost in 2.0, #273). `fixed in a2cad4f`; fault still in code: no. [doc]
  - `deny_indexing` reported nothing on slices and arrays (#274). `fixed in f182028`. [doc]
  - a run that had not seen the workspace was green (#299). `fixed in 7dc1825`. [doc]
  - definitions were joined by printed path, and edges were lost (#298). `fixed in 4cbd4bd`. [doc]
  - effects in a pure component through `rustix` (#256), an early `return` past `#[ensures]` (#245). closed. [doc]
  - a wrong green that is open: T4.
Evidence that exists:
  - proved for the kernel functions of U12, under the assumptions in `proofs/TRUST.md:59-104` [read]
  - example tests: 88 in `crates/tauten-driver/tests/`, among them tests that pin gaps, `gap_…` [read, not run]
  - none for the step from source to facts beyond those tests

#### Controllability
Ingredient present: yes (R1–R15).
Failures in the history it would have caught: #252, a ratchet raised silently (closed); #272, a package refused both listed and unlisted (closed). [doc]
Evidence that exists: example tests, `check_fails_closed.rs`. No argument that every refusal has a way out.

#### Faithfulness
Ingredient present: yes: source, policy and facts change outside the tool (A1–A3, A8, A9).
Failures in the history it would have caught: #299 stale facts (`fixed in 7dc1825`); #362, a changed serde attribute, and A2, a removed marker: fault still in code: yes [read].
Evidence that exists: example tests for changed files and foreign facts; a documented list of what is outside the run (`proofs/TRUST.md:129-151`).

#### Closure
Ingredient present: yes (P1–P13, and every row of the joins file).
Failures in the history it would have caught: #237, markers were stripped before the driver saw them (closed); #264, minting a capability counted as using it (closed); #228, `emit-lean` succeeded with no files (closed); #361, #364 open.
Evidence that exists: example tests that compile the library and run the driver on it, `marker_proc_macros_survive_into_after_analysis_without_toml_duplication` (`sovel_checks.rs:334`). No test goes over all constructs.

#### Idempotence and determinism
Ingredient present: yes (C1–C7).
Failures in the history it would have caught: findings that depended on the build profile, `fixed in f182028`. [doc]
Evidence that exists: example test for five profiles; none for `--record` twice.

#### Coverage
Ingredient present: yes: the classes are all rules, all lowerings of an operation, all ways to reach an effect.
Failures in the history it would have caught: #274; #256; #318 (open).
Evidence that exists: one test per lowering of indexing and panics (`panic_lowerings.rs`, 16 tests). Rules without an end-to-end test: `E002`, `E003`, `S051`, `P002`, `M001`, `M003` (`docs/RULES.md:36-59`, #302).

#### Minimality
Ingredient present: no current removal. `emit-lean` and `proofs extract` both translate Rust to Lean; the retirement of the first is an open direction (#308).
Evidence that exists: argued, `docs/v2/pure-lean-benchmark.md`.

## H. Recurring concerns that fit no entry

| id | Concern | Where it shows |
|---|---|---|
| H1 | A fix of 0.x that the rewrite lost | #273 (stamps), #333 and #336 (`refined`), #334 (zero claims), #362 (serde attributes), #262 (dependency lists) |
| H2 | The same list kept by hand in two or more places | rule tables (#302), library types in `effects.rs:866-949` and `:1098`, minters, fakes, audited theorems (#301), the agent guide (#289) |
| H3 | False findings that lead to a wider policy | #226, #230, #234, #251, #258, #267 (closed) |
| H4 | tauten is not checked by tauten | no `tauten.v2.toml` in the repository (#303) |
| H5 | A label copied into an adopter's own text as more than it says | #300 quotes one |
| H6 | Each adopter writes its own runner | #307; T3 |

## I. Strong statements in the project's own documents

| id | Statement | Where | What backs it |
|---|---|---|---|
| S1 | "Lean-proved generational `Pool<T>`" | `lib/lib.rs:6` | proved for the five slot functions of the kernel, four of which `Pool` calls; example tests for `Pool` itself |
| S2 | "unforgeable narrow capabilities" | `lib/lib.rs:3`, `README.md:49` | checked by the compiler: private fields. Public constructors; `TAU-S050` if the boundary is on |
| S3 | "Every verdict carries a label" | `README.md:11` | all but `TAU-E002` (`docs/RULES.md:20`) |
| S4 | "heuristic (advisory warnings that never block CI)" | `README.md:14` | argued: `check` exits on errors only |
| S5 | "no direct effect is lost" | `docs/RULES.md:39` | proved for `propagate` (`propagate_spec`), for the facts it is given |
| S6 | "unforgeable generative `Brand<'id>`" | `lib/brand.rs:54` | checked by the compiler, per `with_brand` call; two vectors of one brand accept each other's ids (PR #360) [doc] |
| S7 | "atomic crash-safe" `WriteDir::write` | `cli:701` | example tests; the order of calls is argued |
| S8 | "never alters your return type; works on `async fn`, `const fn`, and `impl Trait`" | `docs/ADOPTING-2.0.md:244` | example tests, `library_primitives.rs` |
| S9 | "using only Lean's three standard axioms" | `proofs/TRUST.md:5` | checked in the gate for the 27 listed theorems |
| S10 | "Nothing enforces this" (fresh CI directory) | `docs/RULES.md:157` | its own statement |
| S11 | "directly extractable to Lean 4 via `emit-lean`" (`Machine`) | `lib/machine.rs:12` | none found |
| S12 | library `2.x` with checker `2.y ≥ 2.x` "is supported" | `docs/ADOPTING-2.0.md:232` | argued |

## J. Earlier verdicts, recorded as claims only

- `models/relational/TautenVerifier.als` and 13 mutants: "13/13". Its documents carry a banner "Not
  evidence"; no gate runs it (#288).
- `docs/basis/`: "7 PASS, 4 PARTIAL, 9 FAIL" for 2.11.1, by hand-written tables.
- `docs/model/the-model.md`: eight axioms and a theorem about the limits of each tool.
- An audit of 2027-01-01, written up in #298–#310; the issues were used to find things here.
- `docs/v2/flux-smt-spike.md`: no Flux or Z3 in 2.0; parked in #30.
- `docs/v2/pure-lean-benchmark.md`: `emit-lean` against Aeneas on one Writfold crate.

## K. Not confirmed

- That #361, #362 and #364 behave as read: a fixture each settles it.
- Whether `emit-lean` translates an impl of `Machine::step`: one run on a fixture.
- R5: what a user sees while another run holds the directory.
- C1 and C3: no test found that records twice or extracts twice.
- Whether serde attributes can still be read from the compiler when the driver runs (#362).
- Every `[doc]` line in G; each rests on an issue or the changelog.
- Whether any adopter's `check` is green on `main`. PR #313 and #321 state numbers from disposable copies.

## T2. The 2.0 rewrite: what was meant to work together

Sources: the accepted RFC `docs/rfcs/2026-12-28-v2-clean-slate-architecture.md` ("RFC" below), the
changelog of 2.0.0, `docs/MIGRATING-2.0.md`, `docs/ADOPTING-2.0.md`, the RFC on guided adoption of
2026-12-30, and the blueprint `skills/algebraic-architecture/references/tauten-v2-blueprint.md` at
`1bf6454`, since removed.

**Sentences that state the pairing.**

1. RFC `:36`: one milestone holds "MIR closure/trait-object capability capture tracking …,
   `#[must_finish]` linear completion …, and a narrow `#[tauten::startup]` boundary".
2. Changelog `:672-675`: "Narrow `#[tauten::startup]` boundary (`TAU-S050`) and anti-forging ban on
   test/mock constructors in production (`TAU-S051`), paired with unforgeable narrow capabilities".
3. Blueprint `:8`: "Reach for the matching `tauten` primitive instead of plain `std` patterns", over a
   table whose third column is "Enforced by". The agent guide prints the same table (`cli:696-698`).
4. Guided adoption `:23-28`: the checks run by themselves, "but the user-space library … remains opt-in.
   As a result, agents default to plain stdlib Rust … until manually audited." `:40-41`: "make
   `tauten::cap` the default path of least resistance for new code".
5. `docs/ADOPTING-2.0.md:167`: "New I/O code outside `#[tauten::startup]` is then steered automatically
   toward `tauten::cap`".
6. `docs/ADOPTING-2.0.md:234-237`: paths and markers are "additive"; "newly added capability types are
   recognized only by" a checker of that version or later.
7. RFC `:43`: in 0.11.0 the library was 2,389 of 39,166 lines, "with 0/4 adopters depending on them".
8. RFC `:46`: "Spend Lean proofs strictly on reusable domain/protocol kernels (`Tauten.Machine`,
   `Tauten.Durable`, `Pool<T>`) and the small v2 graph-propagation kernel".

No document of the rewrite describes the two layers as a whole, or lists the pairings as such; the table in
3 is the nearest. [read, in the sources named above]

| | Pairing | Joins |
|---|---|---|
| **Intended and built** | startup and capabilities; capability capture; fakes of `cap`; `must_finish`; guards across `.await`; persisted shapes; purity per item; component budgets; `Pool` and its kernel; contracts into `emit-lean`; the analyzer's kernels | J1–J11, J12, J15, J17, J20 |
| **Intended, built in part** | stamps: type and proof, no check (J13). Conformance: RFC `:38` says "auto-generated `Machine` driver conformance harnesses"; the derive is an empty impl and the user writes the `WorldDriver` (J22). `Brand`: a type, and no rule was planned in the RFC | J13, J22 |
| **Intended, not built** | `Tauten.Durable` packaged (RFC `:33`, `:46`): 0.12.0 had the proof (`proofs/Tauten/Durable.lean`); 2.0.0 dropped it, the package has no such module, and a search for "Durable" in `lean/` and `proofs/` finds nothing; `durable` has tests. The Lean side of `Machine`: nothing ties the trait to `TautenMachine` (MJ6). A consumer of `PREDICATE_LEAN` (MJ7). `FakeFs` under `TAU-S051` (MJ2). Flux/Z3: tried, parked (#30). "Clean Lean" from `refined` with a proof about the run-time check: a model only | MJ2, MJ6, MJ7 |
| **Built and never stated** | the alias written by hand works as the marker; `#[startup]` also exempts from `TAU-U004` (stated in `docs/RULES.md:46`, not in the rewrite's own texts); modules pass `startup` and `pure` to their contents; `advise` reads `proofs/Extracted/`; `Environment` has no effect, `StagedWrite` is not a held capability | J3, J4, J21 |
| **Stated later, as drafts** | `critical_driver`, `exhaustive`, `linear`, `alloy`, and `must_finish` on library types | MJ8–MJ11 |

## T3. What adopters use

Read at `origin/main` of each: Gripsack `aa1d4cd1`, Strop `d0c35bc25`, Tympan `d5e2e129`, Collet
`c7d0876`. Counts are lines that match a text search in `*.rs`, tests included, so they are approximate.

| | Gripsack | Strop | Tympan | Collet |
|---|---|---|---|---|
| Checker and library version | 2.11.0 | 2.11.1 | 2.10.0 | 2.11.1 |
| Library features | `serde`, `dir-fd`, `entropy`, `identity` | `serde`, `entropy` | `serde` | none |
| Components (with empty effects) | 22 (18) | 29 (22) | 15 (14) | 15 (9) |
| with `allowed_deps` / `external_deps` | 22 / 22 | 10 / 29 | 13 / 15 | 15 / 0 |
| `strict_ambient` | on | on; off for one component | on | on, ratchet of 43 items |
| `require_boundary_annotations` (`P002`) | on, 4 exempt | on, 1 exempt | on, 1 exempt | on |
| `require_component_coverage` (`M003`) | on | off | on | on |
| `deny_panics` / `deny_indexing` | on / off | on / off, ratchet of 5 items | on / off | on / on |
| Complexity, nesting, file limits | 30, 5, 600 | 30, 5, 750 | 40, 4, 450 | 20, 4, 500 |
| Shapes in the persisted lock | 8 | 64 | 3 | 82 |
| Effects lock | no | yes | yes | yes |
| Proof route | `proofs extract`, Aeneas | `proofs extract`, Aeneas | own script, Aeneas | hand-written Lean, `emit-lean` |
| Claims in the inventory | 179 names | 175 names, and a second audit | 66 claims, 1,078 theorems audited, by its own record of 2.10.0 | 132 theorems, and 19 on emitted predicates |
| Lean modules of `TautenMachine` | Calibrate, Machine | Calibrate | Calibrate, Total, Alloc, Assumption, Machine | Calibrate |
| How `check` is run | image build, cached directory | Docker, kept volume | Docker, directory of the worktree | GitHub Actions, fresh |
| Test that the gate is live | nine planted findings | not found | not found | not found |

**Constructs.** Lines with the attribute, or files that use the type.

| Construct | Gripsack | Strop | Tympan | Collet |
|---|---|---|---|---|
| `refined` | 4 | 10 | 7 | 17 |
| `startup` | 3 | 4 | 4 | 22 |
| `persisted` | 5 | 64 | 3 | 82 |
| `pure` | 141 | 5 | 23 | 0 |
| `must_finish` | 1 | 5 | 0 | 4 |
| `ensures` / `requires` | 0 / 0 | 3 / 0 | 3 / 1 | 0 / 0 |
| `ReadDir`, `WriteDir`, `StagedWrite` | 0 | 0 | 2 files | 0 |
| `ReadDirFd`, `WriteDirFd`, `EntryName` | 4 files | 0 | 0 | 0 |
| Clocks | 13 files | 21 files | 0 | 0 |
| `Subprocess`, `Entropy` | 1 file each | 2 files each | 0 | 0 |
| `Environment`, `Identity` | 2 files, 1 file | 0 | 0 | 0 |
| `Brand`, `BrandedVec` | 0 | 1 test | 1 file, production | 0 |
| `Pool`; `StateCell` with `Marked` | 0 | 1 test each | 0 | 0 |
| `Machine`, `WorldDriver`, `Conform` | 0 | 2 test files | 0 | 0 |
| `publish_atomic`, `FakeFs` | 1 test | 0 | 0 | 0 |
| `SharedManualClock` | 1 test | 1 test | 0 | 0 |

**Used by none of the four:** `non_suspendable`; `ReadStream`; `HttpEndpoint`; `read_stream_bounded`;
`tauten::testing`; the fakes of `cap` with `test-support`; the type name `Stamped`;
`[effects.extern]`; `[protocol].must_finish` and `.non_suspendable`; the modules and persisted ratchets;
`emit-lean` without `--predicates-only`.
**Used in production by none:** `Pool`, `StateCell`, `Machine`, `publish_atomic`.
**Used by one:** `emit-lean` and the referee (Collet), `requires` (Tympan), `audit` in a gate (Tympan), a
planted-violation test (Gripsack).
Collet uses no capability type: its system calls are its own ports, under a ratchet.
Strop's `strop-host/src/cap/files.rs:3` says why it does not use `ReadDir` and `WriteDir`: they "are
confined to one root".
Kani (Gripsack) and loom (Strop) are run outside tauten.

## T4. Known failures and open decisions

**What a green result does not cover today.**

| Green result of | Does not show | Issue |
|---|---|---|
| `check`, `E001` | that effects reach every caller is proved | #300 |
| | effects through a function passed by name, a type argument, `dyn`, `Drop`, `LazyLock`, an iterator adapter | #318 |
| | effects of unknown external crates, and through function pointers | #276, #304 |
| | `publish_atomic` with a `WriteDir` | #364 |
| | terminal control apart from processes | #275 |
| `check`, `U004` | overflow, division, panicking library functions | #340, #341 |
| | `assert!`; the inside of the crate's own macros | #345, #346 |
| `check`, `M002` | the crate that the source names, where an item is re-exported | #344 |
| `check`, `P001` | serde attributes | #362 |
| `check`, `S051` | `FakeFs`, `SharedManualClock` | #361 |
| `check`, any | build scripts, tests, doc tests, code behind other features (`proofs/TRUST.md:129-142`); drift of the effects lock | #307 for the lock |
| `effects --lock` | an effect hidden by a library and binary of one name | #319 |
| `proofs` | that any claim was checked | #334 |
| calibration | that a theorem says enough; that every theorem is listed | #301 |
| a proof about a kernel | that the shipped code calls the kernel | #277 |
| | behaviour with interior mutability in the kernel crate | #354 |
| a theorem over `emit-lean` output | anything about machine integers | #308 |
| tauten's own gate | lints, format, tauten on itself, mutation of the Rust code; that publishing waits for the gate; that a failed build leaves ratchets alone | #303, #338, #337 |
| the library's types | a handle of another pool; `Default` on a refined type; inner mutability | #339, #333, #336 |
| the referee | seven kinds of clause or model it does not measure | #325–#331 |

Open pull requests for three of them: #342 (#333, #336), #351 (#334), #360 (#339).

**Open decisions of the owner.** #310 lists the questions; the answers of 2027-01-01 are in
`docs/OWNER-DECISIONS.md`. Still open in the text read: the RFC questions in #342, #351 and #360; whether to
retire `emit-lean` (#308); acceptance of the three draft RFCs of 2026-12-31 (#290); method questions (#358);
Go for tools (`docs/OWNER-DECISIONS.md`, open item 7). Decided and not built: labels (#348), re-exports
(#344), `assert!` (#345), macros (#346), `x[..]` (#347), the next major version (#349).

## T5. Kinds of guarantee tauten states anywhere

79 kinds, each with where it is stated, what backs it and its label, in
[claims.md](world-inventory/claims.md) (G1–G79). By subject:

| Subject | Ids | Backed by a shipped command or gate | By text only | Draft or dead |
|---|---|---|---|---|
| A function or a value | G1–G14 | proof, calibration, axioms, extraction drift, totality, refined values, contracts | proof of a hand-written model, bit-precise bounds, geometry and timing | SMT refinement |
| The code of a crate | G15–G30 | effects, startup, confinement, fakes, dependencies, panics, unwinding, size, ratchets, completeness of a run | rings, planted violations | — |
| Obligations, time, state | G31–G44 | must-finish, guards, stamps, handles, brands, step machines with crashes, file publication | one suite for fake and real, interleavings, threads | fairness |
| Stored bytes and input | G45–G48 | shape locks, known boundaries | agreement of two readers, round trips | — |
| The world around a tool | G49–G62 | the referee's measurement (G58) | the seven objectives, a drawing law as an example, limits, replay | model and code in step, routed kernels, a completeness basis |
| A run, a release, a document | G63–G68 | CI, hashes, pins | decisions, the trust page | cost |
| Claimed in 0.x | G69–G79 | — | — | receipts, badges, inheritance, subsumption, evidence that borrows, declared effects, mutation of tests, generated files, overflow, style, scenarios |

**Labels in use.** The tool prints three: proved-under-assumptions, compiler-mir, heuristic. The flow has ten
words for evidence ([flow.md](../skills/project-flow/references/flow.md#words-for-evidence)), one of them
pending (#358). `bounded` and `tested` were badges of 0.x and have no counterpart in the tool's output. No
document maps the three labels to the ten words; the flow names `cargo tauten check` only under "checked by
the compiler".

## T6. What was removed

In [removed.md](world-inventory/removed.md). Within 2.x no subcommand, rule code or public library type was
removed; 17 behaviours and files were. The 2.0 rewrite dropped, without a successor: the proof records and
their freshness, the proof template and project scaffold, test mutation, the image with Kani and TLC,
`Evidence` and `Permit`, and 27 of 45 rules. Eight rule codes of 0.x now name another rule.
