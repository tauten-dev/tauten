# Kinds of guarantee tauten states anywhere

Part of the [world inventory](../world-inventory.md); read at `71ab0b7`, nothing run. Every distinct kind of
claim found in rule labels, documents, doc comments, templates, skills and, for what was removed, the 0.x
sources. It lists what is claimed. Whether a claim holds is in [the main document](../world-inventory.md),
sections C3, I and T4. The products' own guarantees are in `docs/world-inventory/products.md`, written
separately.

"Machinery": what backs the kind today. "Label": the word that goes with it in tauten's output or in the
flow's [words for evidence](../../skills/project-flow/references/flow.md#words-for-evidence); "—" if none.
Status: **R** run by a shipped command or gate; **T** text that tells a project what to do itself;
**D** draft or dead document; **X** removed, in 0.12.0 or before.

`obj` is `skills/project-flow/references/objectives.md`, `flow` is `flow.md` beside it, `arch` is
`skills/rust-architecture/SKILL.md`, `lean` is `references/lean-and-aeneas.md` below it, `model` is
`docs/model/the-model.md`.

## About a function or a value

| id | The claim | Stated at | Machinery today | Label | |
|---|---|---|---|---|---|
| G1 | A decision function gives the specified result for all inputs | `proofs/TRUST.md:10-57`; `arch:54` | Charon, Aeneas, Lean; `proofs/gate.sh` | proved for the kernel function F under assumptions A | R |
| G2 | A function is total: it returns, without panic or overflow | `proofs/Audit.lean` (`propagate_total`); `TautenMachine.Total` | the same; `Total.report` in an adopter's audit | the same | R |
| G3 | The same under a bound on allocation | `TautenMachine/Alloc.lean:37-62` | Lean, hypothesis `SliceFits` or `VecFits` | the same, with the assumption named | R |
| G4 | A hand-written Lean model obeys laws (conservation, round trip, monotonicity), and the Rust agrees on generated inputs | `lean:10-13`; `flow:123` | the project's Lean and differential tests | proved for the model M, tied by differential tests | T |
| G5 | The predicate or contract in the source, as a Lean model over unbounded integers, has a property | `proofs/TRUST.md:186-198` | `emit-lean`, then the project's Lean | "model"; not printed (#308) | R |
| G6 | A value satisfies its predicate from construction on, also after deserialising | macros `lib.rs:74`; `docs/MIGRATING-2.0.md:45` | `#[refined]` at run time; `lit` at compile time | checked by the compiler for `lit`; else — | R |
| G7 | A condition holds on entry or exit | `docs/ADOPTING-2.0.md:244` | `#[requires]`, `#[ensures]`, assertions | — | R |
| G8 | A claim about a function is not vacuous: the theorem fails if the function changes | `proofs/TRUST.md`; `lean`, section 3 | `Calibrate` | `CALIBRATE_SUMMARY … failures=0` | R |
| G9 | A theorem rests only on three axioms | `proofs/TRUST.md:5` | `collectAxioms` in `Audit.lean` | `AXIOMS …` | R |
| G10 | The Lean that is proved is the translation of the committed Rust | `lean:11`; `docs/ADOPTING-2.0.md:258` | `proofs extract --check`, `gate.sh` | — | R |
| G11 | Splitting generated Lean loses and changes nothing | `split_lean.rs` module text | conservation checks in Rust | "fail-closed conservation-checked parser (not Lean-proved)" | R |
| G12 | A bit-precise property of a small function, up to a bound | `arch:55`; `model`, section 5 | none shipped; the project runs Kani | model-checked to size N | T |
| G13 | Arithmetic, geometry and timing properties | `obj:289` | none shipped; property tests, benchmarks, or G1 | property-tested, or as G1 | T |
| G14 | SMT refinement types | `docs/v2/flux-smt-spike.md` | none | — | D |

## About the code of a crate or workspace

| id | The claim | Stated at | Machinery today | Label | |
|---|---|---|---|---|---|
| G15 | A crate, module or function has only these effects | `docs/RULES.md:39`; `docs/ADOPTING-2.0.md:43-47` | `E001`, `#[pure]` | proved-under-assumptions, to be compiler-mir (#348) | R |
| G16 | Effects have not changed since they were reviewed | `docs/RULES.md:40` | `E002`, effects lock | none | R |
| G17 | Access to the system enters at named places only | `docs/RULES.md:47` | `S050`, `cap` | compiler-mir | R |
| G18 | A program reaches only below this root, this origin, these programs | `lib/cap.rs` | confinement in `cap` at run time | — | R |
| G19 | Production code uses no fakes | `docs/RULES.md:48` | `S051`, feature `test-support` | compiler-mir | R |
| G20 | Dependencies between components point one way | `docs/RULES.md:52`; `arch:17` | `M002` | proved-under-assumptions, to be compiler-mir (#348) | R |
| G21 | Only these third-party packages; never those | `docs/RULES.md:54-55` | `M004`, `M005` | proved-under-assumptions | R |
| G22 | Every module has an owner component | `docs/RULES.md:53` | `M003` | compiler-mir | R |
| G23 | Production code contains none of these panics | `docs/RULES.md:66` | `U004` | compiler-mir | R |
| G24 | No exported C function unwinds; where `unsafe` is | `docs/RULES.md:45` | `U003`, `audit` | compiler-mir; `audit` prints none | R |
| G25 | Functions, files and types stay below a size | `docs/RULES.md:56-59` | `C001`–`C004` | compiler-mir, or heuristic with `warn_only` | R |
| G26 | A module cycle is large | `docs/RULES.md:51` | `M001` | heuristic | R |
| G27 | A count of violations only falls | `docs/ADOPTING-2.0.md:181` | ratchets | proved-under-assumptions | R |
| G28 | The layout has rings with a role each | `arch:20-29` | `init`, then G15, G20, G21 | — | T |
| G29 | The tool saw the whole workspace, in this state | `docs/RULES.md:105-149` | refusals of `check` | none: an exit status | R |
| G30 | The gate is live: planted violations are reported | `arch:43-44` | none shipped; a fixture in the project | example test | T |

## About obligations, time and state

| id | The claim | Stated at | Machinery today | Label | |
|---|---|---|---|---|---|
| G31 | An obligation (close, commit, join) is met on every normal path | `docs/RULES.md:42-43` | `R006`, `A020` | compiler-mir | R |
| G32 | A guard does not live across a suspension | `docs/RULES.md:44` | `A008` | compiler-mir | R |
| G33 | A check still holds when it is acted on: a stale or foreign stamp is refused | `proofs/TRUST.md:48-57` | `StateCell`, `stamp_verify` | proved for `stamp_verify`; example tests for identity | R |
| G34 | A handle of a removed slot is refused; two handles are distinct | `proofs/TRUST.md` | `Pool`, its kernel | proved for the slot kernel | R |
| G35 | An id belongs to the scope that made it | `lib/brand.rs:54` | `Brand`, lifetimes | checked by the compiler | R |
| G36 | An invariant holds in every reachable state of a step machine with its world | `Machine.lean:150-209` | Lean, `TautenMachine` | proved for the model, or for F by `rsys_*_of_spec` | R |
| G37 | The same across crashes and restarts | `Machine.lean:479-543` | Lean | the same | R |
| G38 | With a quiet world, the machine finishes within a bound | `Machine.lean:398-440` | Lean | the same | R |
| G39 | The real driver does what the pure step says | `lib/machine.rs:69` | `verify_driver_conformance` over a listed run | example test | R |
| G40 | Publication of a file is atomic and ordered | `lib/durable.rs:1-60`; `cli:701` | `publish_atomic`, `WriteDir::write`, `FakeFs` with planned failures | example test | R |
| G41 | A fake and the real system pass one conformance suite | `arch:56` | none shipped; the project | example test | T |
| G42 | Protocols with interleavings, crashes, retries | `obj:288`; `arch:58` | none shipped; TLA+ and TLC | model-checked to size N | T |
| G43 | Fair progress | `model`, section 5 | none shipped; TLC | — | D |
| G44 | Orders of real threads | `arch:59`; `step-5-build.md:84` | none shipped; loom | — | T |

## About bytes that outlive a run, and about input

| id | The claim | Stated at | Machinery today | Label | |
|---|---|---|---|---|---|
| G45 | A stored or sent shape has not changed without a record | `docs/RULES.md:49` | `P001`, lock | compiler-mir | R |
| G46 | Every stored or sent type is known to be one | `docs/RULES.md:50` | `P002` | compiler-mir | R |
| G47 | Two readers accept the same inputs; input is recognised before it is used | `obj:198` | none shipped; differential tests, fuzzing | property-tested | T |
| G48 | Doing and undoing, writing and reading, preview and action agree | `obj:194` | none shipped | property-tested | T |

## About the world around a tool (charters and their checks)

| id | The claim | Stated at | Machinery today | Label | |
|---|---|---|---|---|---|
| G49 | Nothing bad happens, whatever the outside actors do (safety) | `obj:79` | an Alloy file, `alloy-capped`, the referee | model-checked to size N; replayed | T |
| G50 | Every refusal has a way out (controllability) | `obj:90` | the same | the same | T |
| G51 | Every managed difference is visible (faithfulness) | `obj:106` | the same, or property tests | the same, or property-tested | T |
| G52 | What one verb emits, the next accepts (closure) | `obj:116` | pipeline tests; a small model for large spaces | example test; replayed | T |
| G53 | Repeating changes nothing; the same input gives the same output | `obj:135` | property tests on the binary | property-tested | T |
| G54 | Every case of a class is handled (coverage) | `obj:147` | tests | example test | T |
| G55 | No verb is superfluous (minimality) | `obj:156` | a model | model-checked to size N | T |
| G56 | Whatever the author writes, no drawing that breaks a stated rule is reported `ok` | `charter-rules.md:72-74`, as the example of a good statement (Tympan's) | the project's kernel and property tests | — | T |
| G57 | Something the design cannot give (a limit) | `obj:191`, a proposal under #358 | two worlds in prose, Lean or Alloy | argued, checked for the worlds listed | T |
| G58 | A model's assert depends on its guards: the model is no tautology | referee README `:13-17` | `referee.py` | "evidence for a reviewer, not verdicts" | R |
| G59 | A counterexample of the model happens on the shipped tool | `flow:120` | the check report; a test on the binary | replayed | T |
| G60 | A Rust enum and a model's signature have the same members; model traces run on the code | `docs/model/alloy-rust-sync.md:90-147` | none | `bounded-model`, planned | D |
| G61 | A safety-critical caller goes through the proved function, and each proved function has a caller | `model:75-80`, `TA5` | none (#277) | — | D |
| G62 | tauten can do a list of 20 tasks (`TB01`–`TB20`) | `docs/basis/` | a table comparison, no gate | "Not evidence" banner | D |

## About a run, a release, a document

| id | The claim | Stated at | Machinery today | Label | |
|---|---|---|---|---|---|
| G63 | The gate passed on this commit | `.github/workflows/ci.yml`; `AGENTS.md` | CI; a Buildbot elsewhere (#343) | none | R |
| G64 | A binary or image is the one built from this tag | `release.yml`; `xtask package` | `.sha256` beside the tarball; images by tag | none | R |
| G65 | The tools have these versions | `docker/Dockerfile`, `alloy-pin.json` | digests and hashes | none | R |
| G66 | What was decided, by whom and when | `docs/OWNER-DECISIONS.md`, `docs/rfcs/` | text | `accepted`, `draft`, … | T |
| G67 | What every verdict rests on | `proofs/TRUST.md` | text | — | T |
| G68 | What a check cost | `docs/measurements/` | recorded runs of 2026-12-09, 0.x | — | D |

## Claimed once, no longer (0.12.0 and before)

| id | The claim | Where it was | |
|---|---|---|---|
| G69 | A receipt of what ran: per claim the theorem, axioms, tools, level and input hashes, with freshness | `proofs/claims.json`, `--check-record`, `TAU-R002`, `TAU-R003` | X |
| G70 | A badge per claim: proved, proved under, model proved, bounded, tested, reviewed, pending, not established | `crates/tauten-check-kernel/src/badge.rs` | X |
| G71 | A consumer inherits a library's proved claims | `claims.json` of the crate, `inherit` | X |
| G72 | A proof discharges a lint (subsumption) | `obligations`, `subsume.rs` | X |
| G73 | A check's result is held by a value that borrows what was checked | `Evidence`, `Permit`, `Proposition` | X |
| G74 | Effects are declared in the signature and compared | `#[effects]`, `TAU-F001` | X |
| G75 | The test suite catches these mutants; survivors only shrink | `cargo tauten mutants` | X |
| G76 | Generated files equal what the generator writes | `cargo tauten generated` | X |
| G77 | Release builds check integer overflow; lossy casts and arithmetic are obligations | `TAU-H001`, `N001`, `N002` | X |
| G78 | Style rules: wildcard arms, stubs, console output, unbounded loops, documented API | `TAU-M001`, `S001`, `O001`, `L001`, `D001` of 0.x | X |
| G79 | A scenario passes, shrinks and replays | `playground/scenarios`, `campaign` | X |

What became of each of G69–G79: [removed.md](removed.md).
