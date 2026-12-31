# Roadmap

Every item is a GitHub issue. An item is accepted only if it is **general** (useful across projects, not a check for one codebase), **decided by the proved kernel or the compiler** (anything weaker is labelled bounded, tested or heuristic, never "enforced"), and makes the flow **lighter**. Ideas that did not pass are in the [parked and rejected tracking issue](https://github.com/tauten-dev/tauten/issues/30), each with the trigger that would reopen it.

Designs behind items, and any new proposal that is costly to reverse or changes decision logic, are [RFCs](rfcs/README.md); the roadmap itself is the [five-primitives RFC](rfcs/2026-11-19-roadmap-five-primitives.md).

Order within a milestone is by return on investment: projects helped × strength of the guarantee ÷ cost. Sizes are estimates in agent-days.

**Released:** 0.3.0 on 2026-11-29 ([changelog](../CHANGELOG.md), [STATUS](STATUS.md)), after 0.2.1 (2026-11-28) and 0.2.2 (2026-11-29). Subsequent releases through `2.11.1` are recorded in [CHANGELOG.md](../CHANGELOG.md).

## Planned: `v2.12`–`v3.0` First-Principles Model, Soundness Closures & Mechanical Alloy 6 Sync (2026-12-31)

> **Status:** Draft RFCs pending owner acceptance — master tracking Epic [#290](https://github.com/tauten-dev/tauten/issues/290).
> **Canonical Model & Completeness Basis:** [First-Principles Model ($\mathcal{M}_{\text{tauten}}$)](model/the-model.md), [Mechanical Alloy 6 $\leftrightarrow$ Rust Sync](model/alloy-rust-sync.md), [`models/relational/TautenVerifier.als`](../models/relational/TautenVerifier.als) (Alloy 6.2.0, `13/13` verified), and [`docs/basis/tasks.toml`](basis/tasks.toml) (`TB01–TB20`).
> **Honest Baseline:** Shipped `v2.11.1` passes **7/20** obligations cleanly (`4` partial, `9` fail — including the `StateCell` cross-cell stamp bug in `crates/tauten/src/stamped.rs`). Proposed `v2.12`–`v3.0` closes **20/20**.
> **Draft RFCs:** [First-Principles Model & Completeness Basis](rfcs/2026-12-31-first-principles-model-and-completeness-basis.md), [Mechanical Alloy 6 $\leftrightarrow$ Rust Synchronization](rfcs/2026-12-31-mechanical-alloy-rust-synchronization.md), [v2.12 / v3.0 Soundness Closures, Capabilities & Ergonomics](rfcs/2026-12-31-v2-12-soundness-capabilities-and-ergonomics.md).

| Milestone | Goal | Issues | Basis Closed |
|---|---|---|---|
| [v2.12-M1: Critical Soundness & MIR Closures](https://github.com/tauten-dev/tauten/milestone/41) | Fix `StateCell` `cell_id` confused-deputy bug + Lean `stamp_verify`, catch primitive `ProjectionElem::Index` (`TAU-U004`), split `EFF_TTY` from `EFF_PROCESS`, promote `TAU-E003` + `FnPtr` taint, enforce zero dead-kernel bypass (`TAU-K001`/`K002`), and add `TAU-S060` (`#[tauten::exhaustive]`) | [#273](https://github.com/tauten-dev/tauten/issues/273), [#274](https://github.com/tauten-dev/tauten/issues/274), [#275](https://github.com/tauten-dev/tauten/issues/275), [#276](https://github.com/tauten-dev/tauten/issues/276), [#277](https://github.com/tauten-dev/tauten/issues/277), [#278](https://github.com/tauten-dev/tauten/issues/278); Epic [#290](https://github.com/tauten-dev/tauten/issues/290) | `TB08`–`TB10`, `TB14`–`TB17` |
| [v2.12-M2: Universal OS Capabilities & Macros](https://github.com/tauten-dev/tauten/milestone/42) | Add `WriteDirFd::stage_atomic`, `cap::FlockDir` + `FlockGuard` (`pass_on_exec`), `Subprocess::clean_group_command`, feature-gated `cap::Pidfd` (3-step) + `cap::UnixSocketCap`/`PeerCred`, named `const` paths in `#[tauten::refined]`, and `#[tauten::linear]` | [#279](https://github.com/tauten-dev/tauten/issues/279), [#280](https://github.com/tauten-dev/tauten/issues/280), [#281](https://github.com/tauten-dev/tauten/issues/281), [#282](https://github.com/tauten-dev/tauten/issues/282) | `TB18`–`TB20` |
| [v3.0-M3: Mechanical Alloy 6 <-> Rust Synchronization](https://github.com/tauten-dev/tauten/milestone/43) | Pin Alloy 6.2.0 JAR + headless JRE + `minisat` JNI in container, ship `#[tauten::alloy]` + `tauten-alloy.lock` + Lean `bijection_check` (`TAU-A101..A103`), `cargo-tauten alloy` calibration gate (`TAU-A104..A105`), and `tauten::alloy_trace::RefinementDriver` (`TAU-A106`) | [#283](https://github.com/tauten-dev/tauten/issues/283), [#284](https://github.com/tauten-dev/tauten/issues/284), [#285](https://github.com/tauten-dev/tauten/issues/285), [#286](https://github.com/tauten-dev/tauten/issues/286) | `TB11`–`TB13` |
| [v3.0-M4: Ergonomics, Ecosystem Migration & Coherence Audit](https://github.com/tauten-dev/tauten/milestone/44) | Add `ring = 0..5` / `[component_groups]` TOML shorthand, demote `TAU-C003` per-file SLOC to advisory default (keeping `TAU-C001`/`C002` hard), self-host `TautenVerifier.als` conformance & `TB01–TB20` basis check in CI, and complete docs/website/skill audit | [#287](https://github.com/tauten-dev/tauten/issues/287), [#288](https://github.com/tauten-dev/tauten/issues/288), [#289](https://github.com/tauten-dev/tauten/issues/289) | `20/20` self-hosted |

## Completed: `2.2.0`–`2.11.0` Guided Adoption & Adopter Hardening (2026-12-30–2026-12-31)

> Accepted under owner delegation following Carbon's 7-repo empirical critique and real 2.2–2.7 adopter burn-downs.
> Accepted RFCs: [guided adoption, ratchets, and Lean contracts](rfcs/2026-12-30-guided-adoption-ratchets-and-lean-contracts.md), [cap, durable, and ratchet hardening](rfcs/2026-12-30-cap-durable-and-ratchet-hardening.md), [symlink confinement, ReadStream, and extern effects](rfcs/2026-12-30-symlink-confinement-read-stream-and-extern-effects.md), [staged permissions and descriptor `*at` calls](rfcs/2026-12-31-staged-permissions-and-descriptor-at-calls.md), [entropy, environment, identity, and constructor effects](rfcs/2026-12-31-entropy-environment-identity-and-constructor-effects.md), [closed external deps and Aeneas splitter](rfcs/2026-12-31-closed-external-deps-and-aeneas-splitter.md), [descriptor-held directory capabilities](rfcs/2026-12-31-descriptor-held-directory-capabilities.md).

| Milestone | Goal | Issues |
|---|---|---|
| [2.2.0](https://github.com/tauten-dev/tauten/milestone/30) | **Guided adoption without friction:** Lean-proved unified `ratchet_check` (`16/16` claims), per-component & ratcheted `strict_ambient` (`TAU-S050`) + `core::net` fix, MIR serialization boundary check (`TAU-P002`) + `Diagnostic.help` hints, `#[tauten::ensures]` early-return fix + `emit-lean` contract predicates (`#241`), `cargo tauten advise` ("Road to Valhalla" radar) + `init --agent-guide` | [#242](https://github.com/tauten-dev/tauten/issues/242), [#243](https://github.com/tauten-dev/tauten/issues/243), [#244](https://github.com/tauten-dev/tauten/issues/244), [#245](https://github.com/tauten-dev/tauten/issues/245) (closes [#241](https://github.com/tauten-dev/tauten/issues/241)), [#246](https://github.com/tauten-dev/tauten/issues/246) |
| [2.3.0](https://github.com/tauten-dev/tauten/milestone/31) | **Adopter hardening from 2.2 burn-downs:** truly atomic `WriteDir::write` + `PublishStorage` + bounded reads/staged batch commits, `Subprocess::command`/`any`, coherent `Path` I/O vs. open-handle `File`/`Metadata` ambient checks, Lean-backed shrink-only `--write-ratchet` guard (`--allow-increase`), and tightened/auditable `advise` (`[advise.accepted]`) | [#247](https://github.com/tauten-dev/tauten/issues/247), [#248](https://github.com/tauten-dev/tauten/issues/248), [#249](https://github.com/tauten-dev/tauten/issues/249), [#250](https://github.com/tauten-dev/tauten/issues/250), [#251](https://github.com/tauten-dev/tauten/issues/251), [#252](https://github.com/tauten-dev/tauten/issues/252), [#253](https://github.com/tauten-dev/tauten/issues/253), [#254](https://github.com/tauten-dev/tauten/issues/254) |
| [2.4.0](https://github.com/tauten-dev/tauten/milestone/32) | **Symlink-safe `cap` confinement, `ReadStream`, & `[effects.extern]` soundness:** parent-confined final-entry symlink replacement + `WriteDir::remove_file`, startup-only `ReadStream` (`-`, `/dev/stdin`, `/dev/fd/N`, FIFOs), trait-impl normalization + `rustix`/`nix`/`std::os`/`InlineAsm` effects, `[effects.extern]` + `TAU-E003` + `unmodeled_external_in_pure`, and `ADV-PURE-LEAN` interior-mutability filter | [#255](https://github.com/tauten-dev/tauten/issues/255), [#256](https://github.com/tauten-dev/tauten/issues/256) |
| [2.5.0](https://github.com/tauten-dev/tauten/milestone/33) | **Staged permissions & descriptor `*at` classification:** preserve permissions on existing regular files in `WriteDir::stage` + `stage_with_permissions` + `StagedWrite::set_permissions`, global `<impl T>` value-type normalization (`FileType::is_file`, `XattrFlags::empty`), held-fd `*at` vs. ambient `CWD`/abs-path detection, and read-only process identity under `env` | [#257](https://github.com/tauten-dev/tauten/issues/257), [#258](https://github.com/tauten-dev/tauten/issues/258) |
| [2.6.0](https://github.com/tauten-dev/tauten/milestone/34) | **Core startup capabilities & pure constructor effects:** `0`-effect pure constructors/accessors in `TAU-E001`, startup-minted `Entropy` (`getrandom 0.4` + ambient RNG catalog), redacted non-UTF-8 `Environment`, safe `rustix` `Identity`, and `#![forbid(unsafe_code)]` on `crates/tauten` | [#264](https://github.com/tauten-dev/tauten/issues/264), [#259](https://github.com/tauten-dev/tauten/issues/259), [#260](https://github.com/tauten-dev/tauten/issues/260) |
| [2.7.0](https://github.com/tauten-dev/tauten/milestone/35) | **Closed third-party dependency lists & compiled Rust Aeneas splitter:** Lean-proved `id_in_list`/`ext_dep_check`/`ext_dep_permitted` (`22` theorems, `19/19` claims), `external_deps` + `[dependencies_policy].deny` (`TAU-M004`/`M005`), and compiled Rust `split-lean` + `proofs extract` retiring custom Python scripts | [#262](https://github.com/tauten-dev/tauten/issues/262), [#263](https://github.com/tauten-dev/tauten/issues/263) |
| [2.8.0](https://github.com/tauten-dev/tauten/milestone/36) | **Descriptor-held Unix directory capabilities:** `ReadDirFd`/`WriteDirFd` (`OwnedFd` + safe `rustix::fs`, `#![forbid(unsafe_code)]`) with single-component `EntryName`, raw `errno` preservation, `O_PATH` traversal, and Linux `openat2`/`renameat2` | [#261](https://github.com/tauten-dev/tauten/issues/261) |
| [2.9.0](https://github.com/tauten-dev/tauten/milestone/37) | **Optional runtime capability features & `TAU-M002`/`TAU-M004` hardening:** feature-gate `entropy`/`identity`/`dir-fd` in `tauten` (`default-features = false` restores zero-third-party-runtime-dep tree), documented `2.x` version pairing, `<indirect>` sentinel fix, and manifest-level `allowed_deps` check for unused workspace dependencies | [#265](https://github.com/tauten-dev/tauten/issues/265), [#266](https://github.com/tauten-dev/tauten/issues/266) |
| [2.10.0](https://github.com/tauten-dev/tauten/milestone/38) | **Partitioned `external_deps` hardening & `cap` polish:** foreign `DefId` defining-crate anchoring, transitive re-export allowance (`serde -> serde_core`), renamed `[[bin]]` target matching, stale/unmatched `external_deps` errors, first-wins `Environment`, and `open_file_with_stat` / `DirStat::from_fd` | [#267](https://github.com/tauten-dev/tauten/issues/267), [#268](https://github.com/tauten-dev/tauten/issues/268) |
| [2.11.0](https://github.com/tauten-dev/tauten/milestone/39) | **Offline `proofs extract`, explicit symlink-following `DirFd`, & `WriteDirFd::open` effect fix:** default `CARGO_NET_OFFLINE=true` for `charon`, `*_following` / Linux `resolve` / `create_dir_all` on `ReadDirFd`/`WriteDirFd`, and `fs.read` classification for `WriteDirFd::{open, open_search}` | [#269](https://github.com/tauten-dev/tauten/issues/269), [#270](https://github.com/tauten-dev/tauten/issues/270), [#271](https://github.com/tauten-dev/tauten/issues/271) |

## Completed: `0.12.0` Quick Wins & Clean-Slate `2.0`–`2.1.0` (2026-12-28 Reset)

> **Supersedes the `2026-12-27` (`0.11.1`–`0.14.0`) and `2026-12-18` bounded-evidence plans below.**  
> Accepted by the owner on 2026-12-28 following a two-pass critique of `tauten` and `sovel-handover`.  
> Accepted RFCs: [v2 clean-slate architecture](rfcs/2026-12-28-v2-clean-slate-architecture.md) ([#206](https://github.com/tauten-dev/tauten/issues/206)), [in-Lean proof calibration](rfcs/2026-12-28-in-lean-proof-calibration.md) ([#208](https://github.com/tauten-dev/tauten/issues/208)).

Two tracks keep existing adopters (`Writfold`, `Strop`, `Gripsack`, `Cadence`) unblocked while v2 is built cleanly in isolation:

| Milestone | Goal | Issues |
|---|---|---|
| [0.12.0](https://github.com/tauten-dev/tauten/milestone/19) | **Immediate Quick Wins:** 60-second in-Lean proof calibration, `core` lint relief, standalone Lake `TautenMachine` | [#206](https://github.com/tauten-dev/tauten/issues/206), [#207](https://github.com/tauten-dev/tauten/issues/207), [#208](https://github.com/tauten-dev/tauten/issues/208) (tracks [#180](https://github.com/tauten-dev/tauten/issues/180), [#182](https://github.com/tauten-dev/tauten/issues/182), [#183](https://github.com/tauten-dev/tauten/issues/183)), [#209](https://github.com/tauten-dev/tauten/issues/209), [#210](https://github.com/tauten-dev/tauten/issues/210) |
| [2.0-M1: Driver Foundation](https://github.com/tauten-dev/tauten/milestone/22) | Isolated `crates/tauten-driver` (`rustc_driver` on Charon's pinned nightly) MIR/`TyCtxt` fact-graph extractor rehearsed on Gripsack & Writfold | [#211](https://github.com/tauten-dev/tauten/issues/211) |
| [2.0-M2: Sovel Checks](https://github.com/tauten-dev/tauten/milestone/23) | Crate/module capability budgets, MIR closure-capture tracking (`A55/A68`), Lean-proved graph propagation kernel, `#[must_finish]` (`A17/A18`), async `JoinHandle`/guard checks (`A08/A20`), transitive `persisted.lock` (`#140`), transitive `unsafe`/FFI audit (`A40/A43`), narrow `#[tauten::startup]` (`A50/A54/A62`) | [#212](https://github.com/tauten-dev/tauten/issues/212), [#213](https://github.com/tauten-dev/tauten/issues/213), [#214](https://github.com/tauten-dev/tauten/issues/214), [#140](https://github.com/tauten-dev/tauten/issues/140), [#193](https://github.com/tauten-dev/tauten/issues/193) |
| [2.0-M3: Clean Library](https://github.com/tauten-dev/tauten/milestone/24) | Sovel-DSL `#[refined]` (const literals, Serde, clean Lean), static-only `#[requires]`/`#[ensures]`, Lean-proved generational `Pool<T>` + `Brand<'id>` + `#[derive(Marked)]` replacing `Evidence::redeem()`, gated Flux/Z3 spike | [#215](https://github.com/tauten-dev/tauten/issues/215), [#216](https://github.com/tauten-dev/tauten/issues/216), [#217](https://github.com/tauten-dev/tauten/issues/217), [#13](https://github.com/tauten-dev/tauten/issues/13) |
| [2.0-M4: Lean Ergonomics](https://github.com/tauten-dev/tauten/milestone/25) | OCaml-like pure-Rust → Lean 4 benchmark (updated Charon/Aeneas/Hax 0.4 vs. pure-THIR/MIR Lean emitter in `tauten-driver` on Writfold), auto-generated `Machine` driver conformance harnesses | [#218](https://github.com/tauten-dev/tauten/issues/218), [#219](https://github.com/tauten-dev/tauten/issues/219), [#133](https://github.com/tauten-dev/tauten/issues/133), [#203](https://github.com/tauten-dev/tauten/issues/203) |
| [2.0-M5: Cutover & Slimming](https://github.com/tauten-dev/tauten/milestone/26) | Delete legacy `syn`/Clippy/ship-reuse plumbing (~15k LOC), ship slim `<15 MB` binaries & focused Lean image, evaluate Python → compiled Rust `xtask` / Go scripts, migrate adopters | [#220](https://github.com/tauten-dev/tauten/issues/220), [#221](https://github.com/tauten-dev/tauten/issues/221) |

*(Historical plans below are retained for the record; superseded entries are marked in [docs/rfcs/README.md](rfcs/README.md).)*

## Sequence

Curated 2026-11-30 (Fable plan; the owner accepted the RFCs named here on that day and picks the milestone to start). Every open issue is in exactly one milestone. Milestones are ordered by dependency and by return to the adopters; inside each, the list is the pickup order. A milestone is a release only when its blocking items are closed: adopter evidence and stretch items never hold a tag.

| Milestone | Goal | Issues, in order | Waits on |
|---|---|---|---|
| [0.4.0](https://github.com/tauten-dev/tauten/milestone/10) | Credit and bindings an adopter can rely on | [#89](https://github.com/tauten-dev/tauten/issues/89), [#88](https://github.com/tauten-dev/tauten/issues/88), [#96](https://github.com/tauten-dev/tauten/issues/96), [#113](https://github.com/tauten-dev/tauten/issues/113) | Nothing: four RFCs accepted. Kernel proofs first for [#89](https://github.com/tauten-dev/tauten/issues/89), [#88](https://github.com/tauten-dev/tauten/issues/88), [#96](https://github.com/tauten-dev/tauten/issues/96) |
| [0.5.0](https://github.com/tauten-dev/tauten/milestone/11) | Tested evidence under kernel-decided verdicts | [#103](https://github.com/tauten-dev/tauten/issues/103), [#112](https://github.com/tauten-dev/tauten/issues/112) | Nothing: the playground RFC is accepted, kernel first. Independent of 0.4.0 |
| [0.6.0](https://github.com/tauten-dev/tauten/milestone/12) | A record that says how it was made; ship reuse bound to what made it | [#85](https://github.com/tauten-dev/tauten/issues/85), [#91](https://github.com/tauten-dev/tauten/issues/91), [#94](https://github.com/tauten-dev/tauten/issues/94), [#92](https://github.com/tauten-dev/tauten/issues/92), [#76](https://github.com/tauten-dev/tauten/issues/76) | The RFC is accepted. [#94](https://github.com/tauten-dev/tauten/issues/94) and [#92](https://github.com/tauten-dev/tauten/issues/92) wait for [#112](https://github.com/tauten-dev/tauten/issues/112) on `main`, or its recorded no-fit |
| [0.7.0](https://github.com/tauten-dev/tauten/milestone/13) | Boundaries a project declares: what a crate may depend on and call | [#115](https://github.com/tauten-dev/tauten/issues/115), [#119](https://github.com/tauten-dev/tauten/issues/119), [#114](https://github.com/tauten-dev/tauten/issues/114), [#116](https://github.com/tauten-dev/tauten/issues/116) (rejected) | RFC accepted 2026-12-04; nothing waits |
| [0.8.0](https://github.com/tauten-dev/tauten/milestone/14) | Proof-side adoption for a project that keeps its own gate | [#118](https://github.com/tauten-dev/tauten/issues/118), [#117](https://github.com/tauten-dev/tauten/issues/117) | [#118](https://github.com/tauten-dev/tauten/issues/118) on nothing. [#117](https://github.com/tauten-dev/tauten/issues/117) on [#69](https://github.com/tauten-dev/tauten/issues/69) |
| [later](#later-not-scheduled) | Not scheduled; each has a pickup trigger | the rest | Its trigger |

What each milestone gives each adopter:

| Adopter | 0.4.0 | 0.5.0 | 0.6.0 |
|---|---|---|---|
| Writfold | The 7 findings in `plan::splice` can close if the bound they need is over input lengths; a bound on an integer argument stays open, correctly ([#89](https://github.com/tauten-dev/tauten/issues/89)) | The harness its freshness trial would use ([#107](https://github.com/tauten-dev/tauten/issues/107)) | A release step that can require a full-level record ([#85](https://github.com/tauten-dev/tauten/issues/85)); a proof-file edit no longer re-runs every mutant ([#92](https://github.com/tauten-dev/tauten/issues/92)) |
| Gripsack | Two of the conditions it set for revisiting a kernel-only gate ([#89](https://github.com/tauten-dev/tauten/issues/89) here, `--package` in 0.3.0); the lock it asked for on persisted shapes ([#113](https://github.com/tauten-dev/tauten/issues/113)) | The harness for its managed-block trial ([#106](https://github.com/tauten-dev/tauten/issues/106)) | Nothing it must do: it keeps its native gate |
| Strop | 20 obligations in `intervals.rs` can be subsumed under the allocation bound ([#89](https://github.com/tauten-dev/tauten/issues/89)); a stamp that refuses the wrong buffer ([#96](https://github.com/tauten-dev/tauten/issues/96), then [#110](https://github.com/tauten-dev/tauten/issues/110)) | The harness for its headless edit trial ([#105](https://github.com/tauten-dev/tauten/issues/105)) | Nothing it must do |

0.4.0, 0.5.0 and 0.6.0 were released on 2026-11-30. The next two milestones were groomed on 2026-12-04 from five requests by Gripsack's 0.7 rewrite ([gripsack#496](https://github.com/gripsack-dev/gripsack/pull/496)), which requires `cargo tauten check` with no baseline in its new crates. The owner accepted both RFCs named below on 2026-12-04.

## Planned: 0.11.1 to 0.14.0 (groomed 2026-12-27)

From a two-round critique of tauten by Fable and Carbon (`gemini-4-carbon`); the owner approved the plan that day. Where this section and the older ones below disagree on a milestone, this one holds. The owner accepted the four RFCs it names the same day; none is built yet.

What it found: tauten's own decisions are proved and mostly labelled honestly, but proofs reach only the kernel tier, a tenth or less of each adopter's code. For the rest there are lints and boundaries. So the work goes to three places: rules that say less than they promise (0.11.1), an evidence rung for ordinary code (0.12.0), and evidence that proved code is used rightly (0.13.0).

| Milestone | Added or moved | RFC (accepted) |
|---|---|---|
| [0.11.1](https://github.com/tauten-dev/tauten/milestone/21) (new) | [#199](https://github.com/tauten-dev/tauten/issues/199) template, README opening and agent profile; [#184](https://github.com/tauten-dev/tauten/issues/184) `TAU-F001` and `TAU-A002`; [#177](https://github.com/tauten-dev/tauten/issues/177) PR and nightly proofs at ship level; [#179](https://github.com/tauten-dev/tauten/issues/179) cached image build, which [#177](https://github.com/tauten-dev/tauten/issues/177) needs to finish in minutes; [#201](https://github.com/tauten-dev/tauten/issues/201) ban-list gaps | [unresolved effect rows](rfcs/2026-12-27-unresolved-effect-rows.md) for part of [#184](https://github.com/tauten-dev/tauten/issues/184) |
| [0.12.0](https://github.com/tauten-dev/tauten/milestone/19) | [#202](https://github.com/tauten-dev/tauten/issues/202) tested laws, beside [#158](https://github.com/tauten-dev/tauten/issues/158) and [#159](https://github.com/tauten-dev/tauten/issues/159); [#141](https://github.com/tauten-dev/tauten/issues/141) and [#125](https://github.com/tauten-dev/tauten/issues/125) from 0.14.0; [#163](https://github.com/tauten-dev/tauten/issues/163) right after [#161](https://github.com/tauten-dev/tauten/issues/161); [#178](https://github.com/tauten-dev/tauten/issues/178) sharded calibration | [tested laws](rfcs/2026-12-27-tested-laws.md); [cheaper proof re-runs](rfcs/2026-12-27-cheaper-proof-reruns.md) |
| [0.13.0](https://github.com/tauten-dev/tauten/milestone/20) | [#133](https://github.com/tauten-dev/tauten/issues/133) from 0.14.0, then [#194](https://github.com/tauten-dev/tauten/issues/194); [#13](https://github.com/tauten-dev/tauten/issues/13) from `later`; [#195](https://github.com/tauten-dev/tauten/issues/195); [#182](https://github.com/tauten-dev/tauten/issues/182) axiom closure per claim; [#200](https://github.com/tauten-dev/tauten/issues/200) folded into [#164](https://github.com/tauten-dev/tauten/issues/164) and [#166](https://github.com/tauten-dev/tauten/issues/166) | [wiring witnesses](rfcs/2026-12-27-wiring-witnesses-and-evidence-table.md) |
| [0.14.0](https://github.com/tauten-dev/tauten/milestone/17) | [#140](https://github.com/tauten-dev/tauten/issues/140) from `later`, with the scanner half of [#25](https://github.com/tauten-dev/tauten/issues/25); [#198](https://github.com/tauten-dev/tauten/issues/198) setup for existing models and harnesses; [#180](https://github.com/tauten-dev/tauten/issues/180), [#196](https://github.com/tauten-dev/tauten/issues/196) and the tracking issue [#183](https://github.com/tauten-dev/tauten/issues/183) on proof time; [#106](https://github.com/tauten-dev/tauten/issues/106) and [#136](https://github.com/tauten-dev/tauten/issues/136) stay | [#140](https://github.com/tauten-dev/tauten/issues/140) needs one |

**Cut lines.** 0.11.1: [#199](https://github.com/tauten-dev/tauten/issues/199) and [#184](https://github.com/tauten-dev/tauten/issues/184). 0.12.0: as before ([#158](https://github.com/tauten-dev/tauten/issues/158), [#159](https://github.com/tauten-dev/tauten/issues/159), [#160](https://github.com/tauten-dev/tauten/issues/160), [#162](https://github.com/tauten-dev/tauten/issues/162)) plus the kernel step of [#202](https://github.com/tauten-dev/tauten/issues/202), which is proved together with [#158](https://github.com/tauten-dev/tauten/issues/158); [#141](https://github.com/tauten-dev/tauten/issues/141), [#125](https://github.com/tauten-dev/tauten/issues/125), [#163](https://github.com/tauten-dev/tauten/issues/163), [#178](https://github.com/tauten-dev/tauten/issues/178) and the rest of [#202](https://github.com/tauten-dev/tauten/issues/202) never hold the tag. 0.13.0: as before ([#164](https://github.com/tauten-dev/tauten/issues/164), [#165](https://github.com/tauten-dev/tauten/issues/165)) plus [#133](https://github.com/tauten-dev/tauten/issues/133). 0.14.0: [#140](https://github.com/tauten-dev/tauten/issues/140).

**Read with the older sections below:** the tested-laws RFC renames what they call `tauten-bounded.toml`, `tauten-bounded.json` and `cargo tauten bounded` to `tauten-checks.toml`, `tauten-checks.json` and `cargo tauten evidence`. [#173](https://github.com/tauten-dev/tauten/issues/173) belongs to 0.11.0.

**In `later`:** [#185](https://github.com/tauten-dev/tauten/issues/185), [#197](https://github.com/tauten-dev/tauten/issues/197) and [#203](https://github.com/tauten-dev/tauten/issues/203) (test helpers generated from contracts, refined types and machines) joined, with [#181](https://github.com/tauten-dev/tauten/issues/181) (after [#180](https://github.com/tauten-dev/tauten/issues/180) is measured) and [#193](https://github.com/tauten-dev/tauten/issues/193) (module cycles inside a crate; after Writfold reports on its own version). [#71](https://github.com/tauten-dev/tauten/issues/71) now holds [#72](https://github.com/tauten-dev/tauten/issues/72), [#73](https://github.com/tauten-dev/tauten/issues/73) and [#74](https://github.com/tauten-dev/tauten/issues/74). [#20](https://github.com/tauten-dev/tauten/issues/20), [#22](https://github.com/tauten-dev/tauten/issues/22), [#24](https://github.com/tauten-dev/tauten/issues/24), [#26](https://github.com/tauten-dev/tauten/issues/26), [#27](https://github.com/tauten-dev/tauten/issues/27), [#28](https://github.com/tauten-dev/tauten/issues/28) and [#29](https://github.com/tauten-dev/tauten/issues/29) are closed and parked in [#30](https://github.com/tauten-dev/tauten/issues/30), with one trigger: a project depends on the `tauten` library and needs one of them. Their rows are gone from the table [below](#later-not-scheduled).

## Planned: 0.11.0 to 0.14.0 (the toolchain first)

Groomed 2026-12-18 (Fable, at the owner's request of that day; both RFCs accepted under the owner's blanket approval of that day, see [OWNER-DECISIONS](OWNER-DECISIONS.md); the owner may reverse any of it). The owner asked for tauten to be the one place every project gets its verification tools from, in a single image, starting with Kani and loom for Writfold's harness ([writfold#471](https://github.com/writfold-dev/writfold/issues/471)). That work goes first. The milestone that was 0.11.0 is now [0.14.0](https://github.com/tauten-dev/tauten/milestone/17) with its issues and order unchanged; nothing in 0.11.0 to 0.13.0 depends on it, so its items can be picked up in parallel.

| Milestone | Goal | Issues, in order | Waits on |
|---|---|---|---|
| [0.11.0](https://github.com/tauten-dev/tauten/milestone/18) | One toolchain image, one pin lock, one way to run it | [#151](https://github.com/tauten-dev/tauten/issues/151), [#152](https://github.com/tauten-dev/tauten/issues/152), [#153](https://github.com/tauten-dev/tauten/issues/153), [#154](https://github.com/tauten-dev/tauten/issues/154), [#156](https://github.com/tauten-dev/tauten/issues/156), [#155](https://github.com/tauten-dev/tauten/issues/155); rider [#143](https://github.com/tauten-dev/tauten/issues/143); tracking [#157](https://github.com/tauten-dev/tauten/issues/157) | Nothing. The owner makes the new GHCR package public once ([#155](https://github.com/tauten-dev/tauten/issues/155)) |
| [0.12.0](https://github.com/tauten-dev/tauten/milestone/19) | Bounded evidence under kernel-decided verdicts: TLC and Kani | [#158](https://github.com/tauten-dev/tauten/issues/158), [#159](https://github.com/tauten-dev/tauten/issues/159), [#160](https://github.com/tauten-dev/tauten/issues/160), [#161](https://github.com/tauten-dev/tauten/issues/161), [#162](https://github.com/tauten-dev/tauten/issues/162), [#163](https://github.com/tauten-dev/tauten/issues/163); tracking [#167](https://github.com/tauten-dev/tauten/issues/167) | [#158](https://github.com/tauten-dev/tauten/issues/158) on nothing (kernel proofs first). The backends on the image of 0.11.0 |
| [0.13.0](https://github.com/tauten-dev/tauten/milestone/20) | Loom, and one gate | [#164](https://github.com/tauten-dev/tauten/issues/164), [#165](https://github.com/tauten-dev/tauten/issues/165), [#166](https://github.com/tauten-dev/tauten/issues/166) | 0.12.0 |
| [0.14.0](https://github.com/tauten-dev/tauten/milestone/17) | What the evidence covers in the running binary; cheaper re-runs (was 0.11.0) | [#133](https://github.com/tauten-dev/tauten/issues/133), [#125](https://github.com/tauten-dev/tauten/issues/125), [#141](https://github.com/tauten-dev/tauten/issues/141), [#106](https://github.com/tauten-dev/tauten/issues/106), [#136](https://github.com/tauten-dev/tauten/issues/136) | As [below](#planned-0100-and-0140-was-0110). Can run beside 0.11.0 to 0.13.0 |

**The arrangement.** Kani, loom and TLC are swallowed at the verdict and stay parallel at the engine: tauten owns the inventory of checks, the run, the negative controls that must fail, the record and the label; the tools stay trusted and pinned. The kernel has had `Method::Bounded` and `Badge::Bounded` since 0.1.0, and already proves that such a result is never shown as `proved` (`non_lean_never_proved`) and never subsumes a finding (`subsume::ground`). RFCs: [one toolchain image](rfcs/2026-12-18-one-toolchain-image.md), [bounded evidence](rfcs/2026-12-18-bounded-evidence.md).

### 0.11.0

1. [#151](https://github.com/tauten-dev/tauten/issues/151) **The lock.** `docker/tools.lock.toml` holds every pin with a checksum; a gate test fails when the Dockerfile, the compose files, the template or TRUST disagree with it.
2. [#152](https://github.com/tauten-dev/tauten/issues/152) **The image.** `tauten:<version>` on top of the unchanged proofs toolchain, with Kani 0.68.0, TLC 1.7.4, stable Rust and the cargo tools as independent layers; `<version>-lite` without the proof toolchain. Estimated 23 GB unpacked and 5.5 GB to pull, and 4 GB and 1.2 GB; the issue replaces the estimates with measurements.
3. [#153](https://github.com/tauten-dev/tauten/issues/153) **The identity.** A proof run is bound to the proofs toolchain base, not to the whole image, so a tool added above it re-runs no proof mutant. One recalibration when a project takes the new runner; none after until Lean, Aeneas, Charon or mathlib move.
4. [#154](https://github.com/tauten-dev/tauten/issues/154) **`cargo tauten tools` and `tools run`.** Installed tools against the lock; a command in the pinned image at most a quarter of the cores, one heavy job at a time.
5. [#156](https://github.com/tauten-dev/tauten/issues/156) **`cfg(kani)` and a loom cfg in the profile**, and a recipe for running the three tools by hand from the image, so a project can start before 0.12.0.
6. [#155](https://github.com/tauten-dev/tauten/issues/155) **tauten's own gates and the template move; publish.**

**Cut line:** [#151](https://github.com/tauten-dev/tauten/issues/151), [#152](https://github.com/tauten-dev/tauten/issues/152), [#153](https://github.com/tauten-dev/tauten/issues/153) and [#155](https://github.com/tauten-dev/tauten/issues/155) make the release. [#143](https://github.com/tauten-dev/tauten/issues/143) (a `baseline` run that drops a crate's entries when the crate fails to build) rides in whatever release it is ready for.

### 0.12.0

1. [#158](https://github.com/tauten-dev/tauten/issues/158) **Kernel first.** `bounded::outcome` and `bounded::earned`, six theorems, six mutants. Needs no tool.
2. [#159](https://github.com/tauten-dev/tauten/issues/159) **`tauten-bounded.toml`, `tauten-bounded.json`, `cargo tauten bounded`, `--check-record`.** A check with no negative is refused; a timeout, a hit bound or a missing tool is never a pass; conservation and freshness by the existing kernel functions.
3. [#160](https://github.com/tauten-dev/tauten/issues/160) **TLC backend.** Seven projects run TLC through seven runners; rehearsed against Strop's, Gripsack's and Cadence's.
4. [#161](https://github.com/tauten-dev/tauten/issues/161) **Kani backend.** One planned consumer (Writfold); ships on a fixture and that rehearsal, and carries if not green.
5. [#162](https://github.com/tauten-dev/tauten/issues/162) **The label.** TRUST, MAPPING, ADOPTING and a test that this lane never prints "proved" or "verified".
6. [#163](https://github.com/tauten-dev/tauten/issues/163) **The replay measurement** that #30 set as the trigger for any further Kani credit. Never holds the tag.

### 0.13.0

1. [#164](https://github.com/tauten-dev/tauten/issues/164) **loom backend**, rehearsed against Strop's 19 tests; the vacuous case (code that names `std::sync` directly) is a fixture.
2. [#165](https://github.com/tauten-dev/tauten/issues/165) **One gate.** `cargo tauten verify` runs check, proofs, bounded and listed mutants with one exit code; `verify --check-records` is the read-only release step.
3. [#166](https://github.com/tauten-dev/tauten/issues/166) **`init --bounded` and one rendered table** over both records (the first step of [#23](https://github.com/tauten-dev/tauten/issues/23)). Never holds the tag.

**What each adopter gets, and where its move is tracked** (issues in the adopter's tracker; never a pull request, never a tag blocker):

| Adopter | 0.11.0 | 0.12.0 | 0.13.0 |
|---|---|---|---|
| Writfold | One pinned image instead of two of its own (its tools image still carries Verus, Z3, TLAPS and Lean 4.21.0); Kani for #471 by hand | A runner for its 96 TLC configs, which are run by hand today; its #471 harnesses recorded as `bounded` with their bounds | Its loom test of the edge queue; one gate |
| Strop | The proofs base by digest instead of a local 19.8 GB rebuild; TLC from the image (its `models/Dockerfile` asks for this) | Its 38 TLC configs under the shared verdict | Its 19 loom tests under the shared verdict |
| Gripsack | The same for its `proofs/Dockerfile` fork and its `model` stage | Its 37 TLC configs | One gate for its local qualification |
| Alder | A proof toolchain it does not have to build (its #78); `check` stays in its own Fedora container with the static binary | TLC when its first model exists | loom for its coordinator claims, if it wants it; its architecture RFC argues against a second prover, so Kani is not proposed there |
| Cadence | It already pulls the proofs toolchain; one image for its TLC gate too | `models/claims.toml` has the shape `tauten-bounded.toml` generalises | — |

**Stay in `later`, with what this grooming added** (reasons and triggers in [#30](https://github.com/tauten-dev/tauten/issues/30)): [#23](https://github.com/tauten-dev/tauten/issues/23) keeps the claim ledger; its model-checker part is now the bounded-evidence RFC and its first step is [#166](https://github.com/tauten-dev/tauten/issues/166). [#17](https://github.com/tauten-dev/tauten/issues/17) (the explorer) would write to the same bounded record; its trigger is unchanged. [#35](https://github.com/tauten-dev/tauten/issues/35) keeps the shared proof runner; the image half of it is 0.11.0. [#138](https://github.com/tauten-dev/tauten/issues/138) gains the digest pin of [#154](https://github.com/tauten-dev/tauten/issues/154) as a partial answer to a moved tag. Triaged in on 2026-12-18: [#140](https://github.com/tauten-dev/tauten/issues/140) (a persisted shape's lock should follow field types; it is the trigger [#25](https://github.com/tauten-dev/tauten/issues/25)'s parked derive was waiting for) and [#142](https://github.com/tauten-dev/tauten/issues/142) (an exception form for a declared ban that holds in test builds), each needing an RFC.

## Planned: 0.10.0 and 0.14.0 (was 0.11.0)

**Renumbered 2026-12-18:** the milestone called 0.11.0 below is now [0.14.0](https://github.com/tauten-dev/tauten/milestone/17); read "0.11.0" in this section as 0.14.0. [#141](https://github.com/tauten-dev/tauten/issues/141) (narrow the workspace-manifest fingerprint; needs a short RFC) joined it at the same triage.


Groomed 2026-12-09 (Fable, under the owner's delegation; the owner confirms or reverses, see [OWNER-DECISIONS](OWNER-DECISIONS.md)). The work comes from the qualification-gates epic [#127](https://github.com/tauten-dev/tauten/issues/127): ten proposed investigations into which checks catch behavioural regressions in agent-written Rust at a cost an adopter will pay. Triage kept three, merged five into issues that already owned the work, and declined two. The decisions and their reasons are in the handover comment on [#127](https://github.com/tauten-dev/tauten/issues/127) and in [#30](https://github.com/tauten-dev/tauten/issues/30).

| Milestone | Goal | Issues, in order | Waits on |
|---|---|---|---|
| [0.10.0](https://github.com/tauten-dev/tauten/milestone/16) | A gate schedule an adopter can copy, and mutation evidence for test suites | [#135](https://github.com/tauten-dev/tauten/issues/135), [#126](https://github.com/tauten-dev/tauten/issues/126) | [#135](https://github.com/tauten-dev/tauten/issues/135) and step 1 of [#126](https://github.com/tauten-dev/tauten/issues/126) on nothing. Steps 2 and 3 of [#126](https://github.com/tauten-dev/tauten/issues/126) on the owner's decision on the [mutation-policy RFC](rfcs/2026-12-09-test-suite-mutation-policy.md) (draft) |
| [0.14.0](https://github.com/tauten-dev/tauten/milestone/17) | What the evidence covers in the running binary; cheaper re-runs | [#133](https://github.com/tauten-dev/tauten/issues/133), [#125](https://github.com/tauten-dev/tauten/issues/125), [#106](https://github.com/tauten-dev/tauten/issues/106), [#136](https://github.com/tauten-dev/tauten/issues/136) | [#133](https://github.com/tauten-dev/tauten/issues/133) on nothing. [#125](https://github.com/tauten-dev/tauten/issues/125) on an RFC that is not drafted yet. [#106](https://github.com/tauten-dev/tauten/issues/106) is adopter evidence in Gripsack's repository. [#136](https://github.com/tauten-dev/tauten/issues/136) on [#135](https://github.com/tauten-dev/tauten/issues/135)'s baseline and the [#126](https://github.com/tauten-dev/tauten/issues/126) step 1 report |

### 0.10.0

1. [#135](https://github.com/tauten-dev/tauten/issues/135) **The gate schedule.** One table in ADOPTING: when each existing check runs (local, pull request, scheduled, release candidate), what blocks, what a missing or timed-out result counts as, what may be reused, and what it costs today on tauten, Strop and Gripsack. A "qualify, then publish" recipe for a crates.io workspace and for a project with its own release script, each with a negative rehearsal. Documentation, measurement and one gate test: no RFC. It took the baseline half of [#136](https://github.com/tauten-dev/tauten/issues/136). No cargo-release integration: no project here uses it.
2. [#126](https://github.com/tauten-dev/tauten/issues/126) **Test-suite mutation testing.** Step 1 calibrates on three projects and needs no RFC: a named survivor and the assertion that kills it, cost by selection, a tests-only weakening, and whether a count hides a swap. Steps 2 and 3 (a public tools image, `cargo tauten mutants` judged by the existing baseline ratchet and `control::admit`) wait for the RFC. No-fit exit: the image and a recipe only.

**0.10.0 release contents:** [#135](https://github.com/tauten-dev/tauten/issues/135) and the [step 1 report](https://github.com/tauten-dev/tauten/issues/126#issuecomment-7567085053) of [#126](https://github.com/tauten-dev/tauten/issues/126). The image and command carried. The owner accepted the amended RFC on 2026-12-12; implementation is tracked on #126.

### 0.14.0 (was 0.11.0)

1. [#133](https://github.com/tauten-dev/tauten/issues/133) **What a proved claim covers in the running binary.** Trace one kernel decision from the CLI to its Lean claim, plant miswires in the shell with the kernel unchanged, and record for each decision which test would notice, in `proofs/TRUST.md`. No RFC unless it recommends a mechanism.
2. [#125](https://github.com/tauten-dev/tauten/issues/125) **Keep the passing calibrations of a failed run** (Writfold). Needs a short RFC first: a new side file and a change to what a run may reuse.
3. [#106](https://github.com/tauten-dev/tauten/issues/106) **Scenario trial on Gripsack's managed blocks**, now also the differential-model and cadence-timing trial of [#129](https://github.com/tauten-dev/tauten/issues/129). Adopter evidence; the test code lives in Gripsack.

4. [#136](https://github.com/tauten-dev/tauten/issues/136) **Which checks earn a place on the critical path.** Reopened by the owner on 2026-12-09: measuring defect reduction is a goal again. Planted and historical regressions with clean controls, run against the checks that exist after 0.10.0, individually and combined, on the baseline #135 committed; a ranked adopt/defer/reject list. Measurement, no RFC.

**Cut line:** [#133](https://github.com/tauten-dev/tauten/issues/133) makes the release. [#125](https://github.com/tauten-dev/tauten/issues/125) ships in it if its RFC is accepted. [#106](https://github.com/tauten-dev/tauten/issues/106) and [#136](https://github.com/tauten-dev/tauten/issues/136) never hold the tag.

**Stay in `later`, with what the epic added:** [#105](https://github.com/tauten-dev/tauten/issues/105) and [#110](https://github.com/tauten-dev/tauten/issues/110) (the two Strop trials) wait for Strop's foundation rewrite to land its one headless driver ([strop#479](https://github.com/stropdev/strop/issues/479)): an adapter written against the present engine would be rewritten with it. [#110](https://github.com/tauten-dev/tauten/issues/110) now also owns the "change contract written first" question of [#128](https://github.com/tauten-dev/tauten/issues/128). [#13](https://github.com/tauten-dev/tauten/issues/13) took the fault-injection comparison of [#132](https://github.com/tauten-dev/tauten/issues/132), and [#23](https://github.com/tauten-dev/tauten/issues/23) the per-claim review report of [#134](https://github.com/tauten-dev/tauten/issues/134); their triggers are unchanged.

## 0.7.0 (released 2026-12-04)

[Live pickup order](https://github.com/tauten-dev/tauten/milestone/13).

**Boundaries a project declares and the checker holds.** What a crate may depend on, and what it may call. A release of its own: Gripsack moves its pin when it is tagged. RFC (accepted): [closed dependency lists and declared bans](rfcs/2026-12-04-closed-dependency-lists-and-declared-bans.md), three separable parts.

1. [#115](https://github.com/tauten-dev/tauten/issues/115) **A closed third-party dependency list for any crate.** `TAU-T003` stops being kernel-only: a crate of any tier may declare `allowed-deps`, and a normal or build dependency outside it is a finding. Kernel first: `layout::t003` with a `DepList` state (absent, declared, unparsed), six theorems and six mutants; a list tauten could not read is a finding. First, because a crate that may not depend on a package cannot call it, which is stronger than any list of calls.
2. [#119](https://github.com/tauten-dev/tauten/issues/119) **`ureq` in the built-in network list**, with a reject fixture on a path stub. Split from [#114](https://github.com/tauten-dev/tauten/issues/114); the owner waived the RFC for it as a list edit.
3. [#114](https://github.com/tauten-dev/tauten/issues/114) **Project-declared API bans** for `kernel` and `core`, reported as `TAU-A000` with the project's reason. Add only. A declared path that does not resolve where its crate is visible is a finding, and a bad declaration stops the run. No kernel logic: Clippy decides each site by resolved path. It has a no-fit exit.
4. [#116](https://github.com/tauten-dev/tauten/issues/116) **Rejected (owner, 2026-12-04)** (authority confined to declared modules of an edge crate). It is a per-scope switch, and a module is not a boundary the checker can hold: an unlisted file can call a wrapper in a listed one. What a project does instead works on 0.6.0: the code that must not hold authority goes in a `core` crate and the binary crate is `main` and the wiring, decided by `TAU-T002` and `TAU-A001`. Closed with the record in [#30](https://github.com/tauten-dev/tauten/issues/30) and a paragraph in ADOPTING.

**Waits on:** nothing. **Cut line:** [#115](https://github.com/tauten-dev/tauten/issues/115) and [#119](https://github.com/tauten-dev/tauten/issues/119) make the release; [#114](https://github.com/tauten-dev/tauten/issues/114) ships in it if its fixtures and the golden compiler record are green on the release commit, and otherwise carries. No adopter pin change gates the tag.

## 0.8.0 (released 2026-12-04)

[Milestone](https://github.com/tauten-dev/tauten/milestone/14).

**Proof-side adoption for a project that keeps its own gate, and a shared baseline.** Both asked for by Gripsack after its 0.7.0 adoption.

1. [#118](https://github.com/tauten-dev/tauten/issues/118) **ADOPTING route "An existing proof gate", with a fixture.** The `TAUTEN-PROOFS` lines a gate must print, which of them check-time subsumption needs and which only ship reuse needs, and what is lost without `[gate] try`. `fixtures/own-gate`, a hand-written gate script whose record subsumes the `TAU-N001` and `TAU-P003` sites of a claimed function. The fixture found no gap, so no RFC.
2. [#120](https://github.com/tauten-dev/tauten/issues/120) **`--structure-only` and a shared baseline.** A run judges only the baseline entries it could have matched.

## 0.9.1 (released 2026-12-05)

0.9.0 plus a re-runnable publish step. `cargo-tauten` 0.9.0 was never
published, because the crates.io index was slow to list `tauten-check`.

## 0.9.0 (released 2026-12-05)

[Milestone](https://github.com/tauten-dev/tauten/milestone/15).

**Machine proofs for Gripsack's converge loop, and faster ship runs for Writfold.**

1. [#121](https://github.com/tauten-dev/tauten/issues/121) **`rsys_inv_of_spec`.** The step premise as an Aeneas triple.
2. [#122](https://github.com/tauten-dev/tauten/issues/122) **Crashes that restart the machine.** `Crash`, `SysCrashReachable` and `RSysCrashReachable`, additive beside the existing relations. RFC (accepted): [crash-restart reachability](rfcs/2026-12-05-crash-restart-reachability.md).
3. [#117](https://github.com/tauten-dev/tauten/issues/117) **Runs of an extracted machine, and quiet runs under a measure.** `rrun`, `QuietReachable`, `rsys_quiet_bounded`, `rsys_quiet_converges`, `rsys_quiet_can_finish`. RFC (accepted): [quiet runs of extracted machines](rfcs/2026-12-04-quiet-runs-of-extracted-machines.md). Shipped without waiting on [#69](https://github.com/tauten-dev/tauten/issues/69), at Gripsack's request; the RFC's decision log says why.
4. [#124](https://github.com/tauten-dev/tauten/issues/124) **Field notation binds only through a type.** Fewer `lean:` inputs per claim; Writfold's measured re-runs fell from 476 to 4 on one release. Zero `uses` misses on tauten's 76 claims.
5. `proofs try` reads comma lists and refuses names nothing declares (Writfold #401).

Carried: [#125](https://github.com/tauten-dev/tauten/issues/125) (keep passing calibrations of a failed run; needs an RFC).

## 0.4.0 (released 2026-11-30)

[Live pickup order](https://github.com/tauten-dev/tauten/milestone/10).

**Credit and bindings an adopter can rely on.** Each item removes something an adopter holds in a baseline or checks by hand today. Every decision is proved before it is wired. There is no record format change and no recalibration.

1. [#89](https://github.com/tauten-dev/tauten/issues/89) **Subsumption for a function that is total under the allocation bound.** A function that grows a `Vec` can never have an unconditional total theorem, so two adopters carry findings no proof can close. Credit is given only when the `total` theorem's hypotheses are all instances of the shipped assumption `ALLOC.object-size` over the function's own input collections; the site is reported "subsumed under" and counted apart. New kernel logic first: `outcome::total_ok`, `subsume::ground`, `subsume::credit`. Step 1 changes no CLI and has a no-fit exit. RFC: [subsumption under the allocation bound](rfcs/2026-11-30-subsumption-under-allocation-bound.md).
2. [#88](https://github.com/tauten-dev/tauten/issues/88) **`TAU-H002`: rejected at step 1 (no fit), 2026-11-30.** A package override `overflow-checks = true` traps only non-generic, non-inlined code of the crate; generic and `#[inline]` code takes the instantiating crate's setting (rustc 1.98.0, with and without LTO), so a clean kernel-scoped rule would be unsound. The TAU-H001 explanation now documents the override as an adopter-side option with that limit. RFC: [kernel overflow checks](rfcs/2026-11-30-kernel-overflow-checks.md) (rejected, with reopen conditions).
3. [#96](https://github.com/tauten-dev/tauten/issues/96) **A stamp is bound to its subject, its incarnation and its revision.** The shipped carrier accepts a stamp minted for another instance at an equal revision. The comparison becomes the proved `stamp::verify`; `Marked` replaces `Versioned`, which is a breaking change with no shim. It unblocks the Strop boundary trial ([#110](https://github.com/tauten-dev/tauten/issues/110)). RFC: [subject-bound stamps](rfcs/2026-11-30-subject-bound-stamps.md).
4. [#113](https://github.com/tauten-dev/tauten/issues/113) **A lock on the shape of persisted types.** Declared items, a committed fingerprint per shape, and `TAU-R005` until a change has a recorded disposition (`identical`, `rewritten`, `migrated`). The decisions are the existing `binding::fresh` and `registry::conserves`; the scanner is tested and its blind spots are listed. Asked for by Gripsack's upgrade retro ([gripsack#419](https://github.com/gripsack-dev/gripsack/issues/419)); it is the lock half of [#25](https://github.com/tauten-dev/tauten/issues/25). RFC: [persisted-shape lock](rfcs/2026-11-30-persisted-shape-lock.md).

**Waits on:** nothing. **Cut line:** [#89](https://github.com/tauten-dev/tauten/issues/89) and [#96](https://github.com/tauten-dev/tauten/issues/96) make the release ([#88](https://github.com/tauten-dev/tauten/issues/88) ended in its no-fit); [#113](https://github.com/tauten-dev/tauten/issues/113) may carry to the next one. The adopter trials the RFCs name (a copy of Strop's kernel for [#89](https://github.com/tauten-dev/tauten/issues/89), a copy of Gripsack for [#113](https://github.com/tauten-dev/tauten/issues/113)) are evidence and never hold the tag.

## 0.5.0 (released 2026-11-30)

[Live pickup order](https://github.com/tauten-dev/tauten/milestone/11).

**Tested evidence, with the verdict decided by the kernel.** The owner authorized a scenario-testing experiment on 2026-11-27 ([#103](https://github.com/tauten-dev/tauten/issues/103)) and accepted its [RFC](rfcs/2026-11-27-executable-property-playground.md) on 2026-11-30, with **kernel first** as the answer to its first question. The runner's pass, shrink and replay verdicts go through `control::admit`, `binding::fresh` and a small `campaign` kernel module, not through new unproved code; the code lands in the repository and runs in the gate before anything is called exercised; and the first real trial is on tauten's own CLI.

1. [#103](https://github.com/tauten-dev/tauten/issues/103) **The `campaign` kernel module, then the runner.** Seven theorems and seven mutants through the proofs gate first; then `playground/scenarios` with the queue example, its planted defect and a no-op control, on the native environment the RFC specifies. Results earn the `Tested` badge and nothing more.
2. [#112](https://github.com/tauten-dev/tauten/issues/112) **Trial on tauten's own CLI: ship-level reuse agrees with a full run under generated edits.** The full run is the oracle; the defects fixed by [#79](https://github.com/tauten-dev/tauten/issues/79) and [#80](https://github.com/tauten-dev/tauten/issues/80) are the planted faults. 0.6.0 uses it as the regression oracle for its two narrowing steps.

**Waits on:** nothing. It is isolated in its own package and one new kernel module, so it can be built beside 0.4.0. **Cut line:** [#103](https://github.com/tauten-dev/tauten/issues/103) makes the release; [#112](https://github.com/tauten-dev/tauten/issues/112) follows on `main` and may carry. At most two minutes of gate time for [#103](https://github.com/tauten-dev/tauten/issues/103) and five for [#112](https://github.com/tauten-dev/tauten/issues/112).

The external trials ([#105](https://github.com/tauten-dev/tauten/issues/105), [#106](https://github.com/tauten-dev/tauten/issues/106), [#107](https://github.com/tauten-dev/tauten/issues/107)), the per-case Docker backend ([#104](https://github.com/tauten-dev/tauten/issues/104)) and behavioural contracts ([#109](https://github.com/tauten-dev/tauten/issues/109), [#110](https://github.com/tauten-dev/tauten/issues/110)) are in `later` with triggers. They are adopter evidence or wait on evidence, and none of them holds a tauten tag. Their two RFCs ([environments](rfcs/2026-11-27-scenario-environments-and-replay.md), [contract testing](rfcs/2026-11-27-component-contract-testing.md)) stay drafts; each says why in its decision log.

## 0.6.0 (released 2026-11-30)

[Live pickup order](https://github.com/tauten-dev/tauten/milestone/12).

**A record that says how it was made, and ship reuse bound to what made it.** One record format change (version 3) and one recalibration for every adopter, taken once: the binding changes are batched. RFC: [record provenance and ship bindings](rfcs/2026-11-30-record-provenance-and-ship-bindings.md).

1. [#85](https://github.com/tauten-dev/tauten/issues/85) **The record says how it was produced**: the tool, the level and, per mutant result, whether this run observed it or carried it and from which commit. `proofs --check-record --require-level full` answers a release step's question without running the gate. New kernel logic first: `provenance::meets`.
2. [#91](https://github.com/tauten-dev/tauten/issues/91) **Ship binds the gate's own files and the tool identity the gate reports.** A changed gate script or a re-pushed image is no longer reused across; a moved identity stops the run. This step only adds inputs.
3. [#94](https://github.com/tauten-dev/tauten/issues/94) **Narrower proof-file mention binding**, with a control: the audit reports the declarations each theorem's checked proof uses, and a claim the scanner under-bound is never reused.
4. [#92](https://github.com/tauten-dev/tauten/issues/92) **Finer reuse for exact-set mutants.** A mutant is bound to the import cone of the translation files it changes, in place of every Lean file; completeness rests on Lean's module system. It helps a split translation (Writfold's layout) and changes nothing for a single translation file. No-fit exit: the binding stays "every Lean file".
5. [#76](https://github.com/tauten-dev/tauten/issues/76) **Measure Lake's selective rebuild on a split translation**, on the binding of the previous item. Its trigger is met ([#79](https://github.com/tauten-dev/tauten/issues/79) shipped, [#82](https://github.com/tauten-dev/tauten/issues/82) closed). A measurement: it never holds the tag, and a verdict cache still needs its own RFC.

**Waits on:** [#85](https://github.com/tauten-dev/tauten/issues/85) and [#91](https://github.com/tauten-dev/tauten/issues/91) on nothing. [#94](https://github.com/tauten-dev/tauten/issues/94) and [#92](https://github.com/tauten-dev/tauten/issues/92) narrow what reuse binds, which is where the last two reuse defects were; they wait for [#112](https://github.com/tauten-dev/tauten/issues/112) on `main`, or its recorded no-fit. **Cut line:** the four binding items ship together or not at all. If a narrowing step is not ready it waits for the next recalibration; it is not shipped alone.

## Parked from the 2026-11-30 RFC pass

One issue ended in its RFC's no-fit exit: [#88](https://github.com/tauten-dev/tauten/issues/88) (above). The ideas inside the RFCs that did not pass, each with what a project does instead and what would reopen it, are in [#30](https://github.com/tauten-dev/tauten/issues/30) under "RFC pass for 0.4.0 to 0.6.0". In short:

- **Dropped:** a project marking its own assumption as grounds for subsumption; the kernel judging which disposition fits a shape change; finding persisted types automatically; comparing a lock with the previous Git commit; keeping `Versioned` beside `Marked`.
- **Parked with a trigger:** binding to exactly what Lean reports a proof uses; an identity command before the ship plan; a no-assumption theorem shape for allocation failure; checking the element-size literal; a `#[marked]` helper and wide identities; a mutant verdict cache; splitting tauten's own translation; the derive of [#25](https://github.com/tauten-dev/tauten/issues/25).

## 0.3.0

**A check an adopter can require.** Writfold is about to make `cargo tauten check` a required step, and Gripsack and Strop could not run the cheapest useful trial. Today a stale record is indistinguishable from 182 new kernel errors, any edit under the kernel crate withdraws every subsumption, and a kernel crate cannot be checked without building the workspace.

1. [#101](https://github.com/tauten-dev/tauten/issues/101) **Check-time freshness per claim.** The decision stays the proved `binding::fresh`; what changes is which inputs it is given, so that an edit the translation cannot see no longer stales a claim. First, because [#99](https://github.com/tauten-dev/tauten/issues/99) and [#100](https://github.com/tauten-dev/tauten/issues/100) are stated in its terms. Needs an RFC with the proof obligations stated, even if they are "the existing theorems, new inputs".
2. [#99](https://github.com/tauten-dev/tauten/issues/99) **Retiring a spent `[[amend]]` stales nothing it does not affect.** Falls out of the previous item if amendments leave the fingerprint; otherwise a small retire step.
3. [#100](https://github.com/tauten-dev/tauten/issues/100) **A stale record is one finding of its own**, with a stable ID and a JSON marker on the sites it explains. Same RFC as [#101](https://github.com/tauten-dev/tauten/issues/101).
4. [#87](https://github.com/tauten-dev/tauten/issues/87) **`--package` for `check` and `obligations`**, with workspace-wide rules reported as not run, never clean. Gripsack's one hard blocker for a kernel-only gate ([gripsack#419](https://github.com/gripsack-dev/gripsack/issues/419)), so it is proposed for the cut line. No-fit exit: document the one-member-workspace recipe.
5. [#93](https://github.com/tauten-dev/tauten/issues/93) **Show the ship plan without starting the gate.** Read-only. It also makes the planner testable without Lean, which [#112](https://github.com/tauten-dev/tauten/issues/112) uses.
6. [#86](https://github.com/tauten-dev/tauten/issues/86) **A versioned agent profile that can be refreshed**, and a finding when the committed copy is stale.

**State (2026-11-29):** done. Both RFCs were accepted with their defaults and implemented; all six issues are closed on `main` (integration 0c0dc93, proof record 65/65 claims, record version 2), released as 0.3.0.

**RFCs to have accepted first (both drafted 2026-11-28):** [check-time freshness](rfcs/2026-11-28-check-time-freshness.md) for (a) and [read-only adoption additions](rfcs/2026-11-28-read-only-adoption-additions.md) for (b). Adopter asks that did not pass, with what a project does instead, are in [#30](https://github.com/tauten-dev/tauten/issues/30) (adoption review, 2026-11-28). The groups: (a) check-time freshness and the stale-record finding ([#99](https://github.com/tauten-dev/tauten/issues/99) to [#101](https://github.com/tauten-dev/tauten/issues/101)); (b) the three read-only additions ([#93](https://github.com/tauten-dev/tauten/issues/93), [#87](https://github.com/tauten-dev/tauten/issues/87), [#86](https://github.com/tauten-dev/tauten/issues/86)), which by [the RFC rules](rfcs/README.md#when-an-rfc-is-required) need one because each adds a flag, a finding or an output line. One short RFC can cover all three, or the owner can waive it per item.

## 0.2.2

**Adoption plumbing: nothing here adds a verdict, a finding or a file format, so nothing waits on an RFC.** This is what the main agent can pick up the day 0.2.1 is tagged, while the 0.3.0 RFCs are drafted and reviewed.

1. [#102](https://github.com/tauten-dev/tauten/issues/102) **A checksummed prebuilt `cargo-tauten`.** A GitHub release per tag with one Linux binary and `SHA256SUMS`, built by the existing release workflow, and the qualified Rust toolchain named in the release notes. Writfold's adoption stalled a week on having no pinned artifact. The toolchain-mismatch warning (item 3 of the issue) is a new stable ID: it ships only with a short RFC, otherwise it stays documentation.
2. [#90](https://github.com/tauten-dev/tauten/issues/90) **The total-shape audit as its own Lean module**, vendorable like `Tauten.Machine`. The template gate's output must be byte-identical before and after. Two adopters accept conditional claims without knowing it because they have no such audit.
3. [#97](https://github.com/tauten-dev/tauten/issues/97) **MAPPING.md says what ships.** Include the limits of the contract macros recorded in the [contracts draft](rfcs/2026-11-27-component-contract-testing.md#existing-tauten-abstractions): `ensures` checks only `Ok`, a violation does not roll back effects, `old` takes `Copy` values.
4. [#98](https://github.com/tauten-dev/tauten/issues/98) **An interrupted gate run keeps its finished calibrations.** A side file outside the record; reuse decided by the proved `binding::fresh` under the bindings ship reuse already uses; never promoted into `claims.json` without a completed run. If the implementation needs anything beyond that, stop and write an RFC. This pays for itself in every later release qualification.
5. [#62](https://github.com/tauten-dev/tauten/issues/62) **Real two-parent reconcile.** Exercised 2026-11-28: byte-identical regenerated translation, pending refused as evidence, promotion on the merge gate, ship equal to full on two later commits.

**Released 2026-11-29.** All five issues are closed; the milestone is closed.

## 0.2.1

[Live pickup order](https://github.com/tauten-dev/tauten/milestone/7) · [release checklist and blockers](https://github.com/tauten-dev/tauten/issues/83).

**Make ship-level proof reuse trustworthy before making it faster.** Writfold now
[builds a split translation](https://github.com/writfold-dev/writfold/commit/3b49ee6f8edbf1c2b2b31da0881fe840e77ce4be)
but keeps an unbuilt single file for Tauten’s dependency scan. It also
[spent 5,779 seconds recalibrating before a known registry weakening was refused](https://github.com/writfold-dev/writfold/blob/010420beb1174a610754a555429fa1da8adc143b/docs/rfcs/2026-11-22-release-speed.md#L96-L105).
Neither problem requires adopting a common gate.

1. **Start with [#79](https://github.com/tauten-dev/tauten/issues/79), then [#80](https://github.com/tauten-dev/tauten/issues/80).** A caller’s inputs must include callees in other extracted files. A mutant name does not identify an unread definition. Where a binding cannot be established, rerun rather than carry an old kill. Compare ship and full on the same changed commit, starting with an established record; keep an unaffected claim as the reuse control.
2. **Independently, [#77](https://github.com/tauten-dev/tauten/issues/77) and [#81](https://github.com/tauten-dev/tauten/issues/81).** Check the existing TAU-R002 conservation rule before launching a recording gate; keep the final write guard. Check stock textual mutant sites before extraction. Passing either preflight is not proof evidence.
3. **[#75](https://github.com/tauten-dev/tauten/issues/75) and [#78](https://github.com/tauten-dev/tauten/issues/78).** Exercise an inert version bump separately for check-time subsumption and ship-time mutant selection. Document the cost of adding `[gate] try`; do not assume two arbitrary runners are interchangeable.
4. **[#83](https://github.com/tauten-dev/tauten/issues/83) closes the patch.** Compare claims, badges, assumptions and exact mutant witnesses, not just totals. The ordinary gate and full proofs remain mandatory on the exact tag commit; owner approval precedes tagging. No new public command or record format is in scope.

**State (2026-11-28):** all six fixes are implemented on [PR #95](https://github.com/tauten-dev/tauten/pull/95); what remains is [#83](https://github.com/tauten-dev/tauten/issues/83): merge, the full proofs gate on the merged commit, a real-tool ship-versus-full comparison on one changed commit, and owner approval to tag. The former stretch item [#62](https://github.com/tauten-dev/tauten/issues/62) moved to [0.2.2](#022) so that this milestone holds exactly what the tag waits for. No adopter timing, pin change or migration gates 0.2.1.

**Released 2026-11-28.** [#83](https://github.com/tauten-dev/tauten/issues/83) closed the patch; the milestone is closed.

## Five primitives

The roadmap reduces about sixty proposals (a durability plan, a survey of seven Rust projects, and a survey of safety mechanisms in other languages and the C++ safety-profile proposals) to five general primitives:

| Primitive | What it decides | Absorbs |
|---|---|---|
| **Controls and badge** | whether a set of checks passed (exact set; a timeout, missing tool or empty inventory never passes; a negative control must fail for its named reason), and which badge a claim earns: proved, proved under named assumptions, bounded, tested | claim outcomes, named assumptions, mutants, negative model-checker configs, reject fixtures |
| **Binding** | whether a recorded result is still about the current inputs | fingerprints, drift checks, generated files, persisted evidence, stamps |
| **Machine** | step functions over state, with a Lean induction library and replay | protocols, atomic publish, crash recovery, the explorer |
| **Registry** | that nothing may be quietly removed or weakened | the baseline ratchet, theorems and mutants per claim, assumptions that may not grow |
| **Effect row** | that a signature's capabilities match its declared effects | TAU-F001, later a declared label table |

## 0.0.6 (released 2026-11-21)

Proof records an adopter can recover, and advice that works. Triaged
2026-11-21 (Fable plan; #57 and #59 admitted from adopter reports, #58
deferred to 0.1.0).

| Issue | Item | State |
|---|---|---|
| [#51](https://github.com/tauten-dev/tauten/issues/51) | An empty claim inventory never passes | closed |
| [#52](https://github.com/tauten-dev/tauten/issues/52) | A missing proof tool leaves the record untouched, so a retry works | closed |
| [#50](https://github.com/tauten-dev/tauten/issues/50) | `proofs reconcile`: a two-parent merge is pending until its merge commit is proved | closed |
| [#53](https://github.com/tauten-dev/tauten/issues/53) | Release publishes only after the gate and the full proofs pass on the tagged commit | closed |
| [#49](https://github.com/tauten-dev/tauten/issues/49) | `proofs draft`: reviewable claim entries | closed; `--inventory` on a real custom gate follows in [#61](https://github.com/tauten-dev/tauten/issues/61) |
| [#57](https://github.com/tauten-dev/tauten/issues/57) | TAU-N002 no longer promises a proof discharge | closed |
| [#59](https://github.com/tauten-dev/tauten/issues/59) | TAU-X001: shared test modules (advice, and the accepted `allow(dead_code)` exemption) | closed |

Release criteria: the CI gate and the full proofs gate pass on the tagged
commit, which `release.yml` now enforces before publishing (#53). The owner
dropped the writfold comparison for #49 as a release gate (#61).

## 0.0.5 (released 2026-11-21)

A proof loop an adopter can live with: a mutant verdict says exactly what
broke, a small kernel edit re-proves only what it touched, and a
dependency's proof can be cited. Also ships everything done since 0.0.4.
Triaged 2026-11-20 (Fable plan; #40 and #47 merged into #39, #43 and #45
declined and parked in #30).

| Issue | ID | Item | Days | Depends on |
|---|---|---|---|---|
| [#21](https://github.com/tauten-dev/tauten/issues/21) | B6 | Declared layers inside a tier, decided by the proved order | 1.5 | — (implemented) |
| [#46](https://github.com/tauten-dev/tauten/issues/46) | — | Fast stage builds the extracted Lean, so Lean decides | 0.5 | A4 |
| [#42](https://github.com/tauten-dev/tauten/issues/42) | — | Gate stages run as the invoking user; root is a recorded opt-in | 0.5 | — |
| [#39](https://github.com/tauten-dev/tauten/issues/39) | — | Exact direct mutant failures, reported apart from affected claims | 1.5 | S2 |
| [#36](https://github.com/tauten-dev/tauten/issues/36) | D2 | Cadence levels and incremental proofs: ship, verify --level | 3 | S4 |
| [#48](https://github.com/tauten-dev/tauten/issues/48) | A7b | Inherit a dependency's shipped claim | 1 | A7, D2 |

Release criteria: all six closed with their fixtures in the gate; the CI
gate, the proofs gate and the scanner mutation gate green on the tagged
commit, `proofs/claims.json` recorded on it; D2 measured on writfold (a
one-function kernel edit re-proves in under 15 minutes, or its no-fit exit
is recorded); STATUS.md and this file current.

Released 2026-11-21 with every criterion met except the writfold D2
measurement, which the owner deferred past the release (writfold's record
does not yet carry inputs; it needs one full writfold run first). Measured on
tauten instead: a one-function kernel edit re-proves in 89 s (docs/STATUS.md).

Done before 0.0.5 (closed 2026-11-19/20): S1–S4, A1–A8, A11, A12, D3,
T4–T7, #41, #44.

## 0.1.0

Released 2026-11-21. Rescoped the same day (owner, on a Fable review): the
release ships what tauten itself implements and proves. Done:
[#54](https://github.com/tauten-dev/tauten/issues/54), [#55](https://github.com/tauten-dev/tauten/issues/55),
[#58](https://github.com/tauten-dev/tauten/issues/58) (publication to a previously absent target, proved),
[#14](https://github.com/tauten-dev/tauten/issues/14) (shared proved helpers in `tauten-check-kernel`;
bounded reads moved to [#64](https://github.com/tauten-dev/tauten/issues/64)) and
[#38](https://github.com/tauten-dev/tauten/issues/38) (docs, version bump, tag, site).
[#13](https://github.com/tauten-dev/tauten/issues/13) (A9, driver) and
[#35](https://github.com/tauten-dev/tauten/issues/35) (D1, shared gate) moved to 0.2: both depend on adopter
evidence, which does not gate a release. At that cut [#60](https://github.com/tauten-dev/tauten/issues/60), [#61](https://github.com/tauten-dev/tauten/issues/61) and [#62](https://github.com/tauten-dev/tauten/issues/62) went to `later`; see [0.2](#02) for the subsequent triage.

| Issue | ID | Item | Days | Depends on |
|---|---|---|---|---|
| [#7](https://github.com/tauten-dev/tauten/issues/7) | A3 | Manifest rule: overflow checks in release builds (TAU-H001) | 0.5 | — (in T4) |
| [#15](https://github.com/tauten-dev/tauten/issues/15) | A11 | Generated-file stage: regenerate and byte-compare | 0.5 | S4 (in D1) |
| [#6](https://github.com/tauten-dev/tauten/issues/6) | A2 | Rule metadata and fail-closed facts: no heuristic blocks or passes | 1.0 | — (in T5–T7) |
| [#8](https://github.com/tauten-dev/tauten/issues/8) | A4 | Replace the kernel shape lint with a fast extract-only stage | 1.0 | — |
| [#16](https://github.com/tauten-dev/tauten/issues/16) | A12 | Agent profile: the architecture on one page; cargo tauten new | 0.5 | A5, A6 |
| [#12](https://github.com/tauten-dev/tauten/issues/12) | A8 | Assumptions in the gate: derived, satisfiable, inherited | 1.5 | S3, A1 |
| [#14](https://github.com/tauten-dev/tauten/issues/14) | A10 | tauten-kernel-std: shared proved helpers and bounded reads | 2.0 | S4, A8 |
| [#5](https://github.com/tauten-dev/tauten/issues/5) | A1 | Registry conservation: one ratchet for every may-not-weaken list | 1.5 | S3 |
| [#10](https://github.com/tauten-dev/tauten/issues/10) | A6 | Machine: step-function trait, Lean induction library, replay | 1.5 | — |
| [#9](https://github.com/tauten-dev/tauten/issues/9) | A5 | Evidence that cannot go stale: Permit, stamps, derived bindings | 2.5 | S4 |
| [#11](https://github.com/tauten-dev/tauten/issues/11) | A7 | Atomic publish, proved: old-or-new and durable under named FS laws | 3.5 | A6, S3 |
| [#31](https://github.com/tauten-dev/tauten/issues/31) | T4 | Exceptions into the kernel; scanner sees cfg_attr, groups, tests/ | 3 | — |
| [#32](https://github.com/tauten-dev/tauten/issues/32) | T5 | Compiler mapping, rule applicability and the exit verdict, proved | 2 | — |
| [#33](https://github.com/tauten-dev/tauten/issues/33) | T6 | Structure rules and Unparsed facts decided by the kernel | 1 | — |
| [#34](https://github.com/tauten-dev/tauten/issues/34) | T7 | Scanner mutation gate and a rewritten TRUST.md | 1.5 | T4–T6 |
| [#36](https://github.com/tauten-dev/tauten/issues/36) | D2 | Cadence levels and incremental proofs: ship, verify --level | 3 | S4, D1 |
| [#37](https://github.com/tauten-dev/tauten/issues/37) | D3 | Obligations: arithmetic and indexing findings as proof obligations | 2 | D1 |
| [#38](https://github.com/tauten-dev/tauten/issues/38) | D8 | Site, README and rustdoc for 0.1.0; release | 2–3 | everything above |

About 44 days as first planned. A9 and D1 were cut to 0.2 (2026-11-21); if more must shrink, cut bounded reads in A10 next. Never cut S2, S3, S4, A1, A2 or A8: they are what makes every later badge and every "enforced" label true.

## 0.2

**Goal:** make partial adoption useful. A team should be able to try the checker without changing release policy, reuse one Lean theorem without taking a runtime dependency, or draft claims without trusting a second ledger. The [0.1.0 release run](https://github.com/tauten-dev/tauten/actions/runs/44953176654) passed the gate and full proofs and published from `719d4e9`. The public proofs image already exists.

- **Writfold:** the [main-branch adoption record](https://github.com/writfold-dev/writfold/blob/bb9d8fa637b2f4feec5445ed91d63c8db249b3a4/docs/writfold/tauten-adoption.md#L24-L37) distinguishes the non-gating lint baseline, the custom native proof gate and its recorded claims. The owner [approved overflow checks](https://github.com/writfold-dev/writfold/issues/73#issuecomment-7063879621); the [dev.15 pin change](https://github.com/writfold-dev/writfold/commit/67f11e62541feed88fd123b72e8e1010163c1fdb) uses Tauten `eb1b594`, **not** a released Writfold move to Tauten 0.1. Its [manifest](https://github.com/writfold-dev/writfold/blob/67f11e62541feed88fd123b72e8e1010163c1fdb/proofs/claims.toml#L1-L10) supplies a gate command, not the audited `[gate] try` entry that `proofs draft` needs.
- **Gripsack:** the [0.58 candidate's proof image](https://github.com/gripsack-dev/gripsack/blob/c62afc5c05087e9e261b68fce1744f0f6301eeef/proofs/Dockerfile#L96-L103) takes one checksum-pinned Lean module and its license. The [publication proof](https://github.com/gripsack-dev/gripsack/blob/c62afc5c05087e9e261b68fce1744f0f6301eeef/proofs/Protocol/Publication.lean#L95-L140) builds a total model to use world induction. Separately, its [diagnostics trial](https://github.com/gripsack-dev/gripsack/issues/383#issuecomment-7063883177) ended **advisory**: no baseline, mandatory gate, runtime change or evidence of a storage defect.

| Pickup | Issue | Return and cost | Exit |
|---|---|---|---|
| 1 | [#65](https://github.com/tauten-dev/tauten/issues/65) Rustdoc | Five known warnings; small patch, every API reader benefits. | Fix all five at their declarations; the gate runs all-features workspace docs with warnings denied. |
| 2 | [#64](https://github.com/tauten-dev/tauten/issues/64) Bounded capability reads | The one item that changes what 0.2 ships; the break is what justifies the minor bump. Reuses budget arithmetic proved in 0.1. | [Accepted read contract](rfcs/2026-11-21-bounded-capability-reads.md): `Limit<Bytes>` required, typed `TooLarge`, `compile_fail` for the 0.1 call, Breaking changelog section, `Env::only`. |
| 3 | [#60](https://github.com/tauten-dev/tauten/issues/60) `rsys_inv_of_step` | The missing fourth induction corner; one three-case proof helps any result-returning machine with a world. | [Accepted lemma](rfcs/2026-11-21-result-world-induction.md) plus a non-vacuous miniature, audited and mirrored in the template. Adopter trial is [#69](https://github.com/tauten-dev/tauten/issues/69) (later). |
| 4 | [#68](https://github.com/tauten-dev/tauten/issues/68), [#66](https://github.com/tauten-dev/tauten/issues/66) Website and onboarding | #68: Rules headings, feedback link, README wording against the 0.1.0 pin. #66: advisory trial, opt-in CI ratchet and proof-only reuse. | #68 live now; #66 with source examples in core and `build.py --check` green. Re-pin and captures belong to the release issue. |
| 5 | [#61](https://github.com/tauten-dev/tauten/issues/61) Custom claim inventory | Evidence only; capped at half a day on a disposable Writfold clone. | A matching draft (RFC `complete`) or a recorded **no fit** with specific mismatches filed (RFC stays `partial`). Never gates a tag. |
| 6 | [#62](https://github.com/tauten-dev/tauten/issues/62) Real merge reconciliation | Stretch: tauten-only evidence for a shipped command covered only by a stand-in test. | As in the issue; non-blocking. |

**Release line:** [#70](https://github.com/tauten-dev/tauten/issues/70) cuts 0.2.0 once #65, #64 and #60 are closed: Breaking changelog section, publish order with the new `tauten → tauten-check-kernel` edge, gate and full proofs on the tag commit, then the site re-pin. #61, #62, #66 and the adopter follow-ups may carry forward. Neither adopter has to migrate, ship or weaken its gate; never turn a missing comparison into a parity claim.

Moved to later during grooming: [#35](https://github.com/tauten-dev/tauten/issues/35) (shared-gate fit). Its positive exit is entirely adopter-side and its no-fit exit (public image, native gates kept) already describes today.

## Later (not scheduled)

The [later milestone](https://github.com/tauten-dev/tauten/milestone/4) keeps these issues open. The five-primitives design and original acceptance controls still apply; the change is what warrants picking each one up. Rows are ordered by how close each trigger is (curated 2026-11-30, notes added 2026-12-04): the first three are met by a released milestone.

| Issue | Defer until / cheaper alternative |
|---|---|
| [#110](https://github.com/tauten-dev/tauten/issues/110) Contract trial: Strop prepared edits | When 0.4.0 ships the subject-bound stamp ([#96](https://github.com/tauten-dev/tauten/issues/96)): the stale and wrong-subject laws are then refused by the carrier, and the trial reports whether Strop's boundary fits it and which laws still need a test. Adopter evidence. Since 2026-12-09 it also owns the question of [#128](https://github.com/tauten-dev/tauten/issues/128): a change contract written before the fix, checked before, after and against a wrong fix. Waits for Strop's headless driver ([strop#479](https://github.com/stropdev/strop/issues/479)). |
| [#105](https://github.com/tauten-dev/tauten/issues/105) Scenario trial: Strop ([#106](https://github.com/tauten-dev/tauten/issues/106), Gripsack, moved to 0.11.0 on 2026-12-09, renumbered [0.14.0](#0140-was-0110) on 2026-12-18) | #105 waits for Strop's headless driver ([strop#479](https://github.com/stropdev/strop/issues/479)); both trials took the differential-model and cadence-timing questions of [#129](https://github.com/tauten-dev/tauten/issues/129). After [#103](https://github.com/tauten-dev/tauten/issues/103) and [#112](https://github.com/tauten-dev/tauten/issues/112) are on `main`. Adopter evidence for whether the runner's interface survives two unrelated executables; the laws stay project-owned. If Hypothesis inside Gripsack's pytest suite is the cheaper home, record the no-fit and move that work to Gripsack. Never gates a tauten release. |
| [#107](https://github.com/tauten-dev/tauten/issues/107) Scenario trial: Writfold gate freshness | After [#112](https://github.com/tauten-dev/tauten/issues/112), which tests the same binding property on tauten itself. A third external trial adds little to the generality question; pick it up when Writfold wants the test, not to complete a set. |
| [#69](https://github.com/tauten-dev/tauten/issues/69) `rsys_inv_of_step` adopter trial | #60 shipped. Await a real adopter proof using a pin that contains the lemma, or a documented no-fit; no downstream pin change is required. Gripsack's proofs over its converge machine are that trial ([gripsack#504](https://github.com/gripsack-dev/gripsack/issues/504), open); [#117](https://github.com/tauten-dev/tauten/issues/117) shipped in 0.9.0 without waiting for it. |
| [#25](https://github.com/tauten-dev/tauten/issues/25) Schema derive and generated decoder | The lock half is [#113](https://github.com/tauten-dev/tauten/issues/113) (0.4.0). What stays is the derive whose trait bounds make the compiler decide which types a shape reaches, and a bounded decoder on `version::admit`. Pick up when a lock in use misses a change in a field type that was not declared. |
| [#23](https://github.com/tauten-dev/tauten/issues/23) Claim ledger | Compare a rendering of an existing reviewed record to [Writfold’s published assurance map](https://github.com/writfold-dev/writfold/blob/010420beb1174a610754a555429fa1da8adc143b/docs/guide/assurance.md). [Gripsack’s ledger](https://github.com/gripsack-dev/gripsack/issues/313) still depends on protocol evidence. Rendering does not require a new inventory or verdict. It is also where a tested law ([#109](https://github.com/tauten-dev/tauten/issues/109)) or a scenario result ([#103](https://github.com/tauten-dev/tauten/issues/103)) would be recorded: until then the playground's results stay out of `claims.json`. Since 2026-12-09 its first step also covers a per-claim report for a pull request, the difference between two records ([#134](https://github.com/tauten-dev/tauten/issues/134)). |
| [#109](https://github.com/tauten-dev/tauten/issues/109) Behavioural contracts across a boundary | When [#23](https://github.com/tauten-dev/tauten/issues/23) gives tested laws a place in the record, [#110](https://github.com/tauten-dev/tauten/issues/110) has reported, and a second boundary in another project shows reuse. The composition decision is already proved; the [contracts RFC](rfcs/2026-11-27-component-contract-testing.md) stays a draft and says why. Until then the three-check method is guidance, not a tauten feature. |
| [#104](https://github.com/tauten-dev/tauten/issues/104) Per-case Docker backend | When a retained trial records contamination or host exposure that a fresh directory, a cleared environment and the gate container did not prevent. Tested-only edge code; the [backend RFC](rfcs/2026-11-27-scenario-environments-and-replay.md) stays a draft, and the native environment it described is in the accepted playground RFC. |
| [#71](https://github.com/tauten-dev/tauten/issues/71) Custom inventory | Four distinct authoring gaps, not four failed proofs, kept in one issue since 2026-12-27. If an adopter asks to retry [the 108/160 comparison](https://github.com/tauten-dev/tauten/issues/61#issuecomment-7071276444), start with the missing checked subject. |
| [#35](https://github.com/tauten-dev/tauten/issues/35) Shared-gate fit | Schedule only when an adopter asks to delete its fork. Writfold now has recorded inputs; that is not a two-adopter comparison. The exact direct-failure fixture shipped in #39. [#118](https://github.com/tauten-dev/tauten/issues/118) (0.8.0) documents the opposite route, keeping the gate and reporting to the record; it does not meet this trigger. |
| [#19](https://github.com/tauten-dev/tauten/issues/19) Extensible effect rows | Bring an adopter-owned capability/label the fixed table cannot express. Try one generated table before a new configuration language. Gripsack 0.7's own port traits may be the first such capability; asked on [#114](https://github.com/tauten-dev/tauten/issues/114), not yet answered. |
| [#13](https://github.com/tauten-dev/tauten/issues/13) Storage driver (in 0.13.0 since 2026-12-27) | Map two real routines to the same commands first. Keep a staged short write followed by failure and ordering of later durable replacements; don't retrofit Gripsack's filesystem to a simulator. The owner already chose a `tauten` feature. Since 2026-12-09 the mapping step also compares an explicit fault point, a replayable schedule and bounded enumeration on one real interrupted-write path ([#132](https://github.com/tauten-dev/tauten/issues/132)). |
| [#17](https://github.com/tauten-dev/tauten/issues/17) Multi-world explorer | First get a useful single-crash driver from #13. Then show a planted fault and replay in a second world; a finite search is bounded evidence only. |
| [#18](https://github.com/tauten-dev/tauten/issues/18) Recovery induction | Fit two protocols and name interference and recheck assumptions. Preserve [Gripsack's visible-but-not-durable counterexample](https://github.com/gripsack-dev/gripsack/issues/364#issuecomment-7063981545); a local crash model isn't a host guarantee. The undisturbed half (a quiet run ends) is [#117](https://github.com/tauten-dev/tauten/issues/117) (0.8.0) and needs no crash model. |
| [#30](https://github.com/tauten-dev/tauten/issues/30) Parked/rejected register | Index, not release work. Its recorded triggers, not a milestone move, reopen an idea. |

Moved out of `later` on 2026-11-30: [#76](https://github.com/tauten-dev/tauten/issues/76) (selective Lean rebuilds) to [0.6.0](#060), because [#79](https://github.com/tauten-dev/tauten/issues/79) shipped and [#82](https://github.com/tauten-dev/tauten/issues/82) closed; changed-claim-first full runs stay parked in [#30](https://github.com/tauten-dev/tauten/issues/30). It was not picked up in 0.6.0 and is in `later` again: after [#124](https://github.com/tauten-dev/tauten/issues/124) cut Writfold's ship re-runs from 476 to 4, pick it up when a full-level release run is still dominated by mutant rebuilds.

## Dropped from earlier plans

- **TAU-K004 (kernel proof-shape lint) and a shape-checking `#[kernel]` macro.** They would predict what the translation toolchain accepts, with false negatives, and the rule set would follow every toolchain release. Running the translation decides; see A4.
