# tauten RFCs

An RFC is the durable record of a decision that is costly to reverse or that
touches more than one part of tauten, together with its evidence. Work is
tracked in [GitHub issues](https://github.com/tauten-dev/tauten/issues) and
[milestones](https://github.com/tauten-dev/tauten/milestones), ordered in the
[roadmap](../ROADMAP.md). An RFC is the design behind an issue; it never
replaces the issue.

This process is adopted from writfold's (20 November 2026) so that the
owner's projects share one. The standing authorities sit above every RFC:
[AGENTS.md](../../AGENTS.md) and the acceptance gate there. Every accepted
proposal is general across projects, is decided by the proved kernel or the
compiler (anything weaker is labelled honestly), and fits the vision. An RFC
cannot waive any of those rules.

## When an RFC is required

Write an RFC before implementing:

- a new rule, lint, verb, flag, exit code, output line or JSON key, or a
  change to one that an existing project can notice (anything that would go
  in [CHANGELOG.md](../../CHANGELOG.md));
- a new or changed file format (`tauten.v2.toml`,
  `rules.toml`, `.facts.json`, lock files, ratchets);
- new or changed decision logic: what counts as proved, fresh, admitted,
  blocking, allowed or refused. Its proof obligations come first (below);
- a new kernel primitive, dependency or runtime component that limits future
  design;
- an exception to a rule in [AGENTS.md](../../AGENTS.md).

Bug fixes, refactors that keep behaviour, dependency upkeep, documentation
corrections and gate or release plumbing do not need one. Use an issue and a
commit that names it.

Research and planning agents write proposals as `draft` RFCs. A roadmap
issue whose design is fully stated in its body and in an accepted RFC (for
example the [roadmap RFC](2026-11-19-roadmap-five-primitives.md)) needs no
RFC of its own unless implementation changes that design.

## File and heading format

- Filename: `YYYY-MM-DD-kebab-title.md`. The date is the day drafting started
  and equals `created`. No number is allocated.
- Heading: `# RFC: Title`. The RFC id is the filename without `.md`.
- `0000-template.md` is reserved and is not an RFC.
- A retitled RFC keeps its filename. Revise the one file and record material
  changes in its decision log. Do not make `v2` or `final` copies.

## Frontmatter

```yaml
---
rfc: "2026-11-20-short-descriptive-title"
title: "Short descriptive title"
status: draft
implementation: not-started
authors:
  - handle
created: 2026-11-20
updated: 2026-11-20
issue: null
milestone: null
supersedes: []
superseded_by: []
blocked_on: []
---
```

- `status` is `draft`, `accepted`, `rejected` or `superseded`.
- `implementation` is `not-started`, `in-progress`, `partial`, `complete`,
  `removed` or `n/a`.
- `issue` is the tracking issue URL; `milestone` the milestone title or
  `null`.
- `blocked_on` names concrete dependencies: RFC ids, issue URLs or an owner
  question.
- `status` and `implementation` are recorded only in the frontmatter.

## Lifecycle

```text
draft ──owner decision──▶ accepted ──accepted replacement──▶ superseded
  └───owner decision──▶ rejected
```

- **Draft:** under design. A draft may be merged to `main`; nothing may be
  built on its authority.
- **Accepted:** the owner approved the decision and its boundaries.
  `implementation` advances as work lands, each commit naming the issue.
- **Rejected:** keep the file with a short rationale.
- **Superseded:** a later accepted RFC owns the decision. Link both ways.

Agents may draft RFCs and propose changes. Only the owner accepts or rejects
one.

## Proof obligations come first

An RFC that changes decision logic lists, before its design:

1. The kernel function in `crates/tauten-analyzer-kernel` or
   `crates/tauten-pool-kernel`, with its inputs and outputs.
2. The theorems to be proved in Lean (`proofs/V2Proofs/`) and the claim in
   `proofs/Audit.lean` that calibrates them.
3. What stays tested and unproved (fact extraction, configuration, file IO,
   rendering), and how each part is tested.

The proofs gate (drift, `lake build`, axiom audit, calibration) must pass before
the kernel is wired into the checker.

## Plans written before this process

Before 20 November 2026, plans were written as `docs/*.md` files. They are
now in [`docs/archive/`](../archive/README.md). Each has
a backfilled RFC record below whose frontmatter is current; the plan bodies
are unchanged, including their own status lines, which are historical.

## Registry

Rows are in creation order.

| RFC | Decision | Status | Implementation |
|---|---|---|---|
| [2026-11-18-plan-a](2026-11-18-plan-a.md) | Strict Rust profile instead of a new language ([PLAN.md](../archive/PLAN.md)) | accepted | partial |
| [2026-11-18-own-proofs](2026-11-18-own-proofs.md) | Lean proofs of tauten's own enforcement code ([PROOF-PLAN.md](../archive/PROOF-PLAN.md)) | accepted | complete |
| [2026-11-19-discipline](2026-11-19-discipline.md) | Code discipline + proofs ([DISCIPLINE-PROPOSAL.md](../archive/DISCIPLINE-PROPOSAL.md), [D0-SPEC.md](../archive/D0-SPEC.md)) | accepted | in-progress |
| [2026-11-19-toolkit-proofs](2026-11-19-toolkit-proofs.md) | Every toolkit decision in the proved kernel ([TOOLKIT-PROOF-PLAN.md](../archive/TOOLKIT-PROOF-PLAN.md)) | accepted | in-progress |
| [2026-11-19-roadmap-five-primitives](2026-11-19-roadmap-five-primitives.md) | Five general primitives; roadmap issues #1-#38 ([ROADMAP.md](../ROADMAP.md)) | accepted | in-progress |
| [2026-11-21-draft-claim-entries](2026-11-21-draft-claim-entries.md) | Reviewable claim-entry drafts from existing declarations and mutants ([#49](https://github.com/tauten-dev/tauten/issues/49)) | accepted | partial |
| [2026-11-21-recover-proof-records](2026-11-21-recover-proof-records.md) | Retry unavailable tools and recover generated proof artifacts on merge ([#50](https://github.com/tauten-dev/tauten/issues/50), [#52](https://github.com/tauten-dev/tauten/issues/52)) | accepted | complete |
| [2026-11-21-shared-test-module-allow](2026-11-21-shared-test-module-allow.md) | Accept a reasoned file-level `allow(dead_code)` in a non-root test module ([#59](https://github.com/tauten-dev/tauten/issues/59)) | accepted | complete |
| [2026-11-21-publish-absent-target](2026-11-21-publish-absent-target.md) | Companion theorems for atomic publish to an absent target ([#58](https://github.com/tauten-dev/tauten/issues/58)) | accepted | complete |
| [2026-11-21-bounded-capability-reads](2026-11-21-bounded-capability-reads.md) | Require an explicit byte limit on `ReadDir` and attenuate an `Env` snapshot ([#64](https://github.com/tauten-dev/tauten/issues/64)) | accepted | complete |
| [2026-11-21-result-world-induction](2026-11-21-result-world-induction.md) | One invariant lemma for result-returning machines and worlds, `rsys_inv_of_step` ([#60](https://github.com/tauten-dev/tauten/issues/60); adopter trial [#69](https://github.com/tauten-dev/tauten/issues/69)) | accepted | partial |
| [2026-11-27-executable-property-playground](2026-11-27-executable-property-playground.md) | Unpublished scenario runner on Proptest whose pass, shrink and replay verdicts are decided by the kernel (`control`, `binding`, `badge`, new `campaign`, kernel first); native environment per case ([#103](https://github.com/tauten-dev/tauten/issues/103), [#112](https://github.com/tauten-dev/tauten/issues/112)) | accepted | in-progress |
| [2026-11-27-scenario-environments-and-replay](2026-11-27-scenario-environments-and-replay.md) | Scenario backends: native limits, and a per-case Docker backend deferred behind a pickup trigger ([#104](https://github.com/tauten-dev/tauten/issues/104)) | draft | not-started |
| [2026-11-27-component-contract-testing](2026-11-27-component-contract-testing.md) | A consumer may rely only on laws the provider established, decided by `registry::conserves` and `badge::inherit`; provider, consumer and composition checks as controls ([#109](https://github.com/tauten-dev/tauten/issues/109), [#110](https://github.com/tauten-dev/tauten/issues/110)) | draft | not-started |
| [2026-11-28-bounded-build-resources](2026-11-28-bounded-build-resources.md) | Limit the proof gate's container and keep mutant jobs × Lean threads within the CPUs allowed ([#82](https://github.com/tauten-dev/tauten/issues/82)) | accepted | complete |
| [2026-11-28-check-time-freshness](2026-11-28-check-time-freshness.md) | `check` decides freshness per claim from named inputs with `binding::fresh`; a stale record is one finding (`TAU-R003`) and its sites are marked owed ([#101](https://github.com/tauten-dev/tauten/issues/101), [#99](https://github.com/tauten-dev/tauten/issues/99), [#100](https://github.com/tauten-dev/tauten/issues/100)) | accepted | complete |
| [2026-11-28-read-only-adoption-additions](2026-11-28-read-only-adoption-additions.md) | `check --package` with workspace rules reported not run, `proofs --plan`, a versioned agent profile that can be refreshed ([#87](https://github.com/tauten-dev/tauten/issues/87), [#93](https://github.com/tauten-dev/tauten/issues/93), [#86](https://github.com/tauten-dev/tauten/issues/86)) | accepted | complete |
| [2026-11-30-subsumption-under-allocation-bound](2026-11-30-subsumption-under-allocation-bound.md) | A function whose `total` theorem assumes only `ALLOC.object-size` over its own input collections is reported subsumed under it, counted apart; decided by `outcome::total_ok`, `subsume::ground` and `subsume::credit` ([#89](https://github.com/tauten-dev/tauten/issues/89)) | accepted | complete |
| [2026-11-30-kernel-overflow-checks](2026-11-30-kernel-overflow-checks.md) | `TAU-H002`: every kernel crate is compiled with overflow checks in release, by the workspace setting or a package override; decided by `manifest::crate_fact` and `manifest::workspace_fact` ([#88](https://github.com/tauten-dev/tauten/issues/88)) | rejected | partial |
| [2026-11-30-subject-bound-stamps](2026-11-30-subject-bound-stamps.md) | `Stamped` records a mark (subject, incarnation, revision) and `verify` is the proved `stamp::verify`; `Marked` replaces `Versioned` (breaking) ([#96](https://github.com/tauten-dev/tauten/issues/96)) | accepted | complete |
| [2026-11-30-persisted-shape-lock](2026-11-30-persisted-shape-lock.md) | Declared persisted types, a committed shape lock and `TAU-R005` until a change has a recorded disposition; decided by the existing `binding::fresh` and `registry::conserves` ([#113](https://github.com/tauten-dev/tauten/issues/113); lock half of [#25](https://github.com/tauten-dev/tauten/issues/25)) | accepted | complete |
| [2026-11-30-record-provenance-and-ship-bindings](2026-11-30-record-provenance-and-ship-bindings.md) | Record version 3: tool, level and per-result provenance with `proofs --check-record` (`provenance::meets`); ship binds gate code and reported tool identity; narrower mention binding with a Lean-reported control; import-cone binding for exact-set mutants ([#85](https://github.com/tauten-dev/tauten/issues/85), [#91](https://github.com/tauten-dev/tauten/issues/91), [#94](https://github.com/tauten-dev/tauten/issues/94), [#92](https://github.com/tauten-dev/tauten/issues/92); measurement [#76](https://github.com/tauten-dev/tauten/issues/76)) | accepted | complete |
| [2026-12-04-closed-dependency-lists-and-declared-bans](2026-12-04-closed-dependency-lists-and-declared-bans.md) | `TAU-T003` widened to a closed dependency list for any crate (`allowed-deps`), decided by `layout::t003` with an unparsed state; `ureq` in the network list; project-declared `TAU-A000` bans for `kernel` and `core`; authority per module of an edge crate not proposed ([#115](https://github.com/tauten-dev/tauten/issues/115), [#119](https://github.com/tauten-dev/tauten/issues/119), [#114](https://github.com/tauten-dev/tauten/issues/114), [#116](https://github.com/tauten-dev/tauten/issues/116)) | accepted | complete |
| [2026-12-04-quiet-runs-of-extracted-machines](2026-12-04-quiet-runs-of-extracted-machines.md) | `Tauten.Machine`: `rrun`, quiet runs defined from `RSysReachable`, a bound on every quiet run under a measure and where it stops ([#117](https://github.com/tauten-dev/tauten/issues/117)) | accepted | partial |
| [2026-12-05-crash-restart-reachability](2026-12-05-crash-restart-reachability.md) | `Tauten.Machine`: `SysCrashReachable` and `RSysCrashReachable`, a restart move from the surviving world, additive beside the existing relations with transfer lemmas; quiet runs exclude restarts ([#122](https://github.com/tauten-dev/tauten/issues/122)) | accepted | not-started |
| [2026-12-09-test-suite-mutation-policy](2026-12-09-test-suite-mutation-policy.md) | A public tools image with pinned cargo-mutants; `cargo tauten mutants` judged against a committed list of accepted survivors that may only shrink per mutant key, decided by the existing baseline ratchet and `control::admit`; defaults by tier ([#126](https://github.com/tauten-dev/tauten/issues/126)) | accepted | in-progress |
| [2026-12-18-one-toolchain-image](2026-12-18-one-toolchain-image.md) | One image for every tool a tauten lane runs (`ghcr.io/tauten-dev/tauten:<version>`, with `-lite`), one pin lock, `cargo tauten tools` and `tools run`; a proof run is bound to the proofs toolchain base, not the whole image ([#157](https://github.com/tauten-dev/tauten/issues/157)) | accepted | in-progress |
| [2026-12-18-bounded-evidence](2026-12-18-bounded-evidence.md) | `cargo tauten bounded`: declared TLC, Kani and loom checks with negative controls, recorded as `bounded` and never `proved`; decided by a new `bounded::outcome` over `control::admit` and the existing `badge`; `verify` runs every lane as one gate ([#167](https://github.com/tauten-dev/tauten/issues/167)) | superseded | not-started |
| [2026-12-27-cheaper-proof-reruns](2026-12-27-cheaper-proof-reruns.md) | Bind only the workspace-manifest keys that can reach a claimed crate, and its `Cargo.lock` entries; keep the passing calibrations of a failed run for the next one, as `carried` ([#141](https://github.com/tauten-dev/tauten/issues/141)) | superseded | not-started |
| [2026-12-27-tested-laws](2026-12-27-tested-laws.md) | Property tests as recorded evidence: `tool = "test"` in the runner of the bounded checks, a minimum of accepted cases, a planted fault, the badge `tested`; renames the unbuilt `tauten-bounded` files to `tauten-checks` ([#202](https://github.com/tauten-dev/tauten/issues/202)) | superseded | not-started |
| [2026-12-27-unresolved-effect-rows](2026-12-27-unresolved-effect-rows.md) | `effects::verdict` warns, and is never silent, for a declared row over an unclassified type; the source scan behind `TAU-A002` is removed and Clippy alone decides ([#184](https://github.com/tauten-dev/tauten/issues/184)) | superseded | not-started |
| [2026-12-27-wiring-witnesses-and-evidence-table](2026-12-27-wiring-witnesses-and-evidence-table.md) | A check can witness that the real caller uses a proved function rightly, shown beside the badge and never changing it (`wiring::wiring`); `reviewed` removed ([#194](https://github.com/tauten-dev/tauten/issues/194)) | superseded | not-started |
| [2026-12-28-v2-clean-slate-architecture](2026-12-28-v2-clean-slate-architecture.md) | Clean-slate v2 reset: `0.12.0` quick wins (60s Lean gate, core lint relief, Lake `TautenMachine`) + isolated `2.0` `rustc_driver` MIR analyzer, Sovel-salvaged primitives, and OCaml-like pure-Rust-to-Lean path ([#206](https://github.com/tauten-dev/tauten/issues/206)) | accepted | in-progress |
| [2026-12-28-in-lean-proof-calibration](2026-12-28-in-lean-proof-calibration.md) | 60-second single-session in-Lean proof calibration (`Tauten.Calibrate`) replacing 600× per-mutant Rust re-extraction ([#208](https://github.com/tauten-dev/tauten/issues/208)) | accepted | complete |
| [2026-12-30-guided-adoption-ratchets-and-lean-contracts](2026-12-30-guided-adoption-ratchets-and-lean-contracts.md) | Guided adoption without friction: Lean-proved unified `ratchet_check`, per-component/ratcheted `strict_ambient`, `TAU-P002` serialization boundary check + `help:` hints, Bucket C early-return fix + Lean contract predicate emission, and `cargo tauten advise` ([#242](https://github.com/tauten-dev/tauten/issues/242)–[#246](https://github.com/tauten-dev/tauten/issues/246), [#241](https://github.com/tauten-dev/tauten/issues/241)) | accepted | complete |
| [2026-12-30-cap-durable-and-ratchet-hardening](2026-12-30-cap-durable-and-ratchet-hardening.md) | Adopter hardening (`2.3.0`): truly atomic `WriteDir`, real `PublishStorage` & bounded reads, `Subprocess::command`/`any`, coherent `Path`/`File`/`Metadata` ambient checks, shrink-only `--write-ratchet` guard, and tightened/auditable `advise` ([#247](https://github.com/tauten-dev/tauten/issues/247)–[#254](https://github.com/tauten-dev/tauten/issues/254)) | accepted | complete |
| [2026-12-30-symlink-confinement-read-stream-and-extern-effects](2026-12-30-symlink-confinement-read-stream-and-extern-effects.md) | Symlink-safe `cap` confinement, `ReadStream` capability, `rustix`/`nix`/`std::os` & `[effects.extern]` soundness, and `ADV-PURE-LEAN` interior-mutability filter (`2.4.0`, [#255](https://github.com/tauten-dev/tauten/issues/255), [#256](https://github.com/tauten-dev/tauten/issues/256)) | accepted | complete |
| [2026-12-31-staged-permissions-and-descriptor-at-calls](2026-12-31-staged-permissions-and-descriptor-at-calls.md) | Preserve permissions in `WriteDir::stage` + `stage_with_permissions`, `<impl T>` normalization, held-fd `*at` vs `CWD`/abs-path ambient checks, and read-only process identity under `env` (`2.5.0`, [#257](https://github.com/tauten-dev/tauten/issues/257), [#258](https://github.com/tauten-dev/tauten/issues/258)) | accepted | complete |
| [2026-12-31-entropy-environment-identity-and-constructor-effects](2026-12-31-entropy-environment-identity-and-constructor-effects.md) | Pure capability constructor effects, startup-minted `Entropy`, and `Environment`/`Identity` capabilities (`2.6.0`, [#264](https://github.com/tauten-dev/tauten/issues/264), [#259](https://github.com/tauten-dev/tauten/issues/259), [#260](https://github.com/tauten-dev/tauten/issues/260)) | accepted | complete |
| [2026-12-31-closed-external-deps-and-aeneas-splitter](2026-12-31-closed-external-deps-and-aeneas-splitter.md) | Lean-proved closed third-party dependency lists (`external_deps`, `[dependencies_policy]`) and compiled Rust per-module Aeneas splitter (`split-lean` / `proofs extract`) (`2.7.0`, [#262](https://github.com/tauten-dev/tauten/issues/262), [#263](https://github.com/tauten-dev/tauten/issues/263)) | accepted | complete |
| [2026-12-31-descriptor-held-directory-capabilities](2026-12-31-descriptor-held-directory-capabilities.md) | Unix descriptor-held directory capabilities (`ReadDirFd`, `WriteDirFd`, `EntryName`, `DirFdError`, `O_PATH`, Linux `openat2`/`renameat2`) with `#![forbid(unsafe_code)]` (`2.8.0`, [#261](https://github.com/tauten-dev/tauten/issues/261)) | accepted | complete |
| [2026-12-31-first-principles-model-and-completeness-basis](2026-12-31-first-principles-model-and-completeness-basis.md) | First-principles model ($\mathcal{M}_{\text{tauten}}$), axioms `TA1–TA8`, Alloy 6.2.0 meta-model (`models/relational/TautenVerifier.als`), and non-circular `TB01–TB20` completeness basis (`docs/basis/`, [#290](https://github.com/tauten-dev/tauten/issues/290), [#288](https://github.com/tauten-dev/tauten/issues/288)) | draft | not-started |
| [2026-12-31-mechanical-alloy-rust-synchronization](2026-12-31-mechanical-alloy-rust-synchronization.md) | 3-layer mechanical Alloy 6 $\leftrightarrow$ Rust sync: Alloy 6.2.0 pin, `#[tauten::alloy]` + `tauten-alloy.lock` + Lean `bijection_check` (`TAU-A101..A103`), `cargo-tauten alloy` calibration gate (`TAU-A104..A105`), and `RefinementDriver` live trace replay (`TAU-A106`) (`v3.0-M3`, [#283](https://github.com/tauten-dev/tauten/issues/283)–[#286](https://github.com/tauten-dev/tauten/issues/286)) | draft | not-started |
| [2026-12-31-v2-12-soundness-capabilities-and-ergonomics](2026-12-31-v2-12-soundness-capabilities-and-ergonomics.md) | `v2.12` soundness closures (`StateCell` `cell_id`, primitive `TAU-U004`, `EFF_TTY`, hard `TAU-E003`/`FnPtr`, `TAU-K001`/`K002`, `TAU-S060`), universal `tauten::cap` primitives (`stage_atomic`, `FlockDir`, `Pidfd`, `UnixSocket`/`PeerCred`, `clean_group_command`), `#[refined(const)]`/`#[tauten::linear]`, and `v3.0` `ring = 0..5` / advisory `TAU-C003` ([#273](https://github.com/tauten-dev/tauten/issues/273)–[#282](https://github.com/tauten-dev/tauten/issues/282), [#287](https://github.com/tauten-dev/tauten/issues/287)) | draft | not-started |
| [2027-01-01-referee-reads-models-through-alloys-parser](2027-01-01-referee-reads-models-through-alloys-parser.md) | `tools/alloy-referee` reads models through Alloy's own lexer, parser and type checker (a single-file Java program writing a versioned tree file), splices mutants as text and checks every generated file as a tree before it is solved; its tokenizer and splitter are deleted ([#296](https://github.com/tauten-dev/tauten/issues/296)) | accepted | partial |
| [2027-01-01-structural-item-identity](2027-01-01-structural-item-identity.md) | Definitions and references joined by `DefPathHash` (facts format 4); an unresolved workspace reference is an error, `TAU-I001` ([#298](https://github.com/tauten-dev/tauten/issues/298)) | accepted | partial |
| [2027-01-01-check-fails-closed](2027-01-01-check-fails-closed.md) | `check` gives no verdict, and fails, on incomplete, foreign or stale facts, without a configuration file (unless `--no-config`), on unknown keys and on unused flags ([#299](https://github.com/tauten-dev/tauten/issues/299)) | accepted | complete |
| [2027-01-01-cell-bound-stamps](2027-01-01-cell-bound-stamps.md) | A `StateCell` refuses stamps of any other cell, a clone included, and every stamp issued before its last change; decided by the new proved `stamp_verify` ([#273](https://github.com/tauten-dev/tauten/issues/273), [#335](https://github.com/tauten-dev/tauten/issues/335)) | accepted | complete |
| [2027-01-01-every-lowering-of-indexing](2027-01-01-every-lowering-of-indexing.md) | `deny_indexing` reports indexing however rustc compiles it, slices and arrays included, and works without `deny_panics` (facts format 5) ([#274](https://github.com/tauten-dev/tauten/issues/274)) | accepted | partial |
| [2027-01-01-closed-models-and-decisions-in-the-proofs-gate](2027-01-01-closed-models-and-decisions-in-the-proofs-gate.md) | `proofs` fails for a decision (a function answering `bool`, `Option` or `Result`) whose claim lacks a case for either outcome, for a model whose world is not shown to take every command, and for a function a model calls that no closed theorem uses; closed theorems are printed as resting on a world written by hand ([#372](https://github.com/tauten-dev/tauten/issues/372), [#373](https://github.com/tauten-dev/tauten/issues/373)) | draft | not-started |
