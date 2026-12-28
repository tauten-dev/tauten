---
rfc: "2026-12-27-cheaper-proof-reruns"
title: "Proof re-runs: bind only the manifest keys that matter, and keep finished calibrations across a fix"
status: superseded
implementation: not-started
authors:
  - fable
  - carbon
  - opus
created: 2026-12-27
updated: 2026-12-28
issue: "https://github.com/tauten-dev/tauten/issues/141"
milestone: "0.12.0"
supersedes: []
superseded_by:
  - "2026-12-28-in-lean-proof-calibration"
blocked_on: []
---

# RFC: Proof re-runs: bind only the manifest keys that matter, and keep finished calibrations across a fix

## Summary

Two causes of repeated proof work are removed without changing what a release requires. An edit to the workspace manifest that cannot reach a claimed crate no longer makes every claim stale ([#141](https://github.com/tauten-dev/tauten/issues/141)). Calibrations that finished in a failed run are kept for the next run, also after the commit that fixes the failure ([#125](https://github.com/tauten-dev/tauten/issues/125)).

A full record still needs every mutant observed in its own run.

## Motivation

- **Manifest.** `check_inputs` and the crate fingerprints hash the whole root `Cargo.toml` without its `version =` lines. In Strop, adding a workspace member makes 64 of 64 claims stale, and each such pull request needs a new record.
- **Failed runs.** In Writfold's dev.70 run 625 of 629 mutants calibrated and 4 failed. The next run repeated all 629. The side file of #98 exists for interrupted runs, but `admitted_partial` accepts it only for the same commit, and a fix is a new commit.
- About 99 % of a full gate is mutant calibration ([#183](https://github.com/tauten-dev/tauten/issues/183)).

While reading the code for this RFC, a gap in the other direction came up. The extraction script copies `Cargo.lock` into its shadow workspace, "so registry versions match", and no claim input contains it. For a claimed crate with a registry dependency, a changed lock entry can change the translation while `check` reports the claim as fresh. The drift stage of a gate run would notice; `check` alone would not.

## Behaviour

- Adding or removing a workspace member, editing `[workspace.metadata]`, or changing a `[workspace.dependencies]` entry that no claimed crate reaches leaves every claim fresh.
- After a failed run: `tauten: reusing 625 finished mutant calibration(s) of an earlier run`. The record lists them as `carried`.
- `proofs --check-record --require-level full` refuses a record with such a result, as it refuses any carried one today.

What an existing project can notice (CHANGELOG): the manifest input changes its value once, so every claim has to be recorded once after the upgrade. A ship-level run is enough.

## Proof obligations

None: no decision logic changes. `binding::fresh` decides over the inputs it is given, and `provenance::meets` already refuses a carried result at full level (`carried_never_full`).

What changes is tested code that chooses the inputs, so the guarantee is stated here and tested:

- **Manifest:** a claim stays fresh only if no manifest key outside the closed list below changed.
- **Calibrations:** a result is reused only if its claim's inputs, the mutant's own inputs and the tool identities are the same as when it was observed.

## Design

### The manifest

Drop a closed list of keys and hash everything else, in a canonical form:

- `workspace.members`, `workspace.exclude`, `workspace.default-members`;
- `workspace.metadata`;
- entries of `workspace.dependencies` that neither a claimed crate nor a workspace crate it depends on names with `workspace = true`;
- `version` keys, but only `workspace.package.version`. Today every line that starts with `version =` is dropped, including one inside a dependency table.

A key tauten does not know stays bound. That is the reason for a list of what to drop instead of a list of what to keep: profiles, lints, `patch`, `replace`, `resolver` and whatever Cargo adds later remain inputs.

The stock extraction reads less than this. Its shadow workspace carries only the resolver, the inherited `[workspace.package]` keys and `Cargo.lock`. A project with a gate of its own may read more, so the wider set is bound for everyone. A gate that reads a dropped key lists `Cargo.toml` under `[gate] code`, which binds the whole file.

If the manifest does not parse, the whole file is hashed, as today.

### The lock file

For each claimed crate, the `Cargo.lock` entries it reaches through normal and build dependencies become one input, `lock:<crate>`. A crate without registry dependencies gets none, so most kernel crates notice nothing.

### Calibrations of a failed run

- The side file stays `target/tauten-proofs-partial.json`. `check` never reads it, and it is never a record.
- It is removed only after a run in which every claim passed. Today a run that writes a record with a failed claim removes it too.
- The test for the same commit is replaced by the bindings that are already compared: claim inputs, mutant inputs, tool identities. The commit stays in the file as `observed_at`.
- Across commits a result is always `carried`. A run that must be full does not read the file.
- Only results that passed are kept. In a run where another mutant failed because it broke one more theorem than declared, the ones that passed were judged on their own translation and build, so the failure does not touch them.

## Compatibility and reversibility

The record format does not change. An older binary reads a new record and finds the manifest input stale, which is the safe direction. Reverting costs one more recording.

## Alternatives

- **Treat a manifest change as harmless when the drift stage shows an equal translation** (#141's second option). It needs a gate run, and `check` is where the cost is felt.
- **Keep a list of keys to bind.** Shorter, and wrong on the day Cargo adds a key.
- **`ship_exact = false`** ([#197](https://github.com/tauten-dev/tauten/issues/197)). It changes what "ship" promises and should be a level of its own if it is done. Left out, in `later`, until a ship-level run is measured after this RFC and [#177](https://github.com/tauten-dev/tauten/issues/177).
- **A cache of verdicts across commits** (parked in #30). This is not one: one side file, one checkout, no lookup by content.

## Evidence and tests

- Pairs of fixtures: a member added (fresh), and `workspace.package.edition` changed (stale); a dependency entry nobody claimed uses (fresh), and one a claimed crate uses (stale); an unknown key added (stale); a `patch` entry added (stale); a lock entry of a claimed crate's dependency changed (stale).
- `crates/cargo-tauten/tests/ship.rs`: a run that fails on k mutants, then a commit that fixes them. The next ship run executes those k and any whose inputs changed, and the record marks the others `carried`. With a tool identity changed, nothing is reused.
- The ship-versus-full trial of #112 runs over the new inputs, with a wrong projection planted: one that drops `profile`.
- Measured on the next Strop pull request that touches the root manifest.
- Gates: quality, unit, proofs.

## Rollout

0.12.0, in one release, so that a project records once. #177 comes first, in 0.11.1. Neither part holds the 0.12.0 tag.

## Unresolved questions

None blocks acceptance.

## Decision log

- 2026-12-27: drafted. Fable and Carbon agreed on both parts in round 2 of the critique; Carbon also wanted #197, which is left out for the reason above.
- 2026-12-27: added while drafting, from reading `extract.sh` and `proofs.rs`: the missing `Cargo.lock` input, and that the side file is bound to its commit.
- 2026-12-27: **accepted** by the owner, as drafted.
