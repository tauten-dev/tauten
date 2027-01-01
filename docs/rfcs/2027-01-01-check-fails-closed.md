---
rfc: "2027-01-01-check-fails-closed"
title: "check fails closed on coverage, configuration and flags"
status: draft
implementation: in-progress
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/299"
milestone: "Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
---

# RFC: `check` fails closed on coverage, configuration and flags

## Summary

`cargo tauten check` exits 0 only if it applied the project's policy to every
library and binary of every workspace member. If facts are missing, foreign, stale or
of another version, if there is no configuration, or if a key or a flag is not
understood, it gives no verdict and fails. The same holds for every subcommand that
reads the same input.

No rule changes, and no kernel. The facts format stays at version 4, which has not
been released; each file now also records the tauten version and its source files.

## Motivation

The analyzer judged whatever files it found and applied whatever policy it
understood. Nothing compared either with the workspace, so a mistake looked like a
clean result. Every case below exited 0 on `main` at `4cbd4bd`.

## Behaviour

Measured with the command line tool on a workspace in which `store` writes files and
`app` must be pure. "Before" is `main` at `4cbd4bd`. The tests are in
`crates/tauten-driver/tests/check_fails_closed.rs`; run against `main`, each of them
fails.

| Case | Before | After | Test |
|---|---|---|---|
| 1. No fact files | 0, `across 0 crate(s)` | 1, ``no facts in DIR`` | `no_facts_at_all_are_refused` |
| 2. A member without a fact file (`--no-extract`) | 0, `across 1 crate(s)` | 1, ``no facts for lib `app` of package `app` `` | `a_member_without_facts_is_refused` |
| 2. A member that Cargo did not compile (`-- --exclude`, or added since) | 0 | 1, ``lib `extra` of package `extra` is not part of the last run of Cargo`` | `a_member_outside_the_run_is_refused` |
| 3. A fact file of a crate outside the workspace or the run | 0, ignored | 1, ``facts of crate `ghost`, which is not part of the last run of Cargo`` | `facts_outside_the_run_are_refused` |
| 4. Facts of another tauten version | 0 | 1, `written by tauten 0.0.1, and this is tauten 2.11.1` | `facts_of_another_tauten_version_are_refused` |
| 4. Facts of another format | 1 (since #298) | 1 | `facts_of_another_format_are_refused` in `cross_crate_identity.rs` |
| 5. No configuration file | 0 with the default policy | 2, `no configuration: …/tauten.v2.toml does not exist` | `a_missing_configuration_is_refused` |
| 5. Run from a member's directory | 0, policy not found | 1, the violation is found | the same |
| 6. An unknown key, at any depth | 0, rule off | 2, ``unknown field `deny_panic`, expected one of …`` | `an_unknown_key_is_refused` |
| 6. An unknown key in a ratchet file | 0 | 1, a finding of its rule | `an_unknown_key_in_a_ratchet_file_is_an_error` |
| 7. A flag that the subcommand does not use | 0, ignored | 2, `` `check` does not use `--lock`; it accepts … `` | `a_flag_the_subcommand_does_not_use_is_refused` |
| 8. The driver cannot write | 0, one line in Cargo's log | 101, ``cannot write the facts of `store`: PATH: …`` | `a_driver_that_cannot_write_facts_fails_the_run` |
| 9. A source changed without becoming newer | 0, old facts | 1, the violation is found | `stale_facts_are_not_reused` |
| 9. A source changed, then `--no-extract` | 0, old facts | 1, `stale, …/lib.rs has changed since` | the same |
| Reproduction in the issue: one fact file deleted, build fresh | 0 | 1, `TAU-E001` on `app::g` | `deleted_facts_do_not_turn_a_failing_check_green` |
| Reproduction: all facts deleted, build fresh | 0 | 1, `TAU-E001` on `app::g` | the same |

Exit code 2 means the command or the configuration is wrong, as it already did for a
configuration that does not parse. Exit code 1 means the facts cannot support a
verdict. The driver's error fails the compilation, and the code is Cargo's.

An example:

```text
error: the facts do not describe this workspace, so nothing was checked
no facts for lib `app` of package `app`: Cargo compiled it or found it fresh, and …/facts/app-lib.facts.json does not exist
  help: run again without `--no-extract`; if that does not help, delete the tauten target directory …/target/tauten-v2 and run again
```

Messages go to stderr. With `--json`, stdout stays empty, as it does when Cargo fails.

### Also changed

- The workspace root comes from `cargo metadata`, not from the current directory or
  the directory of `--manifest-path`. The configuration, the build directory, locks and
  ratchets are found from any member's directory.
- A target that Cargo leaves out because its `required-features` are off is named:
  `note: not analysed: …`. So is a member with neither a library nor a binary. Neither
  is an error.
- Two binaries of one name in different packages are both checked. Before, they shared
  a file name and one of them was dropped.
- Where Cargo compiles a target for both the host and the target platform, findings are
  reported on the latter. Before, the last compilation to finish decided. Every
  compilation of the run is now loaded, not only those that other code refers to.
- `emit-lean` fails when the driver cannot write its file, for the same reason as case 8.

## Proof obligations

- **Kernel, theorems, calibration:** none. The kernels receive complete input or are not
  called. The extraction is untouched.
- **Tested and unproved:** all of this change. The comparison is set equality over
  names from Cargo; `proofs/TRUST.md` lists it among what is trusted, with what lies
  outside a run.

## Design

**What is expected.** Two lists, neither of them from the facts directory:

- `cargo metadata --no-deps` gives the members and their targets. Every library and
  binary must be among the units of the run, unless it has `required-features`.
- Cargo's messages give the units of the run, including those it found fresh (#298).
  Every unit but a build script must have a fact file.

No field of `cargo metadata` that tauten reads has a default any more, except the one
that Cargo itself omits. A renamed field is an error, not an empty list.

**What is found.** The facts directory holds exactly the files of the last run, and
`run.json` names them. `variants/` is a cache of compilations, named by Cargo's output,
because Cargo does not repeat a fresh one: alternating between two feature sets needs the
facts of both. A file in the directory that `run.json` does not name is refused. Left-overs of
earlier runs are not refused, because the next run removes them by the same list.

**What is current.** Each fact file records every source the compiler read, with its
length and hash, and the version of tauten. Loading reads the sources again.

Refusing alone would leave a user with one remedy, to delete the build directory. So
Cargo is told what the facts depend on, by the means that Clippy uses for its own
settings. The driver declares two inputs of each compilation:

- its own fact file. Before tauten runs Cargo it deletes cached facts that it would
  refuse; Cargo finds an input missing and compiles the crate again;
- a variable that names the driver (version, size, time) and the facts directory.

The refusal remains behind this, and is the only defence with `--no-extract`.

**Crash points.** The files of the previous run are removed, then `run.json` is replaced,
then the new files are linked. An interruption leaves files missing, never extra ones; the
next run restores them from the cache.

## Compatibility and reversibility

- Facts of 2.11.1 or earlier are refused. Cargo does not know that they must be written
  again, so the build directory must be deleted once, as #298 already requires.
- Lock and ratchet formats do not change. Reverting needs only a new extraction.

### Adopters

Measured on copies of their `main`, with a debug build of this branch.

| | `check` before | `check` after | Must change |
|---|---|---|---|
| collet (`4056f55`) | 0 findings | 0 findings | In CI, `cargo-tauten persisted --no-extract --lock` must drop `--lock`. The flag never did anything: plain `persisted` compares the lock |
| tympan (`d5e2e12`) | 16 `TAU-M002` from #298 | the same 16 | Nothing |
| Strop (`64ded2e`) | 34 errors, effects lock drifted, from #298 | the same | Nothing; it can delete its loop (below) |

No configuration has an unknown key, and each has its file in the workspace root. The `effects`,
`audit`, `emit-lean` and `proofs` commands that collet and tympan use are accepted as they are.

**Strop's loop** deletes the fact files of every crate without a `[components.<crate>]`
section before `check`. It becomes unnecessary:

- All 14 members have a section, so on its libraries and binaries it deletes nothing.
  What it deleted were files of test targets from earlier runs: 65 after `--all-targets`.
- With and without the loop, `check` after `check --all-targets` gives the same findings
  as on a clean build.
- It is harmless if it stays. `check` restores what it deletes.

It is in two places, `.github/scripts/tauten-gate.sh` and `docker-compose.yml`.
Strop's gate cannot be shown to pass without the loop, because the
findings of #298 fail it with and without this change.

## Alternatives

**No configuration file:**

- *Require the file, without an escape.* `audit`, `modules` and `structure` are useful
  on a project that has not adopted tauten yet, and `advise` exists for that.
- *Warn and go on.* A warning in a green job is what the issue is about.
- **Chosen:** require it, and let `--no-config` ask for the default policy. The choice
  then stands in the workflow file, where a reviewer sees it. It applies to every
  subcommand that reads the policy, since a lock recorded under the wrong policy is as
  wrong as a verdict. `init` and `extract` do not read the policy and need none.

**Stale facts:**

- *Compile the members again on every run.* Simplest, and needs no hashes. It costs a
  full check of the workspace each time: on collet about 4 s in place of 0.4 s, and more
  on larger projects. It would not help `--no-extract`.
- *Cargo's `-Zchecksum-freshness`.* It compares content instead of times. The pinned
  nightly accepts it, but never asks the compiler for checksums, so a changed file with an
  old time still counts as fresh. Tried and dropped.
- *Only refuse.* See Design: two checkouts that share a build directory would fail until
  someone deleted it.

**Foreign facts:** *ignore them*, as #298 does for units outside the run. That is safe
for the verdict, but hides that something else writes to the directory.

**Codes for these errors** (`TAU-…`): a finding can be ratcheted, exempted or read as one
among others. None of that should be possible here.

**A format version 5:** #299 asks for one bump shared with #298. Files written by
unreleased builds of format 4 lack the version and are refused for that.

**Decide coverage in a kernel:** the decision is set equality; what can go wrong is how the
sets are obtained, which a kernel would not see.

## Evidence and tests

- `check_fails_closed.rs`: 15 tests. Against `main` all 15 fail, 14 of them on a wrong
  result and one (`a_target_left_out_by_cargo_is_named`) on the missing note.
- Unit tests in `coverage.rs`: order of Cargo's messages, outputs that cannot be named,
  targets that Cargo skips, metadata without each field that is read.
- Seven changes to the source, each caught by at least one of these tests: not discarding
  stale facts, not declaring the fact file, a wrong stamp, not refusing stale facts, not comparing
  the compilation, ignoring targets outside the run, skipping missing files.
- `cross_crate_identity.rs`: one assertion was removed. It expected `TAU-I001` for a member
  without facts, which is now refused before any rule runs.

### Limits

`proofs/TRUST.md` lists what a passing run did not look at: build scripts, tests without
`--all-targets`, targets with features off, code compiled out by `cfg`, and, with
`--no-extract`, changes outside source files. The hash finds accidents, not forgery.

## Rollout

1. Merge after acceptance; no release is tied to it.
2. Release together with #298, whose remedy (delete the build directory) is the same.
3. Adopters change what the table above lists when they upgrade.

## Unresolved questions

### Owner: may `--exclude` narrow a check?

`cargo tauten check -- --exclude my_crate` fails on this branch, because a member was not checked.

**Recommendation (not a decision; the owner decides):** keep it an error. An exclusion on
the command line is invisible in the result, and no adopter uses one. If a project needs one, it
belongs in `tauten.v2.toml`, with a reason.
Strongest evidence against: Cargo users expect `--exclude` to work, and a workspace with a
member that does not build under the pinned nightly has no way to check the rest.

### Owner: should a target with `required-features` that are off be an error?

This branch prints a note and passes.

**Recommendation (not a decision; the owner decides):** keep the note. Cargo itself skips
such targets without an error, and features can exclude each other, so that no single run could
pass.
Strongest evidence against: it is code of the workspace that a green result does not cover,
and nobody reads notes in a passing job.

### Owner: should `--no-config` be allowed for `check`?

**Recommendation (not a decision; the owner decides):** yes. Some rules need no configuration
(`TAU-R006`, `TAU-A008`, `TAU-A020`, `TAU-U003`), and the flag is explicit.
Strongest evidence against: it is the shortest way to silence the new error, and a job
that uses it is green with no component checked.

### Owner: does this need a major version?

Commands that exit 0 today will exit 2. The same question is open for `TAU-I001` (question 4
in [#310](https://github.com/tauten-dev/tauten/issues/310)).

**Recommendation (not a decision; the owner decides):** a minor version, with the changelog
entry under a heading of its own. What breaks are commands that did not do what they said.
Strongest evidence against: of three adopters, one (collet) has a CI job that turns red
on upgrade without any change to its code.

## Decision log

- 2027-01-01: drafted with the implementation and its measurements.
