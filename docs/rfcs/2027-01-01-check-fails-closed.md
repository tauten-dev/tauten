---
rfc: "2027-01-01-check-fails-closed"
title: "check fails closed on coverage, configuration and flags"
status: accepted
implementation: complete
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/299"
milestone: "Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: `check` fails closed on coverage, configuration and flags

## Summary

`cargo tauten check` gives no verdict, and fails, when it knows that it did not apply the
project's policy to a library or binary of a workspace member: if facts are missing,
foreign, stale or of another version, if there is no configuration, or if a key or a
flag is not understood. The same holds for every subcommand that reads the same input.
What it cannot know is listed under [Limits](#limits).

No rule changes, and no kernel. The facts format stays at version 4, which has not
been released; each file now also records the tauten version, its source files and its
modules.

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
| 3. Facts of another checkout: a copy with its `target/`, or a shared `--target-dir` | 0 | 1, `facts of another workspace, PATH`; without `--no-extract`, extracted again | `facts_of_another_checkout_are_refused` |
| 4. Facts of another tauten version | 0 (`main` records no version) | 1, `written by tauten 0.0.1, and this is tauten 2.11.1` | `facts_of_another_tauten_version_are_refused` |
| 4. Facts of another format | 1 (since #298) | 1 | `facts_of_another_format_are_refused` in `cross_crate_identity.rs` |
| 5. No configuration file | 0 with the default policy | 2, `no configuration: …/tauten.v2.toml does not exist` | `a_missing_configuration_is_refused` |
| 5. A file that sets nothing, or a component that matches no module | 0 | 2, `it sets nothing`, `` component `app` matches no module of the workspace`` | `a_configuration_that_decides_nothing_is_refused`, `a_component_that_matches_nothing_is_refused` |
| 5. Run from a member's directory | 0, policy not found | 1, the violation is found | the same |
| 6. An unknown key, at any depth | 0, rule off | 2, ``unknown field `deny_panic`, expected one of …`` | `an_unknown_key_is_refused` |
| 6. An unknown key in a ratchet file | 0 | 1, a finding of its rule | `an_unknown_key_in_a_ratchet_file_is_an_error` |
| 7. A flag that the subcommand does not use | 0, ignored | 2, `` `check` does not use `--lock`; it accepts … `` | `a_flag_the_subcommand_does_not_use_is_refused` |
| 8. The driver cannot write (a dangling link in the facts directory; `main` already exits 1 if the directory itself is not writable) | 0, one line in Cargo's log | 101, ``cannot write the facts of `store`: PATH: …`` | `a_driver_that_cannot_write_facts_fails_the_run` |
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
- Every compilation of a target is checked: for the host, which build scripts and proc
  macros need, and for each `--target`. Before, one of them was, and timing decided which.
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

**Which compilations.** All of them. The alternative, to refuse a run in which a target is
compiled twice, would refuse every workspace with a proc macro or build script that uses a
member. Features and `cfg` can differ, so neither compilation stands for the other. A finding that
several share is printed once. Where a rule counts (references between
modules, panics, complexity, fields), the compilation with the highest count is judged,
and `--write-ratchet` records the same number. The persisted lock holds a second shape of
a type under a name with its hash.

**Concurrent runs** in one facts directory take turns, by a file lock from before Cargo
starts until the facts are in memory. Cargo already makes their builds wait for each
other. Runs with `--no-extract` exclude only those that extract. The system
releases the lock when a process dies.

**What is current.** Each fact file records every source the compiler read, with its
length and hash, and the version of tauten. Loading reads the sources again.

Refusing alone would leave a user with one remedy, to delete the build directory. So
Cargo is told what the facts depend on, by the means that Clippy uses for its own
settings. The driver declares two inputs of each compilation:

- its own fact file. Before tauten runs Cargo it deletes cached facts that it would
  refuse; Cargo finds an input missing and compiles the crate again;
- a variable that names the driver (version, size, time), the facts directory and the
  checkout. Cargo takes two checkouts that share a build directory for one workspace,
  and would otherwise answer for the second with the facts of the first.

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

gripsack (`aa1d4cd`) was added for the refusals of component patterns: the same 3 findings before and after
in its workspace, and the same 9 in its workspace of planted violations. Nothing to change.

No configuration has an unknown key, an empty file or a component that matches nothing, and each
has its file in the workspace root. No adopter has a member that is compiled twice. The `effects`,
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
  Beside an existing file the flag is an error, because one of the two is a mistake.

**A file that sets nothing, a component that matches nothing:** *print a note.* Nobody reads it
in a passing job. Both are errors, as no adopter has either. A pattern that names a
test, example or binary outside the run is accepted. One for a module that `cfg` removes on
this platform is not; see the [decision log](#decision-log).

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

- `check_fails_closed.rs`: one or more tests for each refusal, and four in `known_gaps` that
  pin what still passes. The tests of the cases in the table fail against `main`.
- Concurrency: three checks at a time in one build directory, 120 runs, none refused. A
  version of this change without the lock refused 9 of 120.
- Unit tests in `coverage.rs`: order of Cargo's messages, outputs that cannot be named,
  targets that Cargo skips, metadata without each field that is read.
- 58 changes to the source from an independent verification, each of which removes or weakens one
  check: all 58 are caught by a test. 23 more, for what was added after it, are caught too.
- `cross_crate_identity.rs`: one assertion was removed. It expected `TAU-I001` for a member
  without facts, which is now refused before any rule runs.

### Limits

`proofs/TRUST.md` lists what a passing run did not look at: build scripts, tests without
`--all-targets`, targets with features off, code compiled out by `cfg`, and forged facts.

**tauten compares the content only of files that the compiler read for a member.** For
everything else it relies on Cargo, and Cargo compares times. `check` passes on an old
result if one of these changed and is not newer than the last build:

- a build script;
- a file that a build script reads;
- a path dependency outside the workspace, for example a macro it exports.

With `--no-extract` the time does not matter: nobody asks Cargo. The same then holds for
`Cargo.toml` and environment variables.

An old time is not exotic. Two worktrees that take turns at one path with one
build directory, as in Strop's gate, or a build directory restored from a cache, produce it.
Repeating Cargo's decision in tauten is not attempted: it would need the inputs of every build script
and dependency, and would be wrong in new ways. The tests in the module
`known_gaps` pin each case, and fail if one is closed.

## Rollout

1. Merge after acceptance; no release is tied to it.
2. Release together with #298, whose remedy (delete the build directory) is the same. The
   release is a major version (owner, 2027-01-01; [#349](https://github.com/tauten-dev/tauten/issues/349)).
3. Adopters change what the table above lists when they upgrade.

## Unresolved questions

None. The owner answered them on 1 January 2027; the questions and answers are in the
[decision log](#decision-log).

## Decision log

- 2027-01-01: drafted with the implementation and its measurements.
- 2027-01-01: after an independent verification: every compilation is checked, facts are
  bound to a checkout, concurrent runs take turns, three more configuration mistakes
  are refused, and the limits of staleness are stated and pinned.
- **2027-01-01: accepted by the owner**, who was given the questions below with their
  recommendations and answered in two messages:

> love all the tauten recommendations

> everything else as recommended, you are unblocked from my side, well done <3

  `main` already behaves as answered (#321). The version number of the release is the one
  answer that differs from this RFC's recommendation.

### The questions and the owner's answers

#### Owner: may `--exclude` narrow a check?

`cargo tauten check -- --exclude my_crate` fails on this branch, because a member was not checked.

**Recommendation, as put to the owner:** keep it an error. An exclusion on
the command line is invisible in the result, and no adopter uses one. If a project needs one, it
belongs in `tauten.v2.toml`, with a reason.
Strongest evidence against: Cargo users expect `--exclude` to work, and a workspace with a
member that does not build under the pinned nightly has no way to check the rest.

**Answer (owner, 2027-01-01):** as recommended: it stays an error.

#### Owner: should a target with `required-features` that are off be an error?

This branch prints a note and passes.

**Recommendation, as put to the owner:** keep the note. Cargo itself skips
such targets without an error, and features can exclude each other, so that no single run could
pass.
Strongest evidence against: it is code of the workspace that a green result does not cover,
and nobody reads notes in a passing job.

**Answer (owner, 2027-01-01):** as recommended: a note, not an error.

#### Owner: should `check` in CI always extract afresh?

It is what closes the gap under Limits. It can be a rule for adopters or behaviour of the tool.

**Recommendation, as put to the owner:** yes, as a documented rule: a CI job
starts without `target/tauten-v2`, and neither restores it from a cache nor keeps it in a volume.
No change to the tool, because deleting one directory does it, and locally Cargo's
judgement is the one developers already live with. Strop would drop its shared volume or empty it first.
Strongest evidence against: the cost. A clean `check` took 55 s on Strop and 11 s on collet, where
a repeated one on collet takes 0.4 s. And a rule in a document is not enforced: a job that
breaks it is green.

**Answer (owner, 2027-01-01):** as recommended: yes, as a documented rule and not as
behaviour of the tool. The rule is in [RULES.md](../RULES.md#in-ci-extract-afresh) and
[ADOPTING-2.0.md](../ADOPTING-2.0.md#what-makes-check-fail-without-a-finding).

#### Owner: should a component for a module of another platform be accepted?

A pattern such as `app::windows`, for a module under `#[cfg(windows)]`, is refused on Linux,
because it looks like a typing error. So is one for a module under `#[cfg(test)]` without
`--all-targets`.

**Recommendation, as put to the owner:** refuse, and add a key to mark such
a component when the first project needs it. No adopter has one.
Strongest evidence against: until then such a project has no way out but to widen the pattern.

**Answer (owner, 2027-01-01):** as recommended: refused, until a project needs a key for it.

#### Owner: should `--no-config` be allowed for `check`?

**Recommendation, as put to the owner:** yes. Some rules need no configuration
(`TAU-R006`, `TAU-A008`, `TAU-A020`, `TAU-U003`), and the flag is explicit.
It is refused once the project has a file.
Strongest evidence against: it is the shortest way to silence the new error, and a job
that uses it is green with no component checked.

**Answer (owner, 2027-01-01):** as recommended: allowed.

#### Owner: does this need a major version?

Commands that exit 0 today will exit 2. The same question is open for `TAU-I001` (question 4
in [#310](https://github.com/tauten-dev/tauten/issues/310)).

**Recommendation of this RFC (not taken):** a minor version, with the changelog
entry under a heading of its own. What breaks are commands that did not do what they said.
Strongest evidence against: of four adopters, one (collet) has a CI job that turns red
on upgrade without any change to its code.

**Answer (owner, 2027-01-01):** a **major** version. The recommendation above was **not taken**.
The same question was put to the owner as decision 4 of
[#310](https://github.com/tauten-dev/tauten/issues/310), where the recommendation was a major version,
and that is the one accepted. Further new errors ship behind an option that is off, with a
count of what they would add, and their defaults flip together in a major version after the
rehearsal ([#309](https://github.com/tauten-dev/tauten/issues/309)).
