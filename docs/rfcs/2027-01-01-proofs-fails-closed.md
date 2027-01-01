---
rfc: "2027-01-01-proofs-fails-closed"
title: "proofs passes only if a calibration with claims ran"
status: draft
implementation: in-progress
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/334"
milestone: "1 · Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
---

# RFC: `proofs` passes only if a calibration with claims ran

## Summary

`cargo tauten proofs` fails unless the output of the project's gate shows that a calibration
ran, over at least one claim, to its end and without failures. The Lean library refuses an
empty inventory itself, and has a new command that compares the lists a project keeps by
hand. This is for `proofs` what the
[RFC for `check`](2027-01-01-check-fails-closed.md) is for `check`.

## Motivation

`proofs` runs a script of the project. On `main` at `f182028` it passed if the script exited
with 0 and the last `CALIBRATE_SUMMARY` line, if there was one, contained `failures=0`. So an
empty inventory passed ([#334](https://github.com/tauten-dev/tauten/issues/334)), and so did
a script that never started Lean.

## Behaviour

"Before" is `main` at `f182028`. All of these now exit with 1.

| The output of the gate | Before |
|---|---|
| no `CALIBRATE_SUMMARY` line | passed |
| `claims=0` | passed |
| a line with failures, then one without | passed |
| a line with failures on stderr, and one without on stdout | passed |
| a line with failures after bytes that are not UTF-8 | passed: reading stopped there |
| a line that cannot be parsed but contains `failures=0` | passed |
| one shard of four | passed |
| a shard that started and did not finish, next to the summary of another audit | passed |
| a shard whose summary has fewer claims than it selected | passed |
| two audits with as many claims, each of which ran one half (with the new Lean library) | passed |

An example:

```text
error: the proof gate does not show that the proofs hold
no calibration: the script printed no `CALIBRATE_SUMMARY` line, so the Lean build did not run, or it does not run the calibration
tauten proofs: FAILED in 0.01s (proofs/gate.sh)
```

In Lean, `runCalibration` fails on an empty list and on a claim that names a definition as
its theorem. A theorem that does not exist was an error already; it now has a test. The new
`checkInventory` fails if

- an audited theorem does not exist (its list of axioms is empty, so it passed the audit), or
  uses an axiom other than the standard three;
- an audited theorem is in no claim, or a theorem of a claim is not audited;
- an extracted function or method has no claim and is not listed as having none on purpose,
  or the extraction has an axiom in its place;
- a claim or that list names something that is not an extracted function;
- no imported module belongs to the library, for example because its name is misspelt;
- a claim has no theorem beyond those of earlier claims of the same function. It would count
  twice, so `runCalibration` refuses it too.

tauten's own `proofs/Audit.lean` uses it.

Seven projects that calibrate were read. All have claims (between 8 and 988 written out, and
one computes its list), all print the summary, the one that uses shards runs all of them, and
no claim names a definition. So none should be refused. The gates of three of them were run with
an earlier version of this change, and passed.

## Proof obligations

- **Kernel, theorems, calibration:** none. No kernel function changes.
- **Tested and unproved:** all of this change: a parser of text lines, and a Lean program that
  compares lists. `proofs/TRUST.md` lists it among what is trusted.

## Design

**Judge every line.** A gate can run several audits, so each summary must be good, not only
the last. A shard with no claims is fine only if the shard line says that none fell to it.

**Shards.** `CALIBRATE_SHARD k/n` lines tell which shards ran. Every `k` must be there, and
together they must select every claim. The summary of a shard names it, and must have as
many claims as the shard selected. Both lines also have a number for the list of claims, a
hash of its functions and theorems. So neither the summary nor the shards of another audit in
the same gate can stand in for a shard that died or did not run. An older library prints
neither; there any summary with the right number of claims is accepted.

**Only the tool's own line counts.** It starts with the keyword, or with the position that
Lake puts before it. A script that traces its commands also prints the word.

**Functions, constants and loops.** Aeneas turns each into a definition. It also writes the
name of the Rust item above each, in three forms, and `checkInventory` reads these. The name of
the definition decides nothing, because a project chooses it: a function may be called
`ratchet_ok_loop`, next to `ratchet_ok`, or `mk`. Rust paths do not have this problem. A loop
has the path of its function, and the path of a closure has a brace. A definition without
such a text counts as a function if it returns a `Result`, so a change of
the form reports too much and not too little. Derived functions such as `clone` look like those
written by hand, so a project lists them.

**Two places.** The command line tool checks the output because a project may use an older
Lean library. The library checks the list because a project may run its gate without the
tool, as tauten's CI does. `proofs/gate.sh` also looks for the summary, in case the audit
file is not built at all. It also wants the line of `checkInventory`, and one that
`proofs/AuditTest.lean` prints at its end, so that leaving either out is noticed.

## Compatibility and reversibility

An older Lean library prints the same lines without the name of the shard and of the list, so its output is
judged by the same rules, except as said above.
`--json` has one key more. Reverting needs no change in adopters.

## Alternatives

- **Only refuse `claims=0`.** It closes the issue as reported and leaves the case next to it,
  where Lean never ran.
- **Have the gate write a result file.** It could carry the names of the claims, but every
  adopter's script would have to change.

## Evidence and tests

`crates/tauten-driver/src/calibration.rs` (unit tests),
`crates/tauten-driver/tests/proofs_fails_closed.rs` (end to end, and tauten's own gate with
stand-ins for the proof tools) and `proofs/AuditTest.lean`, which the proof gate builds.

### Limits

A script that prints a good summary without a calibration passes
([#370](https://github.com/tauten-dev/tauten/issues/370)). What a theorem says is not judged: one
that only says "does not panic" passes, and so does one theorem claimed for two functions
([#301](https://github.com/tauten-dev/tauten/issues/301)). `checkInventory` cannot see
a Rust function that was not extracted because `start_from` in the kernel's `Cargo.toml` does
not name it. For tauten's own kernels a test compares the two; an adopter needs its own. And
it is for what Aeneas extracts: in a library of hand-written Lean it sees only definitions that
return a `Result`.

## Rollout

One change to `tauten-driver` and `lean/tauten-machine`, in the next release, which is a major
version ([#349](https://github.com/tauten-dev/tauten/issues/349)).

## Unresolved questions

1. **Owner question: should a gate without any calibration be refused?** A project may want
   only an axiom audit.
   *Recommendation (not a decision; the owner decides):* yes. `PASSED` would otherwise cover
   a script that did nothing, and no project read needs the exception.
   *Strongest point against:* an axiom audit alone is honest evidence, and such a project now
   has to run its script without `cargo tauten proofs`.
2. **Owner question: should `runCalibration` call `checkInventory` by itself?**
   *Recommendation (not a decision; the owner decides):* not in 2.x. It needs the list of
   audited theorems, which `runCalibration` is not given, and some adopters audit theorems
   that they do not calibrate.
   *Strongest point against:* a check that a project must ask for is missing where it is
   needed most.
3. **Owner question: do these refusals come without an option to turn them on?** On 1 January
   2027 the owner decided that new errors wait behind an option that is off until the
   defaults flip together, in a major version
   ([#310](https://github.com/tauten-dev/tauten/issues/310), decision 4). The next release is
   that version, and [#349](https://github.com/tauten-dev/tauten/issues/349) lists this
   change for it.
   *Recommendation (not a decision; the owner decides):* no option. That follows from the
   major release. If the change were released before it, it would need the option.
   *Strongest point against:* it is a new failure for adopters, and the gates of only three
   of them were run with a version of it.
4. **Owner question: is a printed summary good enough until tauten runs Lean itself?** A
   script that prints the line by hand passes
   ([#370](https://github.com/tauten-dev/tauten/issues/370)).
   *Recommendation (not a decision; the owner decides):* yes, stated as the first known
   limit in `proofs/TRUST.md`. A value in the line that the script cannot know does not
   exist: whatever the build computes, the script can compute. A random value for each run
   would reach Lean as a new input, so a gate could not use Lake's cache.
   *Strongest point against:* "a green result means something" holds only for a project that
   does not deceive itself, and an old log printed by mistake is such a deception.

## Decision log

- **2027-01-01:** drafted with the implementation.
