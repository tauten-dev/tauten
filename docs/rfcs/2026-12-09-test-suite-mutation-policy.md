---
rfc: "2026-12-09-test-suite-mutation-policy"
title: "Test-suite mutation testing with a per-tier policy"
status: draft
implementation: not-started
authors:
  - fable
created: 2026-12-09
updated: 2026-12-09
issue: "https://github.com/tauten-dev/tauten/issues/126"
milestone: "0.10.0"
supersedes: []
superseded_by: []
blocked_on:
  - "the step 1 report on https://github.com/tauten-dev/tauten/issues/126 (calibration on three projects)"
---

# RFC: Test-suite mutation testing with a per-tier policy

Covers [#126](https://github.com/tauten-dev/tauten/issues/126), investigation
3 of the qualification-gates epic
[#127](https://github.com/tauten-dev/tauten/issues/127). Step 1 measures
cargo-mutants as it exists; it does not implement the image, command or
policy proposed here.

## Summary

Two things would exist.

1. **A public tools image** with a pinned cargo-mutants, built from the
   `docker/Dockerfile` tauten's own gate already uses, so that an adopter
   runs mutation testing from the same pins as tauten does.
2. **`cargo tauten mutants`**, which runs cargo-mutants per crate and judges
   what survived against a committed list of accepted survivors,
   `tauten-mutants.json`. The list may only shrink, entry by entry. The tier
   a crate already declares sets the default: a `kernel` crate may list a
   survivor only with a reason, a `core` crate may carry its present
   survivors as debt, and an `edge` crate is not run unless paths are named.

No decision is new. "The list covers these survivors and nothing in it is
stale" is the proved baseline ratchet that `check` uses for
`tauten-baseline.json`. "This run counts" is `control::admit`: a timeout, a
missing tool or an empty run never passes. Results are labelled tested.

What this is not: it is not the proof gate's mutants, which calibrate Lean
theorems and live in `proofs/mutants.py` and `claims.json`; it adds no badge
and no entry to a proof record; it does not write tests; and it does not
judge whether a listed reason is true.

## Motivation

`cargo mutants` on Strop's kernel left 183 of 1,015 viable mutants alive.
Replacing `boundary::deepest` by `None` passed every Rust test
([strop#490](https://github.com/stropdev/strop/issues/490)). An agent that
writes the code and its tests in one session produces exactly this: a suite
that runs the code and asserts little. An agent can also weaken a test in a
change that touches no production line, and every check tauten has today
stays green.

tauten already depends on the remedy for itself. Its gate requires zero
surviving mutants in the files that extract facts for the kernel, with each
equivalent mutant listed with a reason (`scripts/gate`, `.cargo/mutants.toml`).
Strop has copied the arrangement as an interim lane on tauten's dev image
([strop#527](https://github.com/stropdev/strop/issues/527)) and plans to
replace it with what this RFC decides
([strop#522](https://github.com/stropdev/strop/issues/522)).

An issue alone is not enough: this adds a verb, a file format, output lines
and a published image.

What a plain cargo-mutants lane lacks, as far as is known before step 1:

- **An exclusion never goes stale.** `exclude_re` is a list of regular
  expressions. An entry whose mutant is now caught, or no longer exists,
  stays. A baseline in tauten must be tight (`TAU-R001`).
- **A count hides a swap.** A ratchet on the number of survivors per crate
  does not move when one survivor is fixed and another appears.
- **A narrowed run looks clean.** A pull-request run over changed lines
  selects nothing for a tests-only change and exits 0.
- **A timeout is not a kill.** A mutant whose tests ran out of time was not
  shown to be caught.

## Behaviour

Proposed; step 1 may change names and defaults.

```console
$ cargo tauten mutants                      # every crate its policy selects
$ cargo tauten mutants --package strop-kernel
$ cargo tauten mutants --changed origin/main  # crates with a changed file, tests included
$ cargo tauten mutants --shard 2/8
$ cargo tauten mutants --record             # rewrite tauten-mutants.json; only shrinks
$ cargo tauten mutants --record --allow-increase   # a reviewed local change
```

One line per crate, human or `--json`: mutants selected, caught, missed,
timed out, unviable (did not build, so not a test of the suite), and
survivors accepted by the list. Then one line per problem:

- a survivor the list does not accept, with its key and the cargo-mutants
  name including line and column;
- a list entry that no longer matches a survivor in a crate this run judged
  in full (the list must shrink in the same change, as with `TAU-R001`);
- a timed-out mutant that is not listed;
- a `kernel` entry without a reason.

Exit 0: every judged crate meets its policy. Exit 1: a problem above. Exit
2: tauten could not run (cargo-mutants absent, the unmutated tests fail, the
list cannot be read). A run that selected no mutant prints `not run` for
that crate and is never reported as clean.

A partial run (`--package`, `--changed`, `--shard`) judges only the list
entries it could have matched and prints which crates it did not run, as
partial `check` runs do since 0.8.0
([#120](https://github.com/tauten-dev/tauten/issues/120)). Staleness of an
entry is judged only by a run that covered its whole crate.

Policy, in `Cargo.toml`:

```toml
[package.metadata.tauten]
tier = "core"
mutants = "ratchet"                      # "strict" | "ratchet" | "off"
mutant-paths = ["src/codec/**"]          # optional: only these files
```

Defaults by tier: `kernel` is `strict` (every listed survivor needs a
`reason`), `core` is `ratchet`, `edge` is `off`. A project without a
`tauten-mutants.json` and without a `mutants` key sees no change, and
`check` never runs mutants.

What an existing setup can notice: a new verb and a new optional file.
Nothing else changes.

## Proof obligations

None new are expected: no decision logic changes.

- **Kernel:** `ratchet` (which survivors the list covers, which entries are
  stale, which entries of a new list would grow), over interned mutant keys
  in place of finding keys; `control::admit` for the run as a whole, with a
  caught mutant read as a negative control that failed, a survivor as one
  that passed, and `Timeout`, `ToolMissing`, `Empty` and `NotRun` as they
  are.
- **Theorems:** the existing ones of `proofs/Tauten/Ratchet.lean` and
  `proofs/Tauten/Control.lean`. No statement changes.
- **Mutants:** the existing ones for those claims.
- **Tested and unproved:** reading cargo-mutants' outcome files; forming a
  key; selecting crates from a diff; mapping the tier to a policy. These
  produce facts for the kernel, so they go under tauten's own scanner
  mutation gate with zero survivors, and each has fixtures for the cases in
  "Evidence and tests".

If implementation finds a decision these two modules do not express (the
likely one: whether a partial run covered a crate in full), it is specified
here, proved first, and the RFC returns to the owner.

## Design

**Key.** Crate, file, enclosing function and the mutation's description,
without line and column, so that an unrelated line insertion does not move
it. The original proposal counted sites with the same key as a baseline
entry does. That hides a demonstrated swap: in Strop's `same_resource`,
two different sites trade places as survivors of `&& → ||` without changing
the key *or its count*. Do not describe that representation as identifying
each mutant. Before implementation, decide how to distinguish colliding
sites (for example a reviewed source anchor), or decline to admit an
ambiguous allowance. No new matching rule is accepted or proved here.

**The list.** `tauten-mutants.json`, version 1, at the workspace root:
entries of crate, file, function, mutation, count, an optional `reason` and
`kind`, which is `equivalent` (cannot be caught), `timeout` (cannot
terminate) or `debt`. A `strict` crate accepts only entries with a reason
and a kind other than `debt`. tauten does not check that a reason is true;
it is a reviewed statement in the list's diff.

**Selection.** Without flags, every crate whose policy is not `off`.
`--changed <base>` selects every mutant of each crate with a changed file,
test files included, so a tests-only change is judged. Selecting changed
lines only is cheaper and blind to that change; whether it is offered at
all waits for step 1's numbers.

**Running.** One cargo-mutants process per crate, each job in its own
target directory (a shared `CARGO_TARGET_DIR` gave Strop a wrong count),
jobs bounded by the CPUs allowed, as the proof gate's are since
[#82](https://github.com/tauten-dev/tauten/issues/82). A timeout is set per
crate. Proposed default: use the pinned tool's baseline-derived test deadline,
not one absolute duration for every package. A project can override it;
a run that cannot establish a passing baseline supplies no test evidence.

**The image.** `ghcr.io/tauten-dev/tools:<tauten version>`, from
`docker/Dockerfile` plus the release's static `cargo-tauten`: the Rust
toolchain the Clippy profile is qualified with, Clippy, cargo-deny and
cargo-mutants, each pinned where it is today. The release workflow builds
and pushes it after both gates pass. It is not added to the proofs image:
that image is about 20 GB and its ID is bound at ship level
([#91](https://github.com/tauten-dev/tauten/issues/91)), so pushing it again
with one more tool would stop every adopter's ship reuse once.

**Kept apart from proof mutants.** The verb, the file and every output line
say `mutants`, never `proofs`; nothing is written to `claims.json`. Where
both kinds cover one function, a later version may say so; this one does
not.

## Compatibility and reversibility

The file is new and versioned; an older `cargo-tauten` ignores it. Removing
the feature removes a verb and leaves an unread file. The image is additive.
A project that keeps a plain cargo-mutants lane loses nothing.

## Alternatives

- **The image and a documented `exclude_re` recipe, no command.** The
  cheapest, and what Strop's interim lane and tauten's own gate do. It works
  where zero survivors is reachable. It has no answer for a `core` crate
  with hundreds of survivors, a stale exclusion, or a narrowed run that
  selected nothing. It is this RFC's no-fit exit: if step 1 finds it enough
  for two adopters, only the image and the recipe ship.
- **A count of survivors per crate that may only fall.** Hides a swap. Lost
  for that reason alone.
- **cargo-mutants added to the proofs image.** One pull, but a 20 GB image
  for a job that needs none of it, and a recalibration for every adopter.
- **Changed lines only on pull requests.** Blind to a weakened test.
- **Binding and reusing mutant results across commits**, as ship does for
  proof mutants. Plausible later; it needs its own inputs and evidence.
- **Doing nothing.** Each adopter writes its own lane, pin and list; the
  defect class stays invisible to every tauten check.

## Evidence and tests

Historical measurements (not repeated observations on the step 1 candidates):

- tauten: the scanner mutation gate, zero survivors with listed
  equivalents; 285 mutants took most of a 55-minute gate at 0.6.0.
- Strop: 183 of 1,015 viable kernel mutants survive, about 11 minutes at
  four jobs; 7 of 44 in the bridge.

[Step 1 measurements and raw observations](../dry-runs/mutation-calibration-2026-12-09.md):
Strop's `deepest → None` and Gripsack's `cooldown::replace → false` both
survived the pinned package suites. In each copy, one assertion caught
the named mutant; changing only that test to ignore the result let it
survive again. Changed-line selection of the test-only edit ran nothing
and returned 0. Offer a line scan at most as optional feedback, not as the
verdict on a changed package.

In two Gripsack test variants the entire `cooldown.rs` inventory was run:
five sites tested, two missed in each. One miss was shared, one fixed,
one new. The per-package count on this selection is unchanged; the keyed
survivor multiset is not. Location-free keys are far from unique in all
three inventories (177 shared keys in Strop's kernel, 177 in Gripsack's,
128 in tauten-check). Counting sites per key is not the same as
identifying sites. A 20-second pilot deadline also expired on *unmutated*
tauten tests twice; this is neither a timeout of a mutant nor evidence of
nontermination.

Fixtures to add with the implementation: a new survivor in a `strict` and
in a `ratchet` crate; the swap; a stale entry; a listed and an unlisted
timeout; a partial run that must not report an unjudged crate as clean; an
empty selection; a missing tool. The gate and the proofs record must pass.

## Rollout

1. **Calibration** (#126 step 1). No code ships. Amend this RFC; the owner
   decides. Milestone 0.10.0.
2. **The image**, from the release workflow. Needs the owner once to create
   the public package.
3. **The command and the list**, with tauten's own scanner gate moved onto
   it as the first user: the same mutants and the same verdicts as
   `scripts/mutants` gives today.
4. **`init` and ADOPTING**: the configuration, the recipe from survivor to
   test, and the row in the gate schedule
   ([#135](https://github.com/tauten-dev/tauten/issues/135)).
5. **Strop adopts it** (strop#522). Adopter evidence; it never holds a tag.

Steps 2 to 4 are milestone 0.10.0 if the RFC is accepted in time, and carry
otherwise.

## Unresolved questions

Questions 1 to 4 were answered by the owner on 2026-12-09: each takes the proposed answer (a new public `ghcr.io/tauten-dev/tools` image; a default policy per tier; an unlisted timeout fails; tauten's own gate moves onto the command). Step 1's proposed answers to questions 5 and 6 follow. They do not accept the RFC.

1. **Owner:** a new public package `ghcr.io/tauten-dev/tools` (proposed), or
   cargo-mutants in the proofs image at the cost of one recalibration for
   every adopter?
2. **Owner:** is a default policy per tier acceptable? #30 dropped "named
   assurance levels per crate" as presentation without a decision. Here the
   tier exists already and the policy is one key with an override; the
   alternative is no default, every crate stating its own.
3. **Owner:** an unlisted timeout fails the run (proposed, and what
   `control::admit` says), which is stricter than cargo-mutants' own
   default.
4. **Owner:** does tauten's own gate move onto the command (proposed), so
   that the first user is in this repository?
5. **Selection, deadlines and identity (step 1 evidence to date):** offer
   changed-line selection only as advisory feedback. It selected no production
   mutants for a tests-only weakening that made a named mutant survive in
   each project. Do not derive a fixed default timeout from the concurrent
   pilots: a deadline on unmutated code is an inconclusive run, not a kill.
   Use the pinned cargo-mutants baseline-derived default (test duration × 5,
   rounded up to seconds and subject to its minimum); leave explicit
   per-crate overrides available. This recommends the tool's existing
   behaviour, not a calibrated universal time budget. Location-free keys
   survived the unrelated line shifts but are not unique. Strop's three
   `same_resource` sites shared a key: after changing only the test, a
   different pair survived with the same key and count. Do not grandfather
   ambiguous sites by count; refuse that debt unless a discriminator can
   be calibrated. This experiment did not validate a second anchor.
6. **List-only no-fit exit:** not supported for the proposed core ratchet.
   `exclude_re` plus zero unlisted survivors can serve a small, reviewed
   strict list. It does not test whether an excluded site still exists or
   whether an allowance now hides a different survivor. Neither counting by
   crate nor counting by the proposed key resolved the planted swaps. This
   does not establish the maintenance cost of hundreds of reviewed exceptions,
   or authorize implementing a command. The owner decides after step 1.

## Decision log

- 2026-12-09: drafted at the triage of #127 (Fable, under the owner's
  delegation for triage). Not accepted: only the owner accepts an RFC.
  Sequenced after the calibration of #126 step 1.
- 2026-12-09: owner answered questions 1 to 4 with the proposed answers. Stays draft until the step 1 report amends it; then the owner accepts or rejects.
