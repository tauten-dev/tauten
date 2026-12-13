---
rfc: "2026-12-09-test-suite-mutation-policy"
title: "Test-suite mutation testing with a per-tier policy"
status: accepted
implementation: in-progress
authors:
  - fable
created: 2026-12-09
updated: 2026-12-12
issue: "https://github.com/tauten-dev/tauten/issues/126"
milestone: "0.10.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Test-suite mutation testing with a per-tier policy

`cargo tauten mutants` tests whether the package's Rust tests distinguish a
cargo-mutants edit from the original. It does not establish that an edit is a
bug, that a reviewed equivalence is true, or that a timeout cannot terminate.
This is tested evidence, separate from the proof gate's source mutants;
nothing is added to `claims.json`. `check` does not start this lane.

## Proof obligations

Use the existing `ratchet` over interned keys for count consumption, stale
allowances and growth, and `control::admit` for run controls. A listed timeout
is a budgeted survivor, **not** evidence of a passing kill control. Existing
Ratchet and Control theorems and their mutants apply unchanged. Reading the
list and tool outcomes, forming keys, mapping tiers and outcome kinds,
constructing selectors, and determining coverage are tested shell inputs,
not new verified claims. A decision these primitives cannot express needs
specification and proof before wiring it into the shell.

## Accepted policy and interface

- Read Strop's version 1 `tauten-mutants.json` unchanged: `entries` keyed by
  `(crate, file, function, mutation)` without line and column. Each has a
  positive `count`, `kind` (`equivalent`, `timeout` or `debt`) and a reviewed
  `reason` (required on strict tiers; some existing ratchet entries omit it).
  Duplicate keys are invalid. A strict crate accepts no debt. A ratchet
  compares counts **per key**, never the sum across a crate. In a full crate
  run, an entry matching no survivor fails: shrink the list in the same
  change. Debt counts must also be reduced when fewer sites survive.
- A timeout is never a kill. An unlisted timeout or a timeout against an
  `equivalent` entry fails. A `timeout` entry accepts both misses and timeouts;
  so does `debt`, against one shared count. A timeout entry may have fewer
  survivors than its count, provided at least one still matches (some runs
  crash instead). `Unviable` means did not build, not caught.
- The deadline is cargo-mutants' passing-baseline duration multiplier (5)
  with its minimum, or a per-crate override. Limit address space only for
  crates that opt in: Cargo's target runner invokes `prlimit --as` on the
  test process, never on rustc or the linker. An environment override can
  set or disable the cap. A failing test process, including an allocation
  abort under the cap, is caught; a failing baseline invalidates the run.
- `[package.metadata.tauten]`: kernel defaults to strict, core to ratchet,
  edge off unless paths are named; `mutants = "strict" | "ratchet"`
  overrides the tier. `mutant-paths` restricts the opted-in files and
  `mutant-test-args` names the Cargo test targets/flags exercising them.
- Changed **lines** (`--in-diff PATCH`) are advisory only. `--changed BASE`
  runs the entire configured scope of each touched crate, tests included,
  and blocks. The default full run blocks; `--shard k/n` divides the work.
  Never share a worker target directory. Bound jobs by allocated CPUs. Allow
  package and file filters for diagnosis. Judge staleness only for a fully
  observed crate scope. `--print-entries` emits machine-readable entries for
  review; recording must not grow debt without explicit `--allow-increase`.
- Print one result per crate, with selected, caught, missed, timed-out,
  unviable and accepted counts. An empty selection is **not run**, not
  clean. Exit 0 for pass, 1 for a policy violation, 2 when unable to run.
- Build the versioned `ghcr.io/tauten-dev/tools` from `docker/Dockerfile`:
  pinned Rust, Clippy, cargo-deny, cargo-mutants and cargo-tauten. Dev and
  published builds share the cargo-mutants pin. This is not the proofs image.
  **Ask the owner before the first GHCR push.**

## Evidence, limits and rollout

The [calibration and invocation ledger](../dry-runs/mutation-calibration-2026-12-09.md)
show a weakened tests-only diff selecting nothing in all three projects, a
fixed deadline expiring on the unmutated suite, and two different swaps.
Five Gripsack sites yielded two misses before and after, one with a new key:
a per-key ratchet must reject this. Strop's adjacent `&&` sites can trade places
*within the same key* at the same count. The accepted representation does
**not** identify this second swap. It trades site identity for compatibility
and stability across unrelated line edits; the owner did not require a second
source anchor. Exclusions alone cannot detect stale debt.

Move tauten's scanner gate onto the command with the same selections and
verdicts. Add fixtures for the two tiers, swaps, timeout classification, stale
and shrinking counts, empty selection, tool/baseline failure and cap-induced
crash. `init` writes configuration; ADOPTING carries a survivor-to-test recipe
and the schedule row. Rehearse against an unmodified disposable Strop main,
compare one strict and one indebted ratchet crate to its interim runner,
report differences on #126 and adopter follow-ups on stropdev/strop#522.

## Decision log

- 2026-12-09: drafted during #127 triage. Owner chose a separate tools image,
  tier defaults, failure on unlisted timeouts, and migration of the scanner gate.
- 2026-12-10: v0.10.0 shipped calibration only. Concurrent pilot times were
  discarded; CI scanner costs, not those pilots, inform the schedule.
- 2026-12-12: owner accepted the RFC with the six Strop amendments above:
  per-key counts including collisions, timeout compatibility, per-test caps,
  blocking vs advisory selection, per-package test args/paths, and tier
  defaults with explicit overrides. No further RFC acceptance is pending.
