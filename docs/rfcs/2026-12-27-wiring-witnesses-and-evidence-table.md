---
rfc: "2026-12-27-wiring-witnesses-and-evidence-table"
title: "Wiring witnesses, and one table that says what each claim covers"
status: superseded
implementation: not-started
authors:
  - fable
  - carbon
  - opus
created: 2026-12-27
updated: 2026-12-28
issue: "https://github.com/tauten-dev/tauten/issues/194"
milestone: "0.13.0"
supersedes: []
superseded_by:
  - "2026-12-28-v2-clean-slate-architecture"
blocked_on: []
---

# RFC: Wiring witnesses, and one table that says what each claim covers

## Summary

A theorem about a kernel function says nothing about the code that calls it. A project can name checks that exercise the real caller, each with a planted miswire it must find. The table over the records then shows two things for every claim, side by side: its badge, and whether its caller is witnessed. A witness never changes a badge.

The same change removes the badge `reviewed`, which nothing can earn, and settles `model-proved`.

## Motivation

- [#133](https://github.com/tauten-dev/tauten/issues/133) lists three cases where a proved function was given wrong inputs, and [#194](https://github.com/tauten-dev/tauten/issues/194) a fourth, where a caller never asked.
- The same gap exists for machines. On 2026-12-27 a small driver was written that invents its events and never carries out `Sync`. `cargo tauten check` accepts such a driver, and `tauten::machine::replay` accepts the tape it records, because the driver copies its commands from `step`. A log kept by the fake world shows the missing sync.
- `cargo tauten proofs` can only earn badges for Lean over extracted code: `crates/tauten-check/src/proofs.rs` passes `Method::Lean` and `Relation::Extracted`. The agent profile nevertheless lists `model-proved` and `reviewed`. [#30](https://github.com/tauten-dev/tauten/issues/30) dropped reviewer verdicts (#130), and also "reserving enum variants in proved kernels for unbuilt features".

## Behaviour

```toml
# tauten-checks.toml
[[check]]
name = "t003-called-with-the-manifest"
tool = "test"
package = "cargo-tauten"
test = "closed_dependency_list_from_a_real_manifest"
min_accepted = 1
timeout = 120
witnesses = ["tauten-check-kernel::layout::t003"]     # claims of proofs/claims.toml
negatives = ["t003-allowed-and-actual-swapped"]
```

```text
| Claim          | Badge  | Caller                                   |
|----------------|--------|------------------------------------------|
| layout::t003   | proved | witnessed: t003-called-with-the-manifest |
| control::admit | proved | not witnessed                            |
```

`not witnessed` is not a finding and fails nothing. A claim is never printed as `proved` in this table without the caller column.

What an existing project can notice (CHANGELOG): the badge `reviewed` is gone from the kernel crate's public enum and from the agent profile; the table of [#166](https://github.com/tauten-dev/tauten/issues/166) has one more column.

## Proof obligations

- **Kernel, new `wiring.rs`:**

  ```rust
  pub struct Witness { pub badge: Badge, pub relation: Relation }
  pub enum Wiring { NotWitnessed, Failed, Stale, Witnessed }
  pub fn wiring(witnesses: &[Witness]) -> Wiring
  ```

  No witness: `NotWitnessed`. Any witness that is about a model, or whose badge is neither `Tested`, `Bounded` nor `Pending`: `Failed`. Otherwise any `Pending`: `Stale`. Otherwise `Witnessed`. The function takes no claim badge and returns none, so it cannot change one.
- **Kernel, `badge.rs`:** `Method::Review` and `Badge::Reviewed` are removed. The ranks of the others do not change.
- **Theorems** (`proofs/Tauten/Wiring.lean`):
  - `witnessed_iff`: `Witnessed` exactly when the list is not empty and every witness is about extracted code with badge `Tested` or `Bounded`.
  - `no_witness_never_witnessed`.
  - `model_never_witnesses`: a list with a model-only witness is `Failed`.
  - `stale_never_witnessed`: a list with a `Pending` witness is never `Witnessed`.
  - The badge theorems, restated on the smaller enum.
- **Mutants:** `empty-list-witnessed` (`witnessed_iff`, `no_witness_never_witnessed`); `model-witnesses-code` (`witnessed_iff`, `model_never_witnesses`); `pending-witnesses` (`witnessed_iff`, `stale_never_witnessed`); `last-witness-decides` (`witnessed_iff`).
- **Tested and unproved:** that a check really goes through the caller it names. The planted miswire is the evidence for that, and it shows only the miswires that are planted. Also: reading `witnesses`, and the table.

## Design

**Witnesses are checks.** They use the runner, the record and the negatives of the [tested-laws RFC](2026-12-27-tested-laws.md). The parser refuses a name that is not a claim. Removing a witness is a change `registry::conserves` sees, as for any declared check.

**Drivers of a machine.** The rule for a conformance law, for ADOPTING: the fake world records, never the driver. The world logs each operation it was asked for and the outcome it returned. The test steps `Machine::step` from the initial state, takes each next event from the logged outcome, and requires that the next logged operation is the one the command asks for. Then it checks the final state of the world. It needs at least two planted faults: a command that is not carried out, and a failure reported to the machine as success. The first use is the `tauten::publish` driver of [#13](https://github.com/tauten-dev/tauten/issues/13).

This is an ordinary law. No kernel function for tapes is added: comparing two sequences in a test is not a decision that a proof would strengthen.

**Claimed functions nobody calls.** #194 asks for a finding. Finding callers by name is a heuristic, so it is a note in the table (`no caller found`), not a rule.

**`model-proved`.** It gets a route if a project has a Lean theorem about a hand-written model that it wants recorded: `relation = "model"` on a claim. If none is named by the time this is built, `Badge::ModelProved` is removed with `reviewed`.

## Compatibility and reversibility

Removing public variants from `tauten-check-kernel` is a breaking change, allowed in a 0.x minor release. No record contains `reviewed`, since nothing could write it. `witnesses` is a new optional key. Reverting the table loses nothing that is stored.

## Alternatives

- **Replay the tape a driver records** (Fable, round 1). Refuted by Fable's own experiment in round 2, which was run again: a lying driver's tape replays.
- **`Sut` with reset, apply and observe** (Carbon; as in Blood's `conform`). The harness calls `apply` for each step, so the driver's own loop never runs, and that loop is where events are invented and commands dropped. Right for a component with an interface, and possible as a law today.
- **Lower a claim's badge when it has no witness.** The theorem is as true as before. Two facts need two columns.
- **A label for claims that state only that a function does not fail**, that is, whose theorems all end in `⦃ _ => True ⦄` (Fable; Carbon first proposed `spec_proved: true`). Counted on 2026-12-27 with a text search over the registered claims of tauten, Strop, Writfold, Gripsack and Cadence: 2 of 974, both in Gripsack. Not worth a column; a reviewer can read two claims.
- **Leave miswires to `cargo tauten mutants`.** It helps, and does not swap arguments or drop calls that tests never reach.

## Evidence and tests

- #133 comes first and decides whether this is needed. Its item 6 asks for exactly that recommendation. It traces `layout::t003`, plants at least three miswires, and records which are caught today. Those become the first witnesses.
- Fixtures: a claim with a passing witness; one whose miswire survives; a stale witness; a TLC check named as witness (refused); a name that is not a claim (refused).
- The wording test of #162 covers the table.
- Gates: quality, unit, proofs.

## Rollout

1. **0.13.0:** #133's trace, no mechanism.
2. **0.13.0:** `wiring.rs` with its proofs, `witnesses`, and the badge clean-up.
3. **0.13.0:** the column in the table of #166. It never holds the tag, as #166 already says.

**No-fit exit.** If #133 finds that existing tests and the scanner mutation gate catch every planted miswire, steps 2 and 3 shrink to the badge clean-up, and #194 closes with that result.

## Unresolved questions

None. The question about `model-proved` is settled by the default; see the decision log.

## Decision log

- 2026-12-27: drafted after a two-round critique by Fable and Carbon (`gemini-4-carbon`). Both named the gap; the design is what was left after round 2.
- 2026-12-27: dropped while drafting: the label for claims that state no result, after the count under Alternatives. Both reviewers had read the audit's `TOTAL` line as a sign of such claims; `totalOver` in `TautenTotal.lean` does not look at the postcondition.
- 2026-12-27: **accepted** by the owner, as drafted. No project was named that wants a theorem about a model recorded, so the default under Design holds: `model-proved` is removed with `reviewed`, unless one is named before step 2 is built.
