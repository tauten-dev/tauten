---
rfc: "2026-12-27-tested-laws"
title: "Tested laws: property tests as recorded evidence, in the runner of the bounded checks"
status: superseded
implementation: not-started
authors:
  - fable
  - carbon
  - opus
created: 2026-12-27
updated: 2026-12-28
issue: "https://github.com/tauten-dev/tauten/issues/202"
milestone: "0.12.0"
supersedes: []
superseded_by:
  - "2026-12-28-v2-clean-slate-architecture"
blocked_on: []
---

# RFC: Tested laws: property tests as recorded evidence, in the runner of the bounded checks

## Summary

A project can declare a **law**: an ordinary `#[test]` over generated input that states something about its code. tauten runs it with the planted faults it must find, requires a minimum number of accepted cases, and records it with the badge `tested`, never more.

Laws share the runner, the declarations, the record and the freshness rule of the [bounded-evidence RFC](2026-12-18-bounded-evidence.md), which is accepted and not built. Because the files then hold more than bounded results, they are named `tauten-checks.toml` and `tauten-checks.json` before the first release that writes them. This RFC amends that one; the amendments are listed under Design.

## Motivation

`docs/PLAN.md` names three rungs of evidence and puts property tests first (P0). The other two have a route or an accepted plan. P0 has neither for an adopter:

- the only runner is `playground/scenarios`, unpublished, which drives a program from outside;
- `Method::Test` and `Badge::Tested` are in the proved kernel, and no command can produce them;
- of Strop, Writfold, Gripsack and Cadence, only Cadence names a property-test crate in a manifest.

It is also the rung that fits most code. Lines under `src/` by declared tier, counted in local checkouts on 2026-12-27 with tests and comments included, so rough: `kernel` is about 1.5 % of Strop, 9.5 % of Writfold, 10 % of Gripsack and 9 % of Cadence. For the rest nothing stronger than lints exists today, and the bounded tools of 0.12.0 are the more expensive answer.

What passes `cargo tauten check` today, each compiled and checked on 2026-12-27: an inverted bound with checked arithmetic, `saturating_sub` where an error was meant, `parse().unwrap_or(0)`, and a sum over `zip` that drops the longer tail. Each is a one-line law away from being found.

The existing verdict also has a hole for this use. `campaign::seen` returns `Pass` when one case was accepted and any number were rejected.

## Behaviour

```toml
# tauten-checks.toml
[[check]]
name = "ratchet-matches-reference"
tool = "test"
package = "tauten-check"
test = "baseline::tests::ratchet_matches_reference"   # exact path; must run exactly once
min_accepted = 200
timeout = 60
negatives = ["ratchet-ignores-new-key"]

[[negative]]
name = "ratchet-ignores-new-key"
fault = "ignores-new-key"      # the same test, run with TAUTEN_FAULT=ignores-new-key
```

The test prints one line, which tauten reads:

```text
TAUTEN-LAW ratchet-matches-reference accepted=200 rejected=13 result=held
```

```text
tested    ratchet-matches-reference  test  code  200 accepted, 13 rejected   1 of 1 planted faults found   0.4 s
```

A `fault` negative needs no rebuild: the test chooses a faulty variant of the function under test when the variable is set. The two forms of the bounded RFC, a source edit and a `cfg`, work for laws too.

Outcomes are those of the bounded lane. A law with too few accepted cases is `incomplete`, and the line says how many there were.

The wording rule is extended: a line for a law says `tested`; it never says `bounded`, "proved", "verified" or "sound".

What an existing project can notice: nothing without a declarations file. No released version has written the files this RFC renames.

## Proof obligations

- **Kernel, `campaign.rs`** (one new function):

  ```rust
  pub const fn enough(seen: Seen, accepted: u64, min: u64) -> Seen
  ```

  A `Pass` with no accepted case, or with fewer than `min`, becomes `Empty`. Every other input is returned unchanged.
- **Kernel, `bounded.rs`** of [#158](https://github.com/tauten-dev/tauten/issues/158), not yet built. `Outcome::Bounded` is renamed `Held`, since it no longer implies a method, and `earned` takes the kind of evidence:

  ```rust
  pub enum Kind { Bounded, Tested }
  pub const fn earned(o: Outcome, fresh: bool, kind: Kind, relation: Relation) -> Badge
  ```

  `Kind` is its own type on purpose. If `earned` took `badge::Method`, a caller could pass `Lean` and a test run would earn `proved`.
- **Theorems:**
  - `enough_pass_iff`: `enough s a m = Pass` exactly when `s = Pass`, `a ≥ 1` and `a ≥ m`.
  - `enough_keeps`: when `s ≠ Pass` the result is `s`.
  - `zero_accepted_never_pass`: for every `s` and `m`, including `m = 0`.
  - `tested_at_most_tested`: `rank (earned o f Tested r) ≤ 3`.
  - The theorems of #158, restated for the two names. `earned_at_most_bounded` and `earned_grounds_nothing` hold for both kinds.
- **Mutants:** `min-accepted-ignored` and `zero-accepted-passes` (each breaks `enough_pass_iff`; the second also `zero_accepted_never_pass`); `failure-becomes-empty` (`enough_keeps`); `tested-earns-bounded` (`tested_at_most_tested`). The mutants of #158 stay.
- **Unchanged:** `control::admit` for the negatives, `binding::fresh`, `registry::conserves`, `provenance::meets`.
- **Tested and unproved:** `proptest`, the generators and the oracle; reading the line; mapping a run to a `Seen`; applying a negative; listing inputs. The counts are what the test prints. A test that prints false counts is not detected by them; the planted fault is the check on that.

## Design

**Amendments to the bounded-evidence RFC**

1. `tauten-bounded.toml` and `tauten-bounded.json` become `tauten-checks.toml` and `tauten-checks.json`; `cargo tauten bounded` becomes `cargo tauten evidence`, with the flags that RFC gives it. The verb is not `checks`: that differs from `cargo tauten check` by one letter, and a slip would run a different command without an error.
2. `tool = "test"` joins `tlc`, `kani` and `loom`.
3. The kernel changes above, made before #158 is proved, so that they cost one calibration instead of two.
4. Records carry counts for every tool. For a law: accepted, rejected and the seed. The seed explains a run and is not a binding.

**From a run to a `Seen`** (tested shell). The runner starts `cargo test -p <package> --locked <test> -- --exact --nocapture`.

| Observation | `Seen` |
|---|---|
| The test ran once and passed, with one line for this law and `result=held` | `Pass`, then `enough` |
| The test failed, and the line for this law says `result=failed` | `FailNamed` |
| The test failed without that line: a panic elsewhere, a compile error | `FailOther` |
| No test matched, or no line | `Empty` |
| Deadline | `Timeout` |

**Engine.** `proptest`, already used by the playground. tauten does not ship a generator or a shrinker, and the line protocol does not depend on the engine. ADOPTING gets a snippet of about 20 lines that counts cases and prints the line. No library is needed, because no adopter depends on the `tauten` crate.

**Regressions.** A shrunk failing case becomes an ordinary committed test. No corpus format.

**Freshness and cost.** Inputs are those of a Kani check: the package, the workspace crates it depends on, the entry and the negatives. A ship-level run repeats only stale laws. The laws are ordinary tests, so `cargo test` still runs them on every change without tauten.

## Compatibility and reversibility

Additive, on files no release has written. Reverting removes one backend and one kernel function.

## Alternatives

- **A separate `cargo tauten prop` with its own files and a published harness** (Carbon, round 1; withdrawn in round 2). It duplicates the runner and the record, and a harness in the `tauten` crate would need a dependency that no adopter has.
- **A separate kernel module `tested.rs`** (Fable, round 1; withdrawn). It repeats the stages of #158.
- **A maximum share of rejected cases.** One number fewer to choose: the minimum of accepted cases already refuses a law that rejects nearly everything, and the count is printed.
- **Counters for branches that must be reached** (as in Blood's `ReachTracker`). They need a global or a tracker threaded through production code. A planted fault shows that a law reaches the place that matters.
- **`arbitrary`, `bolero`, `cargo-fuzz`.** `cargo-fuzz` needs a nightly toolchain. `bolero` is worth a measurement, recorded in [#203](https://github.com/tauten-dev/tauten/issues/203).
- **Do nothing.** Projects can use `proptest` today without tauten. What they lack is the planted fault, the minimum and an honest place in the record.

**Against [#30](https://github.com/tauten-dev/tauten/issues/30).** Two parked entries are near this. "Scenario or contract results as a required adopter gate" is not reopened: laws are opt-in. "A scenario DSL or a campaign settings file" waits for three adapters that repeat the same settings, and that trigger has not fired. The argument here is a different one: the declarations file exists for the bounded lane anyway, and this adds one tool to it.

## Evidence and tests

- Fixtures: a law that holds with its fault found; all cases rejected; one accepted of a minimum of 200; a fault that is not found; a failure without the line; a test name that does not exist; a deadline; a law without a negative, refused by the parser.
- First users in tauten: the differential tests of the baseline ratchet (`crates/tauten-check/src/baseline/tests.rs`) and of the rule-table validation (`profile/reference.rs`), each with one planted fault. They have a generator of their own, so they also show that the protocol does not depend on `proptest`.
- Measured: time per law and per fault, for the schedule table in ADOPTING.
- Gates: quality, unit, proofs.

## Rollout

1. **0.12.0:** the kernel functions, proved with #158; the file names.
2. **0.12.0, or 0.13.0 if not green:** the `test` backend and tauten's own two laws.
3. **Later:** helpers that generate laws from contracts and machines ([#203](https://github.com/tauten-dev/tauten/issues/203)).

**No-fit exit.** If no adopter has declared a law two releases after the backend ships, the backend is removed and the result recorded in #30.

## Unresolved questions

None.

## Decision log

- 2026-12-27: drafted after a two-round critique by Fable and Carbon (`gemini-4-carbon`). Both named the missing rung as the main gap. They differed on the runner, the kernel module and the counters, and agreed on the runner and the counters after round 2.
- 2026-12-27: changed while drafting: `enough` works on counts, since a law prints counts and not a list of cases, and `Kind` replaces `Method` in `earned`.
- 2026-12-27: **accepted** by the owner, with the recommended answer to the one open question: the files are `tauten-checks.toml` and `tauten-checks.json`, and the verb is `cargo tauten evidence`.
