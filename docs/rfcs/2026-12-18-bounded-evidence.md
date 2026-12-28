---
rfc: "2026-12-18-bounded-evidence"
title: "Bounded evidence: TLC, Kani and loom runs as controls under kernel-decided verdicts"
status: superseded
implementation: not-started
authors:
  - fable
created: 2026-12-18
updated: 2026-12-28
issue: "https://github.com/tauten-dev/tauten/issues/167"
milestone: "0.12.0"
supersedes: []
superseded_by:
  - "2026-12-28-v2-clean-slate-architecture"
blocked_on: []
---

# RFC: Bounded evidence: TLC, Kani and loom runs as controls under kernel-decided verdicts

> **Amended 2026-12-27** by [tested laws](2026-12-27-tested-laws.md), before anything here was built. Read `tauten-bounded.toml` and `.json` below as `tauten-checks.toml` and `.json`, `cargo tauten bounded` as `cargo tauten evidence`, and `Outcome::Bounded` as `Outcome::Held`; `earned` also takes the kind of evidence. The rest stands.

## Summary

`cargo tauten bounded` runs a project's declared model-checker and
exploration checks (TLC over a TLA+ model, Kani over a Rust harness, loom
over a concurrency test), each with the negative controls that must fail,
and records one outcome per check in `tauten-bounded.json`. The verdict is
decided by the proved kernel: a new function `bounded::outcome` over the
existing `control::admit`, and the existing `badge` with
`Method::Bounded`. The engines stay what they are, trusted tools pinned in
the image; tauten owns the inventory, the run, the calibration, the record
and the label.

The strongest thing such a check can earn is the badge `bounded`. The
kernel already proves that it can never be shown as `proved`
(`non_lean_never_proved`) and never subsumes a finding
(`subsume::ground` gives `None` for `Bounded`). Nothing changes in
`claims.toml`, `claims.json`, `cargo tauten proofs`, `cargo tauten check`
or `cargo tauten mutants`. A project without `tauten-bounded.toml` notices
nothing.

## Motivation

The owner asked on 2026-12-18 for Kani and loom to be available through
tauten and its image, "swallowed" into tauten's model or run beside it,
whichever is better, so that every project gets them from one place. The
immediate consumer is Writfold's harness
([writfold#471](https://github.com/writfold-dev/writfold/issues/471)):
Kani for intake, layout and damage arithmetic up to a stated bound, loom
for the edge queue, with the bound printed in the gate's output and in
its assurance page, so that a result checked up to N is never read as
proved.

A survey of the owner's repositories on 2026-12-18 found:

| Tool | Who runs it today | How |
|---|---|---|
| TLC | Writfold (10 specs, 96 configs: 15 positive, 57 mutant, 24 probe), Strop (2 specs, 14 positive, 24 negative), Gripsack (4 specs, 8 positive, 29 negative), Cadence (9 models, 36 mutants), Splicery, Weft, Rootle | Seven runners and six manifest formats for one idea, with the same jar (`tla2tools` 1.7.4, sha256 `936a2620…0e88`): a `\* expect:` comment read by a shell script (Strop, Gripsack), a TOML manifest with `violates` (Cadence), a JSON list (Weft), a Python tuple (Splicery), a `_Mutant.tla` file (Rootle). Writfold has no runner: its 96 configs are run by hand and the expected violation is a comment |
| loom | Strop (`loom = "0.7"` under `cfg(strop_loom)` in four crates; the gate requires exactly 19 tests) | A lane in its own gate script |
| Kani | Nobody yet. Writfold#471 is accepted and waits for a pinned tool | — |

What each runner has to get right is the same and is already tauten's
vocabulary. `control.rs` says a control is "a theorem that must build, or a
negative control that must fail for its named reason: a source mutant, a
negative model-checker configuration, a reject fixture, a planted fault".
The kernel has had `Method::Bounded` and `Badge::Bounded` since 0.1.0 with
no way to produce one. [#23](https://github.com/tauten-dev/tauten/issues/23)
planned "model-checker claims list negative configurations as controls and
receive `Bounded`"; the discipline plan called it D7.

**Why not just ship the tools in the image and let each project call
them.** That is step one, and it is the
[image RFC](2026-12-18-one-toolchain-image.md). It is not enough, for
three measured reasons:

1. A passing run of any of these tools is easy to get vacuously: a Kani
   harness whose `kani::assume` excludes everything, a loom test over code
   that uses `std::sync` directly (loom sees no interleaving), a TLC config
   that lists no invariant. Every existing runner above answers with
   negative controls. That is `control::admit`, which is proved; seven
   shell and Python copies of it are not.
2. A timeout, a missing tool or an empty run must not read as a pass. The
   owner's repositories record a nightly proofs job cancelled at its
   330-minute limit on every run for a week (Strop). `control::admit`
   already refuses each of those.
3. The label. Kani prints `VERIFICATION:- SUCCESSFUL`. Unless one place
   owns the wording, "verified" ends up in a README.

**What overlaps with what tauten already decides.**

| Existing | Overlap with Kani | Decision |
|---|---|---|
| `TAU-N001`, `TAU-P003` in kernel crates, subsumed by a `total` Lean theorem | Kani checks the same failures (overflow, out-of-range index, panic), automatically, for the inputs a harness builds | No credit. `subsume::ground` gives nothing to `Bounded`. In a kernel crate the Lean theorem is the proof of record and Kani adds nothing. Kani is for `core` and `edge` code Aeneas does not translate (iterators, closures, traits, `std` collections) |
| Proof mutants (`proofs/mutants.py`, `[[mutant]]`) | The same textual edit can be the negative control of a Kani harness | Reuse the shape (`file`, `before`, `after`), not the list: the two calibrate different things |
| `tauten::contract` (`#[requires]`/`#[ensures]`) | Kani has its own contracts | Not lowered. Recorded in #30 with a trigger |
| The scenario playground (`campaign`, tested) | Kani is the exhaustive-within-bounds sibling of a property test | Separate lanes; both end in `control::admit` |

| Existing | Overlap with loom | Decision |
|---|---|---|
| `Tauten.Machine`, the explorer of [#17](https://github.com/tauten-dev/tauten/issues/17) (not built) | Both explore interleavings. #17 explores steps of a sans-IO machine against a world; loom explores real `Mutex`/atomic operations in the edge driver | Different layers. The profile pushes threads to the edge, where nothing checks them today. #17 keeps its trigger and would write to the same record |
| TLC | Protocol-level interleavings of a hand-written model | loom is about the code; TLC about the model. The record says which (`about`) |

## Behaviour

```console
$ cargo tauten bounded                    # every check and every negative; writes the record
$ cargo tauten bounded --level ship       # only checks whose inputs changed; the rest carried
$ cargo tauten bounded --only kb-write    # a partial run: printed, never recorded
$ cargo tauten bounded --tool kani        # the same, by tool
$ cargo tauten bounded --plan             # what a run would do and why; starts no tool
$ cargo tauten bounded --check-record --require-level full   # read-only, for a release step
```

One line per check on stdout (`--format json`: one object per line); the
tools' own output goes to stderr.

```text
bounded   kb-write        tlc 1.7.4    model   config spec/KbWrite.cfg; 41,872 distinct states, depth 23   5 of 5 negatives failed as named   12 s
bounded   intake-order    kani 0.68.0  code    unwind 9; scope (declared): queues of at most 8 items, 2 streams   2 of 2 negatives failed as named   74 s
violated  wrap-width      kani 0.68.0  code    unwind 12; failed: layout::wrap assertion "line fits"
incomplete edge-queue     loom 0.7.3   code    preemptions 3; exceeded the branch limit
bounded: explored within the stated bounds by a model checker. Not a proof.
```

Outcomes: `bounded`, `violated`, `incomplete` (a timeout, a bound that
was hit, a crash, nothing run), `negative-survived`, `build-failed`,
`tool-missing`, `drift` (the sources changed during the run). A selection
that ran nothing prints `not run`. Exit 0: every selected check is
`bounded`; 1: one is not; 2: tauten could not run.

Wording rule, tested: no line tauten prints for this lane contains
"proved", "verified" or "sound". The record's `badge` is `bounded` or
weaker (`pending`, `not established`).

What an existing setup can notice (CHANGELOG): a new verb, two new files
(`tauten-bounded.toml`, `tauten-bounded.json`), and, from the second
rollout step, two more lanes in `cargo tauten verify`.

## Proof obligations

- **Kernel:** new module `crates/tauten-check-kernel/src/bounded.rs`.

  ```rust
  pub enum Outcome { Bounded, ToolMissing, BuildFailed, Violated, Incomplete, NegativeSurvived, Drift }
  pub struct Facts { pub ran: bool, pub tool: Stage, pub build: Stage,
                     pub positive: Seen, pub negatives: bool, pub changed: bool }
  pub const fn outcome(f: Facts) -> Outcome;
  pub fn of_run(stages: Facts, negatives: &[Control],
                negative_results: &[Observation]) -> Outcome;
  pub const fn earned(o: Outcome, fresh: bool, relation: Relation) -> Badge;
  ```

  `outcome` names the first failure in run order: not run or tool absent,
  `ToolMissing`; build failed, `BuildFailed`; the positive control,
  `Seen::Pass` goes on, `Seen::FailNamed` is `Violated`, every other
  `Seen` is `Incomplete`; negatives not admitted, `NegativeSurvived`;
  sources changed, `Drift`; otherwise `Bounded`. `of_run` sets `negatives`
  to `control::admit(negatives, negative_results)`. `earned` is
  `badge::badge(o == Bounded, fresh, Method::Bounded, relation, false)`.
  `Stage`, `Seen`, `Control`, `Observation`, `Relation` and `Badge` are the
  existing types.
- **Theorems** (`proofs/Tauten/Bounded.lean`):
  - `outcome_bounded_iff`: `outcome f = Bounded` exactly when the run
    happened, the tool and build stages are `Ok`, the positive control is
    `Pass`, the negatives are admitted and nothing changed.
  - `outcome_first_failure`: otherwise the outcome is the first failing
    fact in the order above.
  - `no_negative_never_bounded`: with an empty negative inventory `of_run`
    is never `Bounded` (from `admit`'s non-empty inventory).
  - `unfinished_never_bounded`: a positive control seen as `Timeout`,
    `ToolMissing`, `Empty`, `NotRun` or `FailOther` is never `Bounded`,
    and neither is a run where a negative was seen as anything but
    `FailNamed`.
  - `earned_at_most_bounded`: `rank (earned o f r) ≤ 4` for every input,
    and it equals `Bounded` only when `o = Bounded` and `f`. A corollary
    of `non_lean_never_proved`, stated for this entry point.
  - `earned_grounds_nothing`: `subsume::ground (earned o f r) total
    admitted = Ground::None` for every input.
- **Mutants** (`proofs/mutants.py`), each with the theorems it must break:
  `bounded-without-negatives` (`no_negative_never_bounded`,
  `outcome_bounded_iff`); `timeout-is-a-pass` and `bound-hit-is-a-pass`
  (`unfinished_never_bounded`); `violation-reported-incomplete`
  (`outcome_first_failure`); `change-during-run-ignored`
  (`outcome_bounded_iff`); `bounded-earns-proved` (`earned_at_most_bounded`;
  the existing badge mutant covers `badge` itself).
- **Existing, unchanged:** `control::admit` for the negatives and for the
  record check; `binding::fresh` for freshness; `registry::conserves` for
  conservation; `provenance::meets` for the level of a record;
  `campaign::calibrated` is not needed (`admit` already requires a
  non-empty inventory).
- **Tested and unproved:** reading `tauten-bounded.toml`; turning a tool's
  exit status and output into a `Seen` (the table under Design; one fixture
  per row and per tool); applying a negative's source edit; listing a
  check's inputs; forming conservation keys; the wording test. The tools
  themselves are trusted (below).

The proofs gate (drift, `lake build`, axiom audit, mutants) passes on
`bounded.rs` before any backend calls it.

## Design

### Declarations: `tauten-bounded.toml` (workspace root)

```toml
version = 1

[[check]]
name = "kb-write"
tool = "tlc"
spec = "spec/KbWrite.tla"
config = "spec/KbWrite.cfg"
negatives = ["kb-no-recheck", "kb-publish-before-sync"]

[[negative]]
name = "kb-no-recheck"
config = "spec/KbWrite.mutant-NoRecheck.cfg"   # optional `spec` for a mutant module
violates = "invariant:Fresh"                    # or "property:Name", "deadlock"
role = "mutant"                                 # or "witness": a reachability probe on the unmodified model

[[check]]
name = "intake-order"
tool = "kani"
package = "writfold-harness"
harness = "intake::checks::push_pop_keeps_order"
unwind = 9                                      # passed to Kani; recorded
scope = "queues of at most 8 items, 2 streams"  # the project's statement; printed as declared
timeout = 600                                   # seconds, required
negatives = ["intake-drops-oldest"]

[[negative]]
name = "intake-drops-oldest"
file = "crates/writfold-harness/src/intake.rs"
before = "self.items.push_back(item)"           # exactly once, as a proof mutant
after = "{ self.items.pop_front(); self.items.push_back(item) }"
# or: cfg = "fault_drop_oldest"                  # a planted fault behind a cfg

[[check]]
name = "edge-queue"
tool = "loom"
package = "strop-engine"
cfg = "strop_loom"                              # default "loom"
tests = ["loom_queue::two_producers_one_consumer"]   # each must run exactly once
preemptions = 3                                 # LOOM_MAX_PREEMPTIONS; omit for none
scope = "2 producers, 1 consumer, capacity 2"
timeout = 900
negatives = ["queue-wake-before-unlock"]

[[amend]]
remove = "check:old-name"                       # or "negative:…", "bound:intake-order:unwind"
reason = "…"
```

The parser refuses a check with no negative, a negative no check lists, a
duplicate name, a Kani or loom check without `timeout`, and an unknown
tool. One positive control per check; a model with several positive
configurations is several checks that may share negatives.

### From a tool run to a `Seen` (tested shell)

| Tool | `Pass` | `FailNamed` | Everything else |
|---|---|---|---|
| TLC | exit 0 and "Model checking completed. No error has been found." | positive: any property violation (exit 12, 13 or 11). Negative: exit 12 with "Invariant X is violated" for the named X, exit 13 with a temporal violation for `property`, exit 11 with "Deadlock reached" for `deadlock` | A different violation than the named one, a parse or semantic error, any other exit: `FailOther`. Deadline: `Timeout`. No `java` or jar: `ToolMissing`. `-simulate` and `-depth` are refused: a truncated search is not offered in version 1 |
| Kani | exit 0, the named harness reported `SUCCESSFUL`, unwinding assertions on | a failed check that is not an unwinding assertion | An unwinding-assertion failure (the bound was too small), a compiler error under the negative's edit, a CBMC crash: `FailOther`. No harness matched: `Empty`. Deadline: `Timeout` |
| loom | every listed test ran exactly once and passed | a listed test panicked inside the model (an assertion, a deadlock loom reports) | A branch-limit or duration-limit abort, a compile error: `FailOther`. A listed test did not run, or ran zero times: `Empty` |

A positive control seen as `FailOther`, `Timeout`, `Empty` or `NotRun` is
`incomplete`: the bound that was hit is reported, never rounded to a pass
or to a violation.

Negatives of Kani and loom checks are applied in a shadow copy of the
workspace with their own target directory per worker, as the proof gate
and `cargo tauten mutants` already do; a `cfg` negative needs no copy.
Jobs are sized from the CPUs the container was given (the logic of
[bounded build resources](2026-11-28-bounded-build-resources.md)): TLC
gets `-workers` equal to the allowance and runs alone; Kani and loom run
one single-threaded job per allowed CPU.

### What is mechanical and what is declared

- **Mechanical, recorded by tauten:** the tool and its identity (version;
  for Kani also CBMC and the nightly it compiles with; for loom the
  version in `Cargo.lock`), the flags tauten passed (`unwind`,
  `preemptions`, the config file's fingerprint), what the tool reported
  (TLC: states generated, distinct states, depth), each negative and what
  it was seen as, the time.
- **Declared, printed as "declared":** `scope`. tauten cannot check that
  a harness builds "queues of at most 8 items"; the sentence is the
  project's, reviewed like a comment. It is bound with the harness file
  for freshness, so an edit to either re-runs the check, but tauten never
  compares the two.

### Record: `tauten-bounded.json`

Version 1: `generated_by`, tauten's identity, `commit`, `level`, and per
check: name, tool, tool identities, `about` (`code` for Kani and loom,
`model` for TLC, mapped to `Relation::Extracted` and `ModelOnly`), the
mechanical bounds, `scope`, what was explored, negatives with results,
`outcome`, `badge`, `source` (`observed` or `carried`), `inputs`.

- **Freshness** (`binding::fresh`): a check's inputs are its entry, its
  negatives' definitions, the tool identities, and for TLC the spec, the
  config and every module under the spec's directory; for Kani and loom
  every `.rs` file and manifest of the package and of the workspace crates
  it depends on, as for a claim. A stale check's badge is `pending`.
- **Conservation** (`registry::conserves`): keys are each check, each
  negative of a check, and each mechanical bound with its value. Removing
  a check or a negative, or changing a bound, needs an `[[amend]]` with a
  reason; raising a bound is an amendment too, since the old result does
  not carry.
- **Levels** (`provenance::meets`): a full run observes everything; a
  ship run carries fresh checks and says so per check.
  `--check-record` composes five controls with `control::admit`, as
  `proofs --check-record` does: present, conserved, fresh, every declared
  check `bounded`, level met.

The recording run gates a snapshot of `HEAD` and refuses uncommitted
changes; `--live` gates the working tree. Same rule as `proofs`.

### One gate: `cargo tauten verify` (second rollout step)

`verify --level ship|full` runs lanes in order: `check`, `proofs`,
`bounded`, and `mutants` when the project lists it in
`[workspace.metadata.tauten.verify]`. Each lane ends as `pass`, `fail`,
`not run` or `not configured`; the exit code is decided by
`control::admit` over the configured lanes (a lane that did not run never
passes; a lane the project did not configure is not a control and is
printed as such). `verify --check-records --require-level full` is the
read-only release step over both records. `verify --level fast` stays
`check`.

### Trusted (new section in `proofs/TRUST.md`)

- **Kani:** the nightly rustc it drives (not the stable compiler that
  builds the release), its MIR-to-goto translation, CBMC and the SAT
  solver, Kani's models of `std`, and every `kani::assume` and stub a
  harness uses. Code is compiled under `cfg(kani)`.
- **loom:** its model of `std::sync`, atomics and the C11 memory
  orderings; that the code under test reaches every primitive through
  loom's types (code that names `std::sync` directly is not explored; the
  negative control is what notices); the test's thread and operation
  counts are the bound.
- **TLC:** the checker, and that the model describes the code (it is a
  hand-written model: `about = model`).
- **Negatives** show that a check can fail, not that it is complete.

## Compatibility and reversibility

Additive. Older binaries ignore both files. `version::admit` refuses a
newer record. Reverting removes one verb and leaves two inert files. No
adopter gate is replaced: a project keeps its own runner for as long as it
likes and can run both on the same configs.

## Alternatives

- **Parallel only: ship the tools, record nothing.** Cheapest, and it is
  the first rollout step of the image RFC. Lost: calibration, one label,
  one gate; the seven TLC runners stay.
- **Entries in `claims.toml` and `claims.json` (the shape of #23).** One
  record instead of two. Rejected for now: the proof record's level,
  provenance and ship bindings are about one gate with one tool identity;
  bounded checks run on another schedule and with other tools, and a
  bounded-only run would rewrite the proof record. The mutants lane made
  the same choice. A rendered table over both records is #23's first step.
- **A Kani result discharging `TAU-N001`/`TAU-P003`.** The kernel refuses
  it, and it should: a harness covers the inputs it builds. A separate
  "covered by a bounded check" annotation that changes no severity is
  parked behind the replay measurement (#30).
- **Lean models of what CBMC or loom explore.** Verifiers of verifiers;
  out of scope by PLAN.
- **Shuttle (randomised schedules), Miri, Apalache, TLAPS.** Not exhaustive
  within a bound (Shuttle, Miri: that is `tested`), or no consumer.
  Recorded in #30 with triggers.
- **Do nothing.** Writfold builds an eighth runner for #471.

## Evidence and tests

- Kernel unit tests; the six theorems and six mutants above.
- Fixtures: per tool, a check that is `bounded`, one whose positive is
  violated, one whose negative survives, one that times out, one with the
  tool absent, one with an empty selection; for Kani an unwinding failure;
  for loom a listed test that does not exist; for TLC a negative that
  violates a different invariant than the named one.
- Rehearsals in disposable copies (no adopter pull requests): Strop's and
  Gripsack's TLC lanes and Cadence's `models/claims.toml` through the TLC
  backend, comparing every verdict with the native runner; Strop's 19 loom
  tests through the loom backend; Writfold's #471 harnesses, or a fixture
  crate until they exist, through the Kani backend. A difference is
  reported on the tracking issue before the backend ships.
- Costs measured once each, alone, at half the cores, for the schedule
  table in ADOPTING.
- Gates: quality, unit, proofs.

## Rollout

1. **0.12.0:** the kernel module and its proofs; the two files; the verb
   with the TLC and Kani backends; `--check-record`; TRUST, MAPPING,
   STATUS and ADOPTING sections; the wording test.
2. **0.13.0:** the loom backend; the lanes of `verify` and
   `--check-records`; `cargo tauten init --bounded` (a skeleton file, the
   `check-cfg` lines, a `sync` shim example); the rendered table of #23.
3. Adopter moves are issues in each tracker and never hold a tag.

The tools arrive in the image one release earlier
([image RFC](2026-12-18-one-toolchain-image.md), 0.11.0), so a project can
run them by hand from the pinned image before step 1.

## Unresolved questions

None blocks step 1. For the owner, to answer when convenient:

1. Kani has one planned consumer (Writfold) and no second project; Alder's
   architecture RFC argues against a second prover. The backend ships on
   that basis, with the rehearsal on a fixture. Say so if a second
   consumer should be found first.
2. `scope` is a declared sentence. An alternative is to refuse it and
   print only what is mechanical.

## Decision log

- 2026-12-18: drafted (Fable) at the owner's request of the same day to
  bring Kani and loom into tauten and its image. Reverses, for TLC, Kani
  and loom only, two entries of #30: "second verifier adapters" (dropped
  2026-11-19) and "a bounded checker rung for core code" (parked behind a
  replay measurement). The measurement is kept, for the annotation
  described under Alternatives.
- 2026-12-18: Owner accepted, under a blanket approval given that day to
  proceed without waiting (RFC acceptance and merges). It was not a
  line-by-line review; the owner may amend or reverse any part.
- 2026-12-27: amended by [tested laws](2026-12-27-tested-laws.md), accepted by the owner that day: names, `Outcome::Held`, the `Kind` argument of `earned`, and `tool = "test"`.
