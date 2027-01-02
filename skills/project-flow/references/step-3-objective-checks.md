# Step 3. Objective checks

**Purpose.** Try to break one signed objective, and hand over the counterexamples.

The deliverable is counterexamples, or a plain statement that none was found within a stated
bound. A passing run is not a deliverable. "It holds" at this step means *model-checked to size
N* (about a model) or *property-tested with generator G* (about the binary), and nothing more.

**State of the evidence, said plainly.** One check has been run under the method (Collet O1,
1 January 2027): 14 counterexamples, all replayed; its review proposed eleven changes. Step 4's gates have been run
once, on one design; steps 5 and 6 have not yet been run under these rules. The nine earlier models certified themselves.

## Entry condition

- The objective is in a signed charter with status `parameter signed`: every asked row it names
  has the owner's answer.
- For a model: `alloy-capped` and the referee are available. For a test: the binary at a known
  version.

An objective whose parameter row is contested or deferred is not checked. That is the cost of
leaving such a row open, and it is the reason to answer contested rows. Where the row is open and
not contested, a check may be written on the proposed answer, since it can be undone: the row and
the report are marked `provisional`, and the objective's status stays `proposed` until the owner
answers ([questions to the owner](flow.md#questions-to-the-owner)).

## Inputs, and what is held back

| The writer is given | The writer is not given |
|---|---|
| The charter's header, section 1 (the world) without the "Probe" and "Seen to fail" columns of its tables, and the objective's Statement and Parameter, with the owner's answers | Those columns; section 2b (why the objective is here); the objective's `Cheapest cheat` and `Accepts / refuses` lines |
| The inventory sections A, B, C1, D, E, F (entities, actors, verbs, pairings, refusing states, converging verbs), without the "Tried?" column of D and the "Issue" column of E; and, as the packet's row C2, the order of reads and writes of each verb that writes (inventory C4) | Inventory sections C3, G, I, J (disagreements, failures, strong statements, earlier verdicts) |
| Section B2 of the inventory (needs from the platform), without its "Probe" column; a need that a probe refuted is sent as `not established` | The result of that probe |
| Once a design exists: its definitions, at a named commit | The design's reasons, and its authors' discussion |
| Real output formats: captured output of the binary, schemas, `--help` | The issue tracker for this objective's failures |
| The method: [objectives.md](objectives.md), sections 3, 4, 7, 8 | Earlier models of this project |
| [The referee README](https://github.com/tauten-dev/tauten/blob/main/tools/alloy-referee/README.md) | Any statement of what the check is expected to show |

The coordinator prepares this packet from
[writers-packet-template.md](../../objective-check/references/writers-packet-template.md). The held-back failures are the **test of the check**:
afterwards the reviewer compares what the check found with inventory G. A check that finds none
of the known open failures has told us about the check. The coordinator notes, per held-back
failure, whether facts kept in the packet imply it; a find of an implied failure is weak evidence.
The row C2 has this cost: "membership: not re-read" can give a failure away.

**Model first or probes first.** This is about the product's binary, and the packet says which. Probes of the
*platform* come before any model and give it its words: the packet carries each need as it is worded after
its probe, and not the result.

- **Model first** is defined by what the writer of the check had seen: neither the binaries nor any result of
  a probe of the product. The first meaningful model is committed (its asserts, bounds and results), and only
  then does the coordinator hand the binaries over. A model with no assert about the objective does not count:
  a trivial file saved early would make the order true and worthless.
- **Probes first**: the tool is explored, then a model describes what was found.
- **Each counterexample is credited** to that first commit or to a later one. Only what the first commit
  found is evidence about models; an assert added after the binary was seen may only retell it.

Both orders are allowed.

Honest limit: an agent with access to the repository can read what was held back. The rule
keeps the answers out of the prompt and out of the charter section the writer works from; it
does not make the writer blind. Where it matters, the writer runs in a work tree that contains
only the packet and the binary.

**The model is of the design.** Once a design exists, the model is built on its definitions and is run
again whenever one of them changes ([the rule](step-4-candidate.md#2-the-model-is-of-the-design)). Before
that, every mechanism in the model is the writer's guess: the report lists each as an `unlisted premise`,
and a pass that rests on one says nothing about the design that comes later.

## Choosing the tool

By the objective's stated form ([objectives.md](objectives.md), section 8), in this order:

1. **The tool ships, and the cases can be generated**: a test on the binary. Closure between
   shipped verbs; idempotence; determinism; conformance. Run twice, run the pipeline, compare.
   A replay or test passes only when the promised effect is seen; no effect is a failure.
2. **The question is what actors may do in one state, or which states are allowed**: a small Alloy
   model, then replay. Controllability. The orders of steps, crashes and kills go to the world of item 6.
3. **A space of combinations too large to run**: a small model to list the pairs, each refused
   pair replayed.
4. **Arithmetic, sizes, bit patterns**: property tests, or Kani for a bounded pure function.
5. **Orderings of real threads**: loom or an injected-fault fake, not a model.
6. **The orders of steps, crashes and kills**, safety under interleaving included:
   [an executable reference world](../../objective-check/SKILL.md#an-executable-reference-world).

**Model or world.** A question about sets and relations, with no time in it, goes to a relational model, under
[the model rules](../../objective-check/references/model-rules.md). A question about steps, crashes and interleavings
goes to an executable world, under [W1 to W10](../../objective-check/references/world-rules.md).

One check per objective at first, with one tool per outcome as the packet assigns it, and in it a statement for
[each clause](#every-clause-has-a-check-or-another-ground-that-runs). No second model "for completeness".

### One tool per outcome

A parameter can name outcomes of different shapes. The packet gives each outcome its shape and its
tool, and an objective whose outcomes have different shapes is split. The example is Collet's
objective 4.2, "whatever the named actors do between a tool's read and its write, none of the named
bad outcomes happens":

| Outcome | Shape | Tool |
|---|---|---|
| The wrong process signalled | invariant with the other actors' moves written out | explore the moves of other actors between the read and the write; replay each counterexample on the binary |
| A user's file changed | the same | the same |
| The terminal left unusable | `no shape` in the table of [objectives.md](objectives.md), section 4. It is a claim of progress: from every state in which the terminal is changed, a signal leads to exit with the restore done | a named executable alternative: a test on a pseudo-terminal, per view and per signal. A kill that cannot be caught is a named assumption |
| A secret stored | recognizer agreement | sampling: generated spellings on the binary, and no claim beyond the generator; beside it a rule in the code, that the store accepts only values that passed the one function that removes secrets |

**`no shape` does not send an outcome back at once.** The packet may name an executable alternative (a test
on a pseudo-terminal, a geometry check on the real output). It goes to the owner only when there is none.

The statement fits only the first two. The objective is three: one on interleaving, one on
termination, one on recognition.

### Every clause has a check, or another ground that runs

One table per project, `docs/checks/coverage.md`. It has a row for each objective **and each clause of it**, and for
each verb, entity, assumption and decision of the charter. The writer of a check fills the rows of its objective; the
coordinator keeps the rest.

Invented, for a mail queue. O2 reads: "a letter is delivered once, and its sender is told".

| Charter row | Covered by | Ran on | The model's coverage |
|---|---|---|---|
| O2, clause 1: delivered once | check `DeliveredOnce` | model at `a1b2c3d` | covered |
| O2, clause 2: the sender is told | test on the binary `tests/sender_told.rs` | version 1.4.0 | `open` |
| Verb `recall` | `not covered`, #31 | — | `open` |

- **A check** is named. A run is not enough, and a check on one clause does not cover the others.
- **Another ground** is one that is executed: a probe, a path of the skeleton, a test on the binary.
- **Each ground names the version or commit it ran on, and covers the clause at its full breadth.** A test that sends
  one letter does not cover a clause about a batch: the rest of the clause is a row of its own, `not covered`.
- **Anything else is `not covered`**, a finding with an issue. A sentence that says why not is not a ground.
- **What the model has and the charter does not** is listed below the table for the owner, with proposed wording
  ([step 6](step-6-loop-back.md)).

## The artifact

```
models/objectives/<O-id>-<name>.als        (or tests/objectives/<O-id>_<name>.rs)
docs/checks/<O-id>-<name>.md               the check report, at most 60 lines
docs/checks/<O-id>-<name>/                 raw outputs: referee report, receipts, test logs, the attack on the model
docs/checks/coverage.md                    the charter's rows against the checks, one table for the project
```

While counterexamples are open, a generator in another language may live under
`docs/checks/<O-id>-<name>/`; regression tests go in `tests/`.

### Check report

Copy [check-report-template.md](../../objective-check/references/check-report-template.md). Its
sections: what the check says; the referee's numbers and flags (a model) or the oracles (a test);
counterexamples with their replay; limits; nothing found for; changes to the check after the first
run; what each pass rests on, with its cheapest cheat; what the check cannot say, and where that goes; the
comparison with the held-back failures; the status proposed for the charter. Step 5 adds the
counterexample ledger to the same file. The 60 lines do not include the
ledger or the tables that the template marks as not counted.

### What it must contain

- At its beginning: what the check is evidence for, and what it is not.
- The exact commands run, with versions.
- The referee's numbers and flags as printed, with the raw report beside it.
- For every counterexample: a replay status from the fixed list `reproduced`, `not reproduced:
  <why>`, `not yet run`, and an issue number when reproduced.
- Every change made to the model after its first run.
- `Order: model first | probes first`, and for a model-first check the commit of the first model and the
  time the binaries were received. Per counterexample, the commit that first found it.
- For every assert without a counterexample: all it rests on, each restriction classed as a definition of
  the design, a signed assumption about the environment, or a search bound
  ([the test](step-4-candidate.md#2-the-model-is-of-the-design)). One that no citation justifies is an
  `unlisted premise`, and the pass is reported as resting on it.
- For a model: each assumption with its [fate](../../objective-check/SKILL.md#the-work-in-order) (granted, a control
  that runs, or a limit) and what failed when it alone was dropped.
- For a model, [what its rules ask](../../objective-check/references/model-rules.md): the breach run of each check,
  and the witness run of each with a condition; the generated faults with the check each turned red, those that turned
  only runs red, and any check that none turned red; what each reading function does not look at; the scope and its
  time per variant; the waivers left.
- For a model: that each boundary case and each move of an actor is reachable in the scope used; and for each set of laws the run that searched for a second mechanism or input with the same result.
- For every assert, and for every family of a test: the outcome of each
  [cheat on the list](flow.md#the-cheapest-cheat), its witness, and an input on which the intended mechanism
  passes and the cheat fails. For a model, put the cheat in place of the mechanism: the assert, or the one it
  cites by id and is tested with, must then have a counterexample.
- What the check cannot say, one row each, sent to a probe, the skeleton or the replay, or marked
  `unchecked`.
- For a test: per family under "nothing found", what the result was compared with.
- A skipped section fails the run or is listed in the status line.
- For a model: a `run Limit_<name>` for each thing the design as written does not prevent or cannot
  tell apart, found satisfiable, with one line saying which decision row or RFC it bears on. A model
  with no limit run says so, and why.

### What it must not contain

- "Verified", "proved", "holds", "sound", "complete". The phrase is "no counterexample found up
  to <bound>".
- A count of passing asserts or commands as a result.
- An expected number of counterexamples, mutants or clauses.
- Faults the writer picked to show the check can fail. The writer runs all that
  [the rule generates](../../objective-check/references/model-rules.md#every-fault-turns-a-check-red); a reviewer
  may pick others. A rejected cheapest cheat does not count as such a fault: it tests the wording of the
  assert and is no evidence that the check is sensitive.
- A sentence about the shipped tool drawn from the model alone. Only a replayed counterexample
  or a test says something about the binary.

### Marks

Every row of "Counterexamples" is `[run]` with its command. "Not reproduced" needs the command
that was tried.

## Running Alloy

1. Only through [`tools/alloy-referee/alloy-capped`](https://github.com/tauten-dev/tauten/blob/main/tools/alloy-referee/README.md#running-alloy-on-a-shared-machine). Never `alloy exec` directly.
2. Output on disk in the work tree, never `/tmp` (on many systems it is memory).
3. At most two Alloy processes per agent, and `--jobs` at most 2.
4. Measure before trusting: `referee.py` on every model, and read its limits. It reads the
   model through Alloy's own parser, but its test for a restatement in other words has limits.
5. Exit 0 from the referee means no flag was found. It does not mean the asserts test anything.
6. A counterexample is decoded from `-t xml`, never from the values of `-t json`. Alloy 6.2.0 leaves
   field values out of JSON instances.

## Who writes, who checks, what the owner signs

| | |
|---|---|
| Writes | An implementing agent, from the packet. |
| Checks | For a model, first [ten minutes against it](../../objective-check/SKILL.md#ten-minutes-against-the-model). Then a second session reads the model or test against the charter and the code: does each actor in the charter have a move in the model; is any premise missing from the list; does each citation justify its restriction; does the check, with those it cites by id, reject the charter's cheats and at least one more of the reviewer's own. Then it fills "Compared with the held-back failures" and has the failure of section 2b replayed against the check as a case of its own. For a first check on a project, a model of another maker. For a test, the reviewer chooses for each consumer a stand-in that does nothing useful (`cat`, `true`) and the check is run with it; a family that still passes is reported as not checked. [Who runs the challenges](step-4-candidate.md#6-attack): the reviewer with a sandbox, otherwise an implementing agent. |
| Replays | The writer or another implementing agent, on temporary files and throwaway processes. |
| The owner signs | Nothing, when the result is counterexamples that are bugs. The owner is asked when: the model was changed after a failing run; a counterexample is real and the choice is between fixing the tool and narrowing the charter; the referee's allow file would change. Each of these is a step 6 proposal. |

## Exit condition (observable)

1. The check report is committed with its raw outputs.
2. Every counterexample row has a replay status, and every reproduced one an issue.
3. The reviewer's comparison section is filled.
4. The charter's objective status is updated, as a fact, with a link to the report: `measured`
   (run and refereed), `replayed` (every counterexample has a final replay status), then
   `holding` (none reproduced, the failure that motivated the objective was replayed and is caught, and each
   held-back failure was found or its miss is explained) or `failing (#issues)`. An unexplained miss
   keeps the objective below `holding`.
5. The report's header lines are filled.
6. Every pass has its premises, its witness runs and the outcome of each cheat; every item the check cannot say has a
   destination or reads `unchecked`.
7. The objective's rows in the coverage table are filled, and every `not covered` has an issue.
8. For a model: the output of the ten minutes against it is kept beside the report, and what it found is settled.

## What good looks like

These examples were chosen before the first step 3 report existed:

**Good, a counterexample as it should be recorded** (Collet charter, line 146): "a port row
without an owner has a null `pid`, and one such line rejects the whole batch before any signal
(`cmd_signal.rs:81-136`) **[run]**". One input, one observed outcome, where in the code.

**Good, a measurement described as one** (`tauten tools/alloy-referee/README.md:214`): "The
flags are measurements, not verdicts."

**Bad, a model that states its own result** (`tauten models/relational/TautenVerifier.als:416-437`):
`a.unsatOnBase = True`, `a.noFactsProbeSat = True`, `m.rejectedByRealRust = True`. The model
asserts as data what a run was supposed to find.

**Bad, the two sides of a comparison defined as the same thing** (same file, lines 171-178):
`runtimeMirEdges` and `analyzerMirEdges` are the identical expression, so "the analyzer sees
every runtime edge" cannot fail.

**Bad, hand-picked faults counted as evidence** (`tauten docs/model/the-model.md:4`): "`13/13`
SAT single-line perturbation mutants", each written by the author of the assert it "kills".

**Bad, the result required in advance** (the earlier skills): an RFC could be locked only after
every safety assert came out without a counterexample.

## Failure modes already seen

| Failure | Evidence |
|---|---|
| Models certify themselves: the probe checked satisfiability, not whether the assert depends on the mechanism | nine models, all superseded; the warning block the earlier skills carried |
| A model is edited until it passes | requiring the result in advance made that the goal |
| The writer knows the answer | every charter prints known failures beside "Planned check" |
| Uncapped Alloy runs take the machine down | a workstation froze on 2026-12-31; the earlier skills printed uncapped commands that wrote to memory |
| Every pass rests on premises nobody listed | a model built on a charter, around a guessed mechanism, before the design existed |
| A count stands in for a result | "5/5", "13/13", "7/20", `check_basis.py:191` |
| A bounded result is called verified | `tauten README.md:63` |
| The measuring tool is itself fragile | the referee's README, "Limits" |
| A personal path in a committed model | `TautenVerifier.als:37` and its 13 mutants name one person's Alloy binary |

## The three kinds of project

| | |
|---|---|
| No code yet | Limits first: they are the part of a model's result that can change a decision before code exists. Models only. There is nothing to replay on, so every counterexample has status `not yet run` and goes into the RFC for the verb it concerns (step 4) as a required test. The objective cannot pass `measured` until code exists. Tests on output formats are written against the RFC's specified format and marked as such. |
| Shipped code, kernel extracted | Tests on the binary first. A counterexample in decision logic that lives in the kernel also becomes a Lean obligation at step 5. |
| Shipped code, no extracted kernel | The same, without the Lean obligation. Most objectives are checked by tests; a model is used where an outside actor's timing cannot be generated. |

## When this step is skipped

- For an RFC for which [the selection](step-4-candidate.md#which-objectives-to-ask) finds no objective.
- It is **re-run**, not skipped, for each objective the selection finds (step 4 requires the run before
  and after).
- An objective with status `proposed` has no check, by the entry condition.
