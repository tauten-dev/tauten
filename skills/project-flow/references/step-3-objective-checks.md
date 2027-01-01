# Step 3. Objective checks

**Purpose.** Try to break one signed objective, and hand over the counterexamples.

The deliverable is counterexamples, or a plain statement that none was found within a stated
bound. A passing run is not a deliverable. "It holds" at this step means *model-checked to size
N* (about a model) or *property-tested with generator G* (about the binary), and nothing more.

**State of the evidence, said plainly.** As of 2027-01-01 no check has been written, measured
and replayed under the method. The nine earlier models certified themselves. This specification
is therefore a design with no run behind it; it should be revised after the first objective is
taken through it on one project.

## Entry condition

- The objective is in a signed charter with status `parameter signed`: every asked row it names
  has the owner's answer.
- For a model: `alloy-capped` and the referee are available. For a test: the binary at a known
  version.

An objective whose parameter row is open, contested or deferred is not checked. That is the
cost of leaving a row open, and it is the reason to answer contested rows.

## Inputs, and what is held back

| The writer is given | The writer is not given |
|---|---|
| The charter's header, section 1 (the world) and the objective's Statement and Parameter, with the owner's answers | Section 2b (why the objective is here) |
| The inventory sections A, B, C1, D, E, F (entities, actors, verbs, pairings, refusing states, converging verbs), without the "Tried?" column of D and the "Issue" column of E | Inventory sections C3, G, I, J (disagreements, failures, strong statements, earlier verdicts) |
| Real output formats: captured output of the binary, schemas, `--help` | The issue tracker for this objective's failures |
| The method: [objectives.md](objectives.md), sections 3, 4, 7, 8 | Earlier models of this project |
| [The referee README](https://github.com/tauten-dev/tauten/blob/main/tools/alloy-referee/README.md) | Any statement of what the check is expected to show |

The coordinator prepares this packet. The held-back failures are the **test of the check**:
afterwards the reviewer compares what the check found with inventory G. A check that finds none
of the known open failures has told us about the check.

Honest limit: an agent with access to the repository can read what was held back. The rule
keeps the answers out of the prompt and out of the charter section the writer works from; it
does not make the writer blind. Where it matters, the writer runs in a work tree that contains
only the packet and the binary.

## Choosing the tool

By the objective's stated form ([objectives.md](objectives.md), section 8), in this order:

1. **The tool ships, and the cases can be generated**: a test on the binary. Closure between
   shipped verbs; idempotence; determinism; conformance. Run twice, run the pipeline, compare.
2. **The question is about moves of outside actors in any order, or which states can be
   reached**: a small Alloy model, then replay. Safety under interleaving; controllability.
3. **A space of combinations too large to run**: a small model to list the pairs, each refused
   pair replayed.
4. **Arithmetic, sizes, bit patterns**: property tests, or Kani for a bounded pure function.
5. **Orderings of real threads**: loom or an injected-fault fake, not a model.

One check per objective at first. No second model "for completeness".

## The artifact

```
models/objectives/<O-id>-<name>.als        (or tests/objectives/<O-id>_<name>.rs)
docs/checks/<O-id>-<name>.md               the check report, at most 60 lines
docs/checks/<O-id>-<name>/                 raw outputs: referee report, receipts, test logs
```

### Check report

```markdown
# Check: O2 Safety (charter v1, signed 2027-01-09)

Written by:  <agent, model>. Packet: <commit of the packet>. Had no access to: 2b, G, I, J.
Tool:        Alloy 6.2.0 via alloy-capped | property test on <binary> <version>
Bound:       scope 5, 8 steps | generator <G>, 10,000 cases, seed <s>

## What the check says            (at most 5 lines, plain words)

## Referee                        (models only; numbers, then the flags verbatim)
clauses 41; dead 0; inert 2 (lines 88, 103); asserts 3; core sizes 7, 9, 4
flags: <as printed>
Raw report: ./O2-safety/referee.json

## Counterexamples
| CE | What happens, in one line | Replay on the binary | Issue |
|----|---------------------------|----------------------|-------|
| CE1 | actor A3 replaces the destination between the check and the rename | reproduced: <command>, <version> | #81 |
| CE2 | ... | not reproduced: the model allows a move the kernel does not | — |
| CE3 | ... | not yet run | #82 |

## Nothing found for              (what was searched and to what bound; never "holds")

## Changes to the model after the first run
| Change | Why | Seen by the owner? |

## Compared with the held-back failures      (filled by the reviewer)
Known open failures for this objective: 4. Found by this check: 2 (CE1 = G.Safety.1, ...).
Not found: 2, because <reason>.

## Status proposed for the charter: measured | replayed | failing (#81, #82)
```

### What it must contain

- The exact commands run, with versions.
- The referee's numbers and flags as printed, with the raw report beside it.
- For every counterexample: a replay status from the fixed list `reproduced`, `not reproduced:
  <why>`, `not yet run`, and an issue number when reproduced.
- Every change made to the model after its first run.

### What it must not contain

- "Verified", "proved", "holds", "sound", "complete". The phrase is "no counterexample found up
  to <bound>".
- A count of passing asserts or commands as a result.
- An expected number of counterexamples, mutants or clauses.
- Faults the writer picked to show the check can fail. The referee removes clauses; a reviewer
  may pick faults.
- A sentence about the shipped tool drawn from the model alone. Only a replayed counterexample
  or a test says something about the binary.

### Marks

Every row of "Counterexamples" is `[run]` with its command. "Not reproduced" needs the command
that was tried.

## Running Alloy

1. Only through [`tools/alloy-referee/alloy-capped`](https://github.com/tauten-dev/tauten/blob/main/tools/alloy-referee/README.md#running-alloy-on-a-shared-machine). Never `alloy exec` directly.
2. Output on disk in the work tree, never `/tmp` (on many systems it is memory).
3. At most two Alloy processes per agent, and `--jobs` at most 2.
4. Measure before trusting: `referee.py` on every model, and read its limits. It is a hand
   tokenizer, not an Alloy parser. Its test for a
   restatement in other words has limits too.
5. Exit 0 from the referee means no flag was found. It does not mean the asserts test anything.

## Who writes, who checks, what the owner signs

| | |
|---|---|
| Writes | An implementing agent, from the packet. |
| Checks | A second session reads the model or test against the charter and the code: does each actor in the charter have a move in the model; does any fact forbid the attacker's move; is any assert implied by a guard alone. Then it fills "Compared with the held-back failures". For a first check on a project, a model of another maker. |
| Replays | The writer or another implementing agent, on temporary files and throwaway processes. |
| The owner signs | Nothing, when the result is counterexamples that are bugs. The owner is asked when: the model was changed after a failing run; a counterexample is real and the choice is between fixing the tool and narrowing the charter; the referee's allow file would change. Each of these is a step 6 proposal. |

## Exit condition (observable)

1. The check report is committed with its raw outputs.
2. Every counterexample row has a replay status, and every reproduced one an issue.
3. The reviewer's comparison section is filled.
4. The charter's objective status is updated, as a fact, with a link to the report: `measured`
   (run and refereed), `replayed` (every counterexample has a final replay status), then
   `holding` (none reproduced, and the check found the held-back failures or the reviewer
   accepts why not) or `failing (#issues)`.

## What good looks like

There is no real step 3 report yet. The nearest real material:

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
| A count stands in for a result | "5/5", "13/13", "7/20", `check_basis.py:191` |
| A bounded result is called verified | `tauten README.md:63` |
| The measuring tool is itself fragile | the referee's README, "Limits" |
| A personal path in a committed model | `TautenVerifier.als:37` and its 13 mutants name one person's Alloy binary |

## The three kinds of project

| | |
|---|---|
| No code yet | Models only. There is nothing to replay on, so every counterexample has status `not yet run` and goes into the RFC for the verb it concerns (step 4) as a required test. The objective cannot pass `measured` until code exists. Tests on output formats are written against the RFC's specified format and marked as such. |
| Shipped code, kernel extracted | Tests on the binary first. A counterexample in decision logic that lives in the kernel also becomes a Lean obligation at step 5. |
| Shipped code, no extracted kernel | The same, without the Lean obligation. Most objectives are checked by tests; a model is used where an outside actor's timing cannot be generated. |

## When this step is skipped

- For an RFC that touches no entity or verb named in any objective's check.
- It is **re-run**, not skipped, when an RFC changes something a check names (step 4 requires
  the run before and after).
- An objective with status `proposed` has no check, by the entry condition.
