---
name: objective-check
description: >-
  Write one check for one signed objective, measure it, and replay its counterexamples on the
  shipped tool. Use when a charter has a signed objective without a check, or before running Alloy
  or the alloy-referee for any reason.
---

# Objective check

Step 3 of [the flow](../project-flow/references/flow.md). The full specification is
[step 3](../project-flow/references/step-3-objective-checks.md). One check has been run under
it (Collet O1, 1 January 2027): report what does not work.

The deliverable is counterexamples, or a plain statement that none was found within a stated bound.
A passing run is not a deliverable.

**Before you start:** the objective is `parameter signed` in the charter. On an open row that is not
contested a check may be written on the proposed answer, marked `provisional`. A contested or
deferred row: no check.

## The work, in order

1. **Packet** (the coordinator). Fill [writers-packet-template.md](references/writers-packet-template.md).
   It leaves out why the objective is here, known failures and earlier verdicts. These are the test
   of the check.
2. **Choose the tool** by the objective's stated form. The tool ships and cases can be generated: a
   test on the binary. Outside actors moving in any order, or reachable states: a small Alloy model,
   then replay. Combinations too many to run: a model that lists the pairs, then replay. Arithmetic:
   property tests. Real threads: loom or an injected-fault fake. A protocol of many steps:
   [an executable reference world](#an-executable-reference-world), on trial. One check per objective,
   with one tool per outcome as the packet assigns it. The report gives Tool and Bound per outcome.
3. **Write it** from the packet alone. For a model, the report says which came first. *Model first*: you
   have seen neither the binaries nor a probe result when you commit the first meaningful model, with its
   asserts, bounds and results; the coordinator hands over the binaries after that commit. *Probes
   first*: the tool is explored, then a model describes what was found. Both are allowed. Only what the
   first commit found is evidence about models
   ([the rule](../project-flow/references/step-3-objective-checks.md#inputs-and-what-is-held-back)).
   Once a design exists, build the model on
   [its definitions](../project-flow/references/step-4-candidate.md#2-the-model-is-of-the-design), and run it
   again when one changes: this is
   [gate 2b](../project-flow/references/step-4-candidate.md#2b-the-objectives-asked-of-the-design) of the design.
   Before that, list every mechanism you had to guess as an unlisted premise.
   When the objective is about a sequence (start, end, publish) or about who did something, give the model
   separate events and separate actors, and ask what happens
   [between the check and the act](../project-flow/references/step-4-candidate.md#between-the-check-and-the-act).
   Give each check [its breach run, and its witness run if it has a condition](references/model-rules.md#a-conditional-check-names-its-case),
   at the check's own scope. Let
   [nothing under suspicion switch a safety statement off](references/model-rules.md#nothing-under-suspicion-switches-a-safety-statement-off).
   Set the scope of the checks [beyond the longest scenario](references/model-rules.md#search-further-than-the-longest-scenario).
4. **Measure a model** with the referee (below). Report its numbers and flags as printed, and
   [never waive a restatement](references/model-rules.md#no-waiver-for-a-restatement). Run
   [the generated faults](references/model-rules.md#every-fault-turns-a-check-red): each turns a check red, or is a
   finding, and each check is turned red by one. For each assert that passed, list all it rests on, from the
   referee's core and your own reading, and class each restriction: a definition of the design, a signed
   assumption about the environment, or a search bound. One that no citation justifies is an `unlisted premise`: report the pass as resting on it. Add the runs for
   [each boundary case and each actor's move](../project-flow/references/step-4-candidate.md#2-the-model-is-of-the-design).
   Search once per set of laws for a second mechanism or input with the same result.
   **Give every assumption a fate**, one of three: *granted* by the design (cite where); turned into a *control*
   that runs (a probe, a test, a check in the product); or stated as a *limit*. A signed
   assumption with a probe has its control; one that reads `unprobed` is a limit. Drop each alone, run again, and
   record what fails. That the objectives fail without an assumption shows that it is needed, not that it is
   true: it is no reason to keep it without a fate. If nothing fails without it, take it out.
   For example, a model of a mail queue assumes that no message arrives twice. Without it, "each order is charged
   once" fails. So the queue's own documents grant it and a probe shows it, or the product refuses a repeated
   message, or the report says "charged once, if no message arrives twice".
5. **Cheat.** For each assert, or family of a test, put each
   [cheat on the list](../project-flow/references/flow.md#the-cheapest-cheat) in place of the mechanism,
   and run. Keep the witness, and an input on which the real mechanism passes and the cheat fails. Test
   objectives that only together reject a cheat together. If a cheat still gets through, rewrite the
   statement and record the change.
6. **Replay** every counterexample on the binary, in temporary directories and on throwaway
   processes: `reproduced`, `not reproduced: <why>` or `not yet run`. File an issue for each
   reproduced one.
7. **Route the rest.** List what the check cannot say. Send each item to a probe, the skeleton or the
   replay, or mark it `unchecked`. Fill the objective's rows in
   [the coverage table](../project-flow/references/step-3-objective-checks.md#every-clause-has-a-check-or-another-ground-that-runs),
   one per clause, with the version or commit that each ground ran on. A reason in prose is not a ground: without a
   check or another ground that runs, the clause is `not covered`, with an issue.
8. **Report.** Fill [check-report-template.md](references/check-report-template.md), at most 60
   lines without its last tables, with the raw outputs beside it. It begins with what the check is evidence for,
   and what it is not.
9. **Review.** For a model, first [ten minutes against it](#ten-minutes-against-the-model). Then a second
   session, which may be the same one, reads the check against the charter and the code, and fills
   "Compared with the held-back failures". A check that finds none of the known open failures has
   told us about the check. The reviewer also chooses at least one cheat of their own, and has the failure
   that motivated the objective replayed against the check. An unexplained miss keeps the objective below
   `holding`.
10. Update the objective's status in the charter as a fact, with a link to the report.

**Put to the owner** (as a [step 6](../project-flow/references/step-6-loop-back.md) proposal; go on
with other work meanwhile): a model changed after a failing run; a real counterexample where the
choice is between fixing the tool and narrowing the charter; a change to the referee's allow file.

## Ten minutes against the model

- **Who:** a fresh agent who did not write the model. It gets the model **without its comments**, the charter and
  the design's definitions, and neither the report nor the author's reasons.
- **When:** before the model is called done, and again after a repair.
- **Kept:** its output, beside the report.

1. **Conditions.** List every condition in the statements and in the predicates they call. For each, write a
   one-line fault that breaks the objective in the same step that makes the condition false, and run the check.
   Green condemns the statement.
2. **Faults.** Against checks only, with the statements frozen: narrow each standing predicate (one that is to hold
   in every state), and make the main step impossible while its guard stays (in a model without steps: the gate's
   acceptance). If all stay green, a predicate is tested on one side only, or progress reports on itself.
3. **Scope.** Run the longest scenarios, the usual ones and the limits, at the check's exact scope under each
   variant. Then ask the safety statements with one more whole action by each actor.
4. **Three readings.** The charter against the model
   ([the coverage table](../project-flow/references/step-3-objective-checks.md#every-clause-has-a-check-or-another-ground-that-runs)),
   and the model against the design's function, the shipped code, and the stored or sent format
   ([field by field](../project-flow/references/step-4-candidate.md#the-model-and-the-design-field-by-field)).

Invented: "while the lock is held, no photo is moved". The fault of item 1 is one step that drops the lock and moves
a photo. If the check stays green, the statement looks away at the moment of harm.

## An executable reference world

**On trial in one project**, by the owner's decision of 3 January 2027. The other projects decide after the trial.

A multi-step protocol (several actors, crashes, retries, more than about six steps) may be checked by an executable
reference world in Rust with generated schedules, replayed on the built tool.

- The relational model is kept small, for the questions that it answers well. [The model rules](references/model-rules.md)
  still bind any model that is written.
- The choice is recorded in
  [the coverage table](../project-flow/references/step-3-objective-checks.md#every-clause-has-a-check-or-another-ground-that-runs)
  as the ground for those clauses.

## Running Alloy

- Only through `tools/alloy-referee/alloy-capped` of a tauten checkout, never the plain binary.
- Output on disk in the work tree, never in `/tmp`.
- At most two Alloy processes at a time, and `--jobs` at most 2.

Details: [the referee's README](https://github.com/tauten-dev/tauten/blob/main/tools/alloy-referee/README.md).
Alloy 6 idioms: [alloy-notes.md](references/alloy-notes.md). Exit status 0 from the referee means
that no flag was found, not that the asserts test anything.

## Never

- Write a check and the result it is expected to give, or a gate and its expected count.
- Pick the faults that show your own check can fail. The author runs all the faults that a rule generates; the
  stranger chooses others. The cheapest cheat is not one: it can condemn a statement, and is never evidence that the
  check is sensitive.
- Weaken an assert, add a fact, restrict an actor or lower a scope after a failing run without
  recording it in the report.
- Write "verified", "proved", "holds", "sound" or "complete". Write "no counterexample found up to
  <bound>".
- Say something about the shipped tool from the model alone.
- Report a pass without what it rests on.
- Call a check model-first when its writer had seen the binary, or a probe of it, before the commit of the
  first meaningful model.
- Add asserts to a model so that the referee has something to measure. When every honest assert has a
  counterexample, the Referee section reads "nothing measured: all N asserts fail".
