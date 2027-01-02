# Repair: when a review or a check breaks a design

What to do at any step when a finding shows that a design is wrong. The procedure was used once before it was
written down, and
[the record](https://github.com/tauten-dev/tauten/blob/v3/docs/method/2027-01-01-four-grounds.md#what-the-repair-itself-taught)
says what that taught. [Whatever is derived](#whatever-is-derived) holds at all times, repair or not.

## What a repair owes, by scope

A **part** is a meaning or an interface that is maintained apart from the others. It is not a file or a chapter:
a parser and a formatter described on one page are two parts if each has its own idea of "empty".

| Scope | Owes |
|---|---|
| A bug | the failing case as a [control](#inside-a-package); a search for its siblings at the other boundaries of the same behaviour; the checks it touches, passed; its [`Escaped:` line](step-6-loop-back.md#sort-every-escaped-fault) |
| One verb | the same; where its reads, writes or output change, an [RFC](step-4-rfcs.md) with its [selected objectives](step-4-candidate.md#which-objectives-to-ask) and its path through the real program; a seam trace if another part consumes the format |
| A design of one part | [repair by class](step-4-candidate.md#6-attack), then the gates that the repair voided, passed; before a second round, [a measurement](#after-one-round-measure) |
| A design of several parts | [the procedure](#the-procedure). A small one may be a single package judged by a frame that exists |

Every row ends with the rule for [every merge](step-5-build.md#before-a-merge).

## The same cause in two projects

When reviews find the same cause in two projects, the skill that both were written under is at fault. Repair the
skill first, then hold each project to the new wording. Otherwise each project gets a patch of its own, and the next
one starts with the fault. It happened on 3 January 2027, with
[three bounded models](https://github.com/tauten-dev/tauten/blob/v3/docs/method/2027-01-01-four-grounds.md#what-reviews-of-three-models-taught).

## Whatever is derived

A model, a skeleton, a page, a probe, a generated file: anything that mirrors a definition is derived from it.

- **It records the revision (a hash) of every definition it mirrors**, in itself or in a file beside it, and **a
  check in the gate fails when a definition has moved and the derived thing has not.** "Run it again when a
  definition changes" depends on somebody remembering; the check does not.
- **The builder writes the record, from what it read**: the inputs it opened, and the revisions of what it wrote.
  A hash typed by hand, or taken from the source by a launcher while the model reads its own old copy, turns the
  check green and leaves the thing stale.
- **A dependency that is missing or cannot be resolved is a failure**, never a skip. So a renamed definition
  breaks every reference to the old name.
- **Generated outputs are reproduced from a clean checkout** in the gate, and compared.
- **A mirror written by hand is compared with the definition it cites**, explicitly: who compared, which
  revisions, what differs. Running it again shows nothing about whether the two still say the same. Where both
  can be executed, [a test does the comparing](#a-copy-written-by-hand).
- **A stale thing says so in its status line until it is rebuilt**: `stale: <definition> moved, <old hash> to
  <new hash>`. A reader who opens it does not see the gate.

### A copy written by hand

A model that retells a definition in another language is such a copy. Reading the two side by side misses
differences, because the reader knows what both are meant to say.

1. **The same small cases are answered by the original and by the copy.** Take all cases up to a small size where
   that is possible, the empty one included.
2. **A script compares the answers and fails on any difference.** It runs with the gate. A case that one side cannot
   answer is a failure, not a skip.
3. **Change the copy on purpose, one word or condition at a time, and see the script fail.** A change that is not
   caught shows a missing case: add it.
4. A difference that is meant is listed with its reason, and the script expects exactly that one.

Invented: the original says that a parcel of *at most* 10 kg goes by post, and the copy says *under* 10 kg. Cases of
5 and 20 agree. The case of exactly 10 does not.

Where one side cannot be executed, the comparison is by reading, and the claim that the two agree is `argued`.

## The procedure

In this order. Before step 7 nothing is rewritten, except in the disposable revision of step 3. Each step can
be done in form only; its last sentence says what that looks like and what is asked instead.

0. **List what is derived** from the definitions about to change, and stop or retarget each, work that is running
   now included. Otherwise it goes on for hours about definitions that are gone. *The list is not finished
   here:* extend it whenever the sweep widens the scope, or the siblings' jobs go on running.
1. **Triage every finding.** One row each: reproduced or not; known or a surprise; the
   [ground](flow.md#the-four-grounds) that should have caught it. *"Not reproduced" and "known" are easy to
   write:* the first needs the run, or why it could not run; the second the id of the exact earlier finding.
2. **Sweep by class**, over the whole design, before repairing anything: a repair made for one sibling is often
   wrong for the next. *Searching for a word misses the same fault under another name:* record the condition
   searched ("a value that can be absent is read"), and the answer at each boundary where it can occur.
3. **Write the repair decisions.** Their `Checked` line says that nothing in them is checked yet. The repaired
   definitions may be put in a **disposable revision**, so that a checker can run on them and not on somebody's
   paraphrase. The original stays, for the controls. *"Reversed if we learn otherwise" says nothing:*
   name the observation that would reverse each decision.
4. **Run the cheap checks on them**: a probe for each platform assumption that a decision rests on, then the cheap
   statements and boundary witnesses of [gate 2a](step-4-candidate.md#2-the-model-is-of-the-design). A review is
   costly, and wasted on what a probe refutes.
5. **Have the decisions challenged** by a seat that did not write them
   ([second-opinion](../../second-opinion/SKILL.md#when)), because a wrong decision is copied into every part. This
   is not the [attack](step-4-candidate.md#6-attack) on the finished candidate, which is still owed. *Having been
   reviewed is not enough:* an objection is resolved, or the decisions it bears on are blocked. When a later
   finding changes a decision, that decision is challenged again, [after a measurement](#after-one-round-measure).
6. **Ask the charter's objectives of the repaired definitions**, with the adversary
   ([gate 2b](step-4-candidate.md#2b-the-objectives-asked-of-the-design)). It is the only check that looks between
   the parts, and done last it finds its holes after everything has been rewritten. It has found two this way: a
   failing result that is forgotten, so that a run can be repeated until it passes; and a refuted law removed
   before anything compared against it. A hole goes back to step 3. *The mechanism may change while it is built:*
   the result holds only for the revision it ran on, and is owed for the definitions finally merged.
7. **Cut the work order.** *All files can be given out with a decision left over:* check coverage both ways
   ([below](#the-work-order)).

## After one round, measure

**After one round of repairs to a design, the next step is a measurement on real code**, not another round of
reading: an adopter's code, or the design's own deciding function, put through the real tools.

1. List the numbers and answers that could overturn the design, and write their limits
   [before they are taken](measurements.md#the-limits-come-first-and-stay).
2. Take the cheapest first. Until they have reported, no new round of repairs or review starts.
3. Repair from what they found. A second review gets the results with the repairs.

It happened: a design was repaired on paper three times in a day, and each review found faults in what the last repair
had added. Then four short measurements found causes that no reading had. The lists of allowed library functions went
by a printed path, so one attribute on a crate refused
[281 functions](https://github.com/tauten-dev/tauten/blob/16eb212/spec/3.0/measure/RESULTS.md?plain=1#L119). The translator refused the design's own
deciding function as it was written.

## The work order

The repair is cut into packages. Each one names:

| Field | Rule |
|---|---|
| Owns | its files. No two packages share a file. Generated files are rebuilt, never merged by hand |
| Applies | the decisions, by id |
| Check | the controls and checks it owes: red on the wrong version, green on the right one |
| Uses | each interface it relies on, at a revision |
| After | what must be merged before it starts; there is no circle |
| Size | an estimate, so that a package too large for one seat is cut again |

- **Coverage is checked both ways.** Every decision has a package that applies it and a control; every package
  applies a decision, or is the frame.
- **A frame goes first, and alone**: the one command that runs every check, and whatever makes pages quote their
  sources. It lists the checks it discovered, and that list is compared with the checks the packages owe: a check
  outside its search pattern never runs, and nothing is red.
- **An interface between two packages is published by its owner, at a revision, before the other starts.** A
  rename or an incompatible change reopens every package that uses it, merged ones included.
- **A change in another package's file goes through its owner**, as a dependency with an entry and a resolution.
  This holds while both packages are running: the one who needs the change writes a request (the file, what is
  needed, why) and does not make the edit, not even a small one. The owner of the file answers it: done, at a
  revision, or refused, with the reason. A package with an unanswered request is not finished.
- **The one who merges fixes the merge order before the packages start**, also for packages that do not depend on
  each other. After each merge, every later branch is brought onto the moved target and
  [checked again there](step-5-build.md#before-a-merge): its earlier green was about another tree.
- **A package's report lists what it needs from others, and what it found wrong in the decisions.** The
  coordinator keeps one running list of these, each with an owner. An entry is closed by its resolution, not by
  being assigned.
- **A promise that no model can refute**, a visual one for example, has its
  [cases and its comparison](step-4-candidate.md#promises-outside-a-model) before the package is handed out.

## Inside a package

1. **The control first.** Reproduce every counterexample as a check that is red on the statement as it stood,
   [for the intended reason](step-5-build.md#1-the-counterexample-ledger), and keep it for ever. One that does not
   reproduce is reported, not dropped, and no repair is invented for it.
2. **Then the repair, in the sources.**
3. **Then the pages, from the sources.**
4. A statement that the package could not settle is `open`, with what would settle it.

The design is a candidate again when the [gates](step-4-candidate.md#the-gates) that the repair voided have
passed on the combined tree, the attack included.

## When the model fails late

A counterexample that arrives after packages have started, or after some are merged:

1. Freeze the packages that depend on the definitions it uses.
2. Keep the counterexample as a control.
3. Withdraw the candidate claims it touches, in the `Checked` line too.
4. Go back to step 3, and to step 1 if its class is new. A signed assumption that must change goes through an
   [amendment](step-6-loop-back.md) first.
5. Revise the work order. Repair or revert what was merged.
6. Repeat the affected gates on the combined tree, until they pass.

## A worked repair

Invented. `ferry copy` copies a folder and writes a record; `ferry check` reads the record and reports. The copier
and the checker are two parts. Signed objective O1: a failed copy is never reported as complete.

| Step | What was written |
|---|---|
| Finding | F1: a copy of an empty folder to a disk that is not there is reported complete |
| 0 Derived | the world model, the skeleton, the help page. The model's nightly run is stopped |
| 1 Triage | F1: reproduced on the skeleton; a surprise; ground 1, no witness for "no files" |
| 2 Sweep | condition: a value that can be absent is read. Four boundaries; one sibling, F2: no record at all also reads as complete. The help page's example is added to the derived list |
| 3 Decisions | D1: the copier always writes a status. Reversed if a killed copy can leave half a record. D2: the checker reports a missing status as failed. Reversed if records without one are in real use |
| 4 Cheap checks | probe: a copy killed while it writes leaves the old record or the new one, on the file system named. 2a: no file, one file, two |
| 5 Challenge | the previous version wrote no status, so D2 calls every old copy failed. D2 becomes: reported as `unknown`, non-zero exit. D2 alone is challenged again; it stands |
| 6 Objectives | O1 on the disposable revision: no counterexample up to 4 files and 1 copy at a time |
| 7 Work order | the frame exists. P1, the copier, applies D1 and publishes the record format at r1. P2, the checker, applies D2, uses r1, after P1. Both decisions have a package and a control |
| P1 merged | F1 was red because it said "complete", and is green. The merger made the copier skip the status for an empty folder: red. Restored |
| **Late failure** | the reviewer of P2 lifts the bound of one copy at a time. Copy 2 succeeds, and its record is read as the result of copy 1, which failed |
| Back | P2 is frozen; the trace is control F3; the claim on O1 is withdrawn. The class is new (the result of one run read as another's): triage and sweep again. D3: a record names its run. Cheap checks, challenge, and O1 again, now with 2 copies |
| Reopened | the format becomes r2, so P1 is reopened although it was merged |
| Merged | P1 and P2 on the combined tree: generated again with no difference; F1, F2 and F3 green; one fault planted for the status and one for the run's name, both red, then restored |
| Accepted | the voided gates pass on that tree, a second seat attacks the candidate, and the owner accepts it. "More than 2 copies at once" stands in Limits |
