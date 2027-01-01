# Step 6. Loop back

**Purpose.** Keep the charter true: when a check or a shipped verb contradicts it, put a
revision to the owner.

The charter is the only signed statement of what the project is for and what must hold. Without
this step it drifts in one of two ways: agents edit it to match the code, or nobody edits it and
it stops being read.

## Entry condition (triggers)

Any one of:

1. **A counterexample is real, and fixing the tool is not the obvious answer.** The check
   reproduced on the binary, and the behaviour may be intended.
2. **A check cannot be written as the parameter is worded.** (Collet D6: no tool's scope is
   written down.)
3. **A model was changed after a failing run**: an assert weakened, a fact added, an actor
   restricted, a scope lowered.
4. **A deferred row's event happened** (charter section 3c, "Decided when").
5. **A shipped verb does something the charter's section 1 does not say**, found by a later
   inventory, a bug report or a review.
6. **An objective's check has found nothing**, under any removal, and the held-back failures
   were not found either: the objective may not be checkable as stated.
7. **The owner changes their mind**, or amends the brief.
8. **The referee's allow file would change.**
9. **A probe refutes a signed assumption, or a pass rests on an assumption about the environment that no
   signed row justifies** ([the test](step-4-candidate.md#2-the-model-is-of-the-design)). A definition of
   the design and a search bound are not triggers.

Not a trigger: a counterexample that is plainly a bug. That is an issue and a fix (step 5).
The test: would the owner, shown the behaviour, say "that is wrong" without needing options?
If the agent is not sure, it asks that one question.

## Sort every escaped fault

For every fault found after the gate that should have stopped it, a plain bug included, ask which
[ground](flow.md#the-four-grounds) should have refuted the claim it broke. The fix adds what was
missing there, or the next fault of that class escapes too.

| Ground | What was missing | The fix includes |
|---|---|---|
| 1 the model | an assert, a move, a premise nobody listed, a trace row, a cheat nobody tried | that assert, move, row or cheat, run on the definitions as they are |
| 2 the platform | an assumption that was not written down, or had no probe | the assumption (an amendment if the charter must carry it) and its probe |
| 3 the program | a path the skeleton did not have | that path, run with the gate |
| 4 the shipped binary | a replay or a test | the test, seen to fail |

- Say **why** the ground missed it, one of: `absent`; `aimed at something else`; `not run`; `run and not
  read`. A new check repairs only the first. The others need the check that exists to be aimed, run or read.
- Write one line in the fix's pull request: `Escaped: ground 2; why: absent; missing: a probe for A7;
  added: probes/A7-<name>; siblings: <what was searched>, <what was found>`. This needs no amendment and no
  signature.
- The siblings are those of the fault's class, as after [a review](step-4-candidate.md#6-attack). Whoever
  reviews the fix challenges the ground and the class it was sorted under.
- A fault that breaks a design of more than one part goes through [the repair procedure](repair.md#the-procedure).
- If no ground could have caught it, write `Escaped: no ground`, and why. Several of these are the
  evidence for changing the method; one is not.

## Inputs

- The charter at its signed version, the check report or the code location that contradicts it.
- For trigger 3: the diff of the model, and the failing run from before the change.

## The artifact: an amendment proposal

At most **20 lines**, as a pull request against the charter that changes nothing in sections 1
to 5 until signed. The proposal text goes in the pull request and, once signed, one row goes in
the charter's amendment log. Copy [amendment-template.md](amendment-template.md). A filled-in example:

```markdown
# Amendment proposal A3 to the charter (v2, signed 2027-01-09)
Checked: candidate: evidence read at the cited rows; narrowing list checked by a second session; argued 1, unprobed 0, unchecked 0, open 0

Trigger:    2, a check cannot be written (docs/checks/O3-faithfulness.md, "Nothing found for")
Row:        D6, Faithfulness: which difference must show. Signed answer: c.

Evidence:   No tool's declared scope exists in one place. The check writer could not say
            whether `seam` omitting untracked files is a failure. [read] RFC-0003 1.3, RFC-0010 3.1.

Options:
  a. Keep c. First write each tool's scope (4 tools; an RFC). O3 stays `parameter signed`,
     not checked, until then.
  b. Narrow to `seam` only, whose scope RFC-0003 states. O3 is checked for one tool.
  c. Drop O3 from this charter.

If the choice narrows the charter, these stop counting as failures:
  (b) G.Faithfulness.2 (`reel status` has no degraded field), .3 (`doctor` ...), .4 (`gauge`
  keeps old rows); (c) the same, and .1 and .5.
Proposed:   a, because the signed answer is right and only its inputs are missing
Against:    (a) delays any Faithfulness check by one RFC; the corrupt-index failure
            (G.Faithfulness.1) stays open and unchecked meanwhile.
```

### What it must contain

- The `Checked` line under the title.
- The trigger, by number, and the evidence with a link to a raw report or `file:line`.
- The signed row being changed, quoted with its signed answer.
- Two or three options. "Keep as is and fix the tool" is always one of them when it is possible.
- **The narrowing list.** If any option makes the charter weaker (a narrower parameter, a
  dropped objective, a removed actor, an added assumption), the proposal lists every known
  failure and counterexample that would stop counting, by id. This is the rule that stops a
  charter from being fitted to the code quietly.
- An amendment that changes a decision or an assumption lists every report whose `Rests on` line
  names it; each such objective returns to `parameter signed` until its check has been run again.
- A proposal with its reason, and the evidence against it, as at sign-off. Work that does not
  depend on the answer continues ([questions to the owner](flow.md#questions-to-the-owner)).

### What it must not contain

- More than one signed row. One amendment, one row. Several triggers for the same row may be
  combined.
- A change already made. The model, the check and the charter stay as signed until the answer.
  (For trigger 3, where the model was already changed: the proposal shows the change, and the
  run before it; the agent says so plainly. The changed model's results are not reported as
  results until the owner answers.)
- New facts presented as choices. A fact goes in an issue or a test, and in the charter's section 1
  if it changes a row there.

## Fact updates need no signature

The agent makes these itself and logs each in the charter's amendment log with a link:

- a row of section 1 after an accepted RFC with that world delta;
- an objective's status moving forward (`check written`, `measured`, `replayed`, `holding`) or
  to `failing`, with the check report;
- an "Evidence today" line, when a test or proof lands;
- the counts in section 5.

The inventory is not updated: it is a dated snapshot. A row found wrong after the sign-off becomes an
issue, and a fact update here if the charter cites it.

An objective's status moving to `dropped` is never a fact update.

## Who writes, who checks, what the owner signs

| | |
|---|---|
| Writes | The agent that met the trigger drafts it; a planning agent reviews the options and the narrowing list before it goes to the owner. |
| Checks | A second session checks the narrowing list against inventory G and the check reports: is any failure that would stop counting missing from it? |
| The owner signs | The amendment: the option, by letter, in their words. |
| Agent may not | Apply an option before the answer; re-propose a declined amendment without new evidence; batch several rows into one question. |

## Exit condition (observable)

One of:

- the charter's amendment log has a row with the owner's words, the charter's version is
  raised, and sections 2 and 3 match the answer; or
- the proposal is closed with "declined" and the owner's words, and the charter is unchanged.

In both cases, work that waited on the answer resumes at the step it came from.

## What good looks like

**Good, the rule itself, already in each charter** (all three, line 3): "a revision is proposed
to the owner, never made by an agent."

**Good, a finding that a "closed" thing is not closed** (Tympan pull request #534): "Closed
issues whose fault is still in the code (#453, #461, #462, #466) are listed as open failures,
because they were folded into #503 and #506." The record was corrected instead of trusted.

**Good, evidence that should have become an amendment** (Gripsack charter, line 132, "What the
evidence says about the choices"): "Choice 4: under (a), a malformed block (`E0504`), an
unpatchable file (`E0519`) and every manifest error are failures, because their remedy is an
editor." This is the Against cell of an amendment, written before the signature.

**Bad, the same evidence, accepted over** (Gripsack pull request #971): "accepted as proposed ...
Every choice marked 'proposed' is in force." Choices 4, 5 and 10 are now signed in a form the
charter says will not survive the first check. The charter's own line 3 expects it: "that
choice is expected to be revised when the first checks are run". A choice signed in the
expectation of revision is a deferred row, and should have been one.

**Bad, prose and gate drifting apart with nobody asked** (Collet charter, P14): the catalogue
header says 18 of 26 tasks pass at the milestone; the file marks all 26 passing and the test
asserts 26.

**Bad, a model fitted until it passes** (the earlier skills): every safety assert had to come out
without a counterexample before the RFC could be locked. Under this rule every trigger-3 event was
invisible.

## Failure modes already seen

| Failure | Evidence |
|---|---|
| A charter signed with known counter-evidence, so that the first check must contradict it | Gripsack 4, 5, 10; Tympan Q4, Q5 |
| Open questions with no event that decides them | Tympan Q6, Q9, Q10, Q11: "Left open" |
| A document keeps the status "canonical" after its evidence is superseded | `tauten docs/model/the-model.md:3` |
| Superseded instructions stay installed | copies of the earlier skills installed on a machine stayed in use after the originals were corrected |
| Decisions marked open long after the world moved on | `tauten docs/OWNER-DECISIONS.md` rows 1 to 6, all from before 2.0 |
| Issues closed as folded while the fault remains | Tympan #453, #461, #462, #466 |
| No amendment rule in the method | the rule exists only in the three charter headers |

## The three kinds of project

| | |
|---|---|
| No code yet | Triggers 2, 3, 6, 7 and 9 apply. Amendments are cheap here and expected: the first models will show that some intended verbs cannot meet an objective together. Each is still one row, signed. |
| Shipped code, kernel extracted | All triggers. A proof that cannot be completed as the RFC planned is trigger 1 or 2 for the objective it served: the owner chooses between a different design and a weaker claim. |
| Shipped code, no extracted kernel | All triggers. |

## When this step is skipped

Sorting an escaped fault is never skipped; it is one line. An amendment has no schedule, so it is never
"skipped" either; it is entered on a trigger. Two guards against
overuse:

- **Not for bugs.** See the test under the triggers.
- **Not in bulk.** The three charters should be re-cut to the [template](../../world-charter/references/charter-template.md) at their first real
  amendment, one row at a time, and not as a rewrite put to the owner at once. *(proposed, not yet decided by the owner)*
