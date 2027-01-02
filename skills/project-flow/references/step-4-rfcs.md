# Step 4. RFCs for the verbs

**Purpose.** Propose a new or changed verb with the evidence that it is needed and that it
breaks no signed objective, for the owner to accept.

This step adds five sections to the project's existing RFC template. It does not replace any
project's RFC process. What must have been run before the owner can accept is in
[From sketch to candidate](step-4-candidate.md). A design of several parts is [an architecture](#an-architecture).

## Entry condition

One of:

- a task of the signed brief is not served by the shipped verbs (with no code: the first verbs);
- a step 3 counterexample needs a guard, a verb or a changed output to fix;
- a charter amendment was signed (step 6) and needs building.

And: the charter is signed. An RFC in a project without a signed charter cannot give an
objective as its reason; it may still be written as an ordinary RFC.

## Inputs

- The brief (task ids), the charter (objective ids, decision ids), the inventory.
- The check reports of every objective that [the selection](step-4-candidate.md#which-objectives-to-ask) finds. The
  reports' `Names` lines help to find them.
- For a fix: the counterexample's id and its replay command.

## The artifact: the project's RFC, plus five sections and its evidence

Length budget for the five sections together: **70 lines**. The Evidence section is not counted: it is
tables whose rows link to runs.

Copy the sections of [rfc-sections-template.md](rfc-sections-template.md): Why, World delta, Effect
on signed objectives, Limits, Tests this RFC owes, and, only where something shipped
goes away, Removal; then Evidence for this design, and the `Checked` line under the title.
Questions to the owner go in the RFC's own "Open questions" section, in the form the file shows.

### What each section must contain, and must not

| Section | Must | Must not |
|---|---|---|
| Why | a brief task id, or a counterexample id with its report | a task written by the RFC's author; "completeness"; a count of tasks moved to passing |
| World delta | every verb, entity, actor, assumption or parameter added, changed or removed | a change to an objective, a parameter or an assumption hidden in the text: that row means step 6 first |
| Effect on objectives | for each objective that [the selection](step-4-candidate.md#which-objectives-to-ask) finds, the model or test run on the design **before** and **after**, both linked as raw reports | "expect 0"; "all checks pass"; a run by the author of a model that the author then edited, without the change recorded |
| Limits | every limit of a check report that names a touched verb; and, for each verb whose answer rests on evidence made by another tool or an earlier step, who makes that evidence and what is reported when it is missing; and which workloads, schedules, old data and combinations of versions were exercised, since the rest were not | "cannot happen" without the id of the assumption that excludes it; a limit argued from a list of worlds with no statement of why the list is complete |
| Tests owed | one test per counterexample the RFC claims to fix, and the cheapest cheat it rejects; for new behaviour with no failure behind it, a `planted` negative control: a faulty implementation that the reviewer chooses ([step 5](step-5-build.md#1-the-counterexample-ledger)) | a test with neither a failure before the change nor a planted one; a planted fault counted as a regression |
| Evidence | one row per gate of [step 4](step-4-candidate.md#the-gates), with its run or `not applicable` with the condition that is false and the row of the delta that shows it; one [evidence row](flow.md#evidence-rows) per claim; every assumption with its probe or `unprobed`; every pass with what it rests on | a row with no run behind it; a theorem that exists only as prose; "too costly" as `not applicable`; an unconditional promise over missing evidence |
| Open questions | for each: options, a proposed answer with its reason, the strongest evidence against it ([questions to the owner](flow.md#questions-to-the-owner)) | a question asked only in conversation; a proposal written as an answer |
| Removal | evidence of use | "redundant", "superseded" or "minimal" as the reason |

### An architecture

An architecture is a design of several parts from which RFCs will be cut. It is an artifact of this step,
and without a name it goes round it: no single verb's RFC carries the definitions that the parts share.

- It is one document with the `Checked` line, Limits, Open questions and Evidence. Where a change to the
  charter's world is meant, it has the World delta too.
- **It is a candidate when** its model has run on its own definitions and the charter's objectives have been
  asked of them, the skeleton walks through every
  part, the seam trace crosses every part, its status table (one [evidence row](flow.md#evidence-rows) per
  claim) is complete, and the attack is settled. The other gates hold as for an RFC.
- The owner accepts it as they accept an RFC. That accepts the parts and the definitions they share. Each
  verb still has its own RFC, which cites the architecture's rows and does not prove them again.

### Evidence words

The RFC states, for each claim, which of the flow's words applies **after it is built**, as a
plan: "decision in `plan_kernel::check_digest`, to be proved for the kernel under A2; wiring
tested by the CE1 replay". Before it is built, the tier is "model-checked to size N" at most,
and the RFC says so.

### Marks

Run results are `[run]` with the report link. Statements about current behaviour cite the
inventory row or `file:line`. A statement about what the design will do is a plan and is
written in the future tense.

## Who writes, who checks, what the owner signs

| | |
|---|---|
| Writes | A planning agent. The models, probes and skeleton are written and run by an implementing agent. |
| Checks | A second session asks: is the world delta complete (diff the RFC's verbs against charter section 1)? Is any objective of the selection missing from the table? Is there a removal without the Removal section? For an RFC with a non-empty world delta, the [attack](step-4-candidate.md#6-attack) is by a model of another maker, or by a fresh agent when none can be reached (`second-opinion`). |
| The owner signs | The RFC, and only as a candidate. Acceptance of an RFC with a world delta is also the signature on that change to the charter's section 1; the agent then updates section 1 and logs it. A row of kind "objective / parameter" or "assumption" is never accepted this way: it needs its own step 6 amendment first. The Removal section is answered by itself. |
| Delegation | Where the owner has delegated RFC acceptance to agents, the delegation covers RFCs whose world delta is "none" and that have no Removal section. Everything else waits for the owner. *(proposed, not yet decided by the owner)* Until it is decided, ask. |

## Exit condition (observable)

1. The RFC's status is `accepted`, set in a commit that quotes the owner and links where it was
   said. In a public repository the commit [paraphrases, with the date](flow.md#the-owners-words-in-public-text).
2. The charter's amendment log has the entry for the world delta, and section 1 matches.
3. Each "Tests owed" row has an issue or is in the implementation plan.
4. Nothing was built, scheduled in a milestone, or given an implementation issue before 1, other than
   the probes, models and skeleton that are its evidence.
5. At the time of 1 the `Checked` line read `candidate` and agreed with the evidence rows; every gate had a
   run, or a `not applicable` that the table of gates allows; no promise was stronger than its rows.

## What good looks like

**Good, an honest status** (`tauten docs/rfcs/README.md:164-166`): the three RFCs of 2026-12-31
are registered as `draft`, "blocked_on: Owner acceptance of draft RFC". The registry says what
is true.

**Good, evidence that the thing is needed** (Gripsack charter, choices 14 and 15): "exact undo"
and "preview agrees with action" (both still candidates, not on the menu) are each tied to real failures (#921, #945; #789, #591). An
RFC for `apply --expect DIGEST` (#951, prose only today) has a "Why" that is a counterexample,
not a wish.

**Bad, building on a draft** (tauten issues #273 to #290, milestones v2.12-M1 to v3.0-M4;
`docs/ROADMAP.md:11`: "Planned"). Eighteen issues and four milestones rest on
RFCs nobody has accepted. The RFC process itself says nothing may be built on a draft's
authority.

**Bad, evidence that is a count** (`tauten docs/rfcs/2026-12-31-first-principles-model-and-completeness-basis.md`):
"`5/5` SAT Non-Tautology Probes ... `13/13` SAT". No counterexample, no before and after.

**Bad, a removal decided by a task list** (Tympan charter, Q24): the RFC "schedules the
source-writing of `arrange` (`#512`) and the drawing plan (`#510`) for removal", both shipped
and offered in the README. The earlier skills required every large RFC to end with a list of
what to delete.

**Bad, acceptance by the author's side** (`tauten docs/OWNER-DECISIONS.md`): several rows
"accepted ... under owner delegation", next to `GOVERNANCE.md:18`, "An agent never accepts its
own RFC."

## Failure modes already seen

| Failure | Evidence |
|---|---|
| The model must pass before the RFC may be "locked" | the earlier skills |
| The RFC's reason is the agent's own catalogue | the earlier skills asked an RFC to name the catalogue items it would turn from failing to passing |
| Work scheduled before acceptance | tauten #273 to #290 |
| A design written as prose with proof sketches looks coherent and is not | about forty defects in one design, found in a day by two outside reviews ([the record](https://github.com/tauten-dev/tauten/blob/v3/docs/method/2027-01-01-four-grounds.md)) |
| A gate proposed on superseded evidence | tauten #285 (Lean-proved verdict over the A104, A105 probes); #288 (put `check_basis.py` and the unrepaired model in the gate) |
| Removal of shipped features by an agent's RFC | Tympan #510, #512 |
| A world change with no charter to change | every RFC before 2027-01-01 |
| Two rules on who accepts | method section 9 and `GOVERNANCE.md:18` against `OWNER-DECISIONS.md:29` and Tympan's `AGENTS.md` |

## The three kinds of project

| | |
|---|---|
| No code yet | The first RFCs define the first verbs. Each "Why" is a brief task. "Run before" is empty; "Run after" is the model run on the design, and every counterexample it leaves is either fixed in the design or listed under "Tests owed" with status `not yet run`; a test of new behaviour owes a `planted` control. Keep the first RFC small: the fewest verbs that serve one task end to end. The skeleton still has a path for every verb of the charter; those the RFC does not design say so and are counted as `open`. |
| Shipped code, kernel extracted | The RFC names which decision goes in which kernel function and what will be proved about it. |
| Shipped code, no extracted kernel | The RFC says "no kernel; evidence will be property tests". Moving a decision into a kernel crate is its own RFC with its own "Why" (a counterexample in that decision is the usual one). |

## When this step is skipped

- Bug fixes that restore documented behaviour; refactors; documentation. The project's own
  rules say what else needs no RFC.
- A fix for a step 3 counterexample that adds a guard without changing any verb's reads,
  writes or output **may** skip the RFC if the project's rules allow; the test owed is still
  owed (step 5).
- Never skipped for a new verb, a changed output format, or a removal.
