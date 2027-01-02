---
name: project-flow
description: >-
  Find which step of the six-step flow a piece of work is at; run step 1, the decision brief; and take
  a design or RFC from sketch to candidate (step 4) before the owner accepts it; repair a design that a
  review broke. Use at the start of a new project or tool, a new feature or verb, or a rewrite, when a
  design is to be put to the owner, when a review or a check breaks a design of several parts, or when
  joining a project and unsure what exists. Not for a bug fix or a refactor that keeps behaviour.
---

# Project flow

The flow goes from "why build it" to checked and proved code, and back. Read
[the card](references/flow.md#the-card) first: one page, and everything else elaborates it. The rest of
[flow.md](references/flow.md) has the whole table, what may be skipped, and the words
for evidence.

Every claim is sorted by the thing that can refute it, one of
[four grounds](references/flow.md#the-four-grounds): 1 the model, 2 the platform, 3 the program,
4 the shipped binary. A claim with none is labelled `argued` and counted. What the owner wants is outside all
four: only the owner can judge it.

| Step | Artifact | Grounds | How |
|---|---|---|---|
| 1 Decision brief | `docs/decision-brief.md` | none | below |
| 2 World charter | `docs/world-inventory.md`, `docs/world-charter.md` | 2 begins | the [world-charter](../world-charter/SKILL.md) skill |
| 3 Objective checks | `docs/checks/` | 1, 4 | the [objective-check](../objective-check/SKILL.md) skill |
| 4 RFCs for the verbs | the project's RFC | 1, 2, 3 | below, and [from sketch to candidate](references/step-4-candidate.md) |
| 5 Build under tauten | code, tests, proofs | 4; 2 and 3 in the gate | [step 5](references/step-5-build.md) and the [rust-architecture](../rust-architecture/SKILL.md) skill |
| 6 Loop back | an amendment | sorts faults by all four | below |

One check has been run under step 3 (Collet O1, 1 January 2027). Step 4's gates have been run
once, on one design; steps 5 and 6 have not yet been run under these rules.

## Find the step

1. Read the project's `AGENTS.md` for the lines that name the brief, the inventory and the charter.
   If there are none, look for the files.
2. No signed brief: step 1. Signed brief, no signed charter: step 2. An objective at
   `parameter signed`: step 3. A task or a counterexample that needs a verb: step 4. An accepted
   RFC: step 5. Evidence against the charter: step 6.
3. A review or a check broke a design: [repair](references/repair.md), at whatever step. After one round,
   [measure](references/repair.md#after-one-round-measure).
4. Check the table "What may be skipped" in the flow. A bug fix goes straight to step 5.
5. Say which step the work is at, and why, in one sentence.

## Every step

- **The `Checked` line.** Every document for the owner says under its title `sketch: nothing checked` or
  `candidate: <gates passed>` ([the rule](references/flow.md#what-a-document-says-about-itself)). Show a
  sketch early; only a candidate can be accepted or signed.
- **Evidence rows.** Each claim relied on has a [row](references/flow.md#evidence-rows): what it depends
  on, its result, and for which revision. A promise over missing evidence is conditional on it, by id, or
  out of scope.
- **The cheapest cheat.** Put every statement that will act as a gate through the fixed
  [list of cheats](references/flow.md#the-cheapest-cheat), and keep the witness of each outcome. Flip
  [every line of a list](references/flow.md#every-line-of-a-list) that a gate reads.
- **A measurement that decides** has [its limits written before it runs](references/measurements.md), and every number
  is read from the raw file.
- **Before changing a definition**, list [what is derived from it](references/repair.md#whatever-is-derived).
- **Before a merge**, someone other than the author runs the gate on the combined tree and
  [plants faults](references/step-5-build.md#before-a-merge).
- **Reports to the owner** say [what was only reported](references/flow.md#reported-or-rerun).

## Step 1: the brief

1. Interview the owner with the questions in
   [step 1](references/step-1-decision-brief.md#the-interview), one at a time.
2. Copy [decision-brief-template.md](references/decision-brief-template.md). Write sections 1, 2,
   3 and 5 in the owner's words, as quotations. Do your own cited research for section 4.
3. Ask the two questions of [does it belong here](references/belongs-here.md) that a brief answers: the one authority,
   and what each task lets the tool remove.
4. Put what is still unanswered under "Open questions", each with a proposal.
5. Check the form: every task has a source; no section names a verb, a command, a crate or an
   objective; at most 400 words without section 4.
6. **Stop.** The owner signs the whole brief. Record their words and where they were said.

## Step 4: a design, or an RFC for a verb

1. Use the project's own RFC process. Add the sections of
   [rfc-sections-template.md](references/rfc-sections-template.md) by the rules of
   [step 4](references/step-4-rfcs.md). Its status is `sketch: nothing checked`. The owner may read it now.
   A design of several parts that RFCs will be cut from is an
   [architecture](references/step-4-rfcs.md#an-architecture).
2. Make it a candidate by the [gates](references/step-4-candidate.md#the-gates), in order: a probe per
   assumption, the design's statements in a checker, the charter's objectives asked of its definitions, the
   walking skeleton, the seam trace, the cheapest cheats, marks with every snippet and example run, the attack.
   `not applicable` names the condition of that table that is false; the last three are never waived. A small
   tool has [its own order](references/step-4-candidate.md#the-order-for-a-small-tool).
3. Attach the run before and after for every objective that
   [the selection](references/step-4-candidate.md#which-objectives-to-ask) finds.
4. **Stop:** the owner accepts the candidate, and answers a Removal section by itself. Nothing but the
   probes, models and skeleton is built, and nothing is scheduled, before that.

## Step 6: an amendment

On one of the triggers in [step 6](references/step-6-loop-back.md), copy
[amendment-template.md](references/amendment-template.md): one signed row, at most 20 lines, with
the list of failures that would stop counting. **Stop:** the charter does not change until the
owner answers. A plain bug is an issue, not an amendment.

Every escaped fault, a plain bug too, is
[sorted by the ground that should have caught it](references/step-6-loop-back.md#sort-every-escaped-fault),
with why that ground missed it, and its fix adds what was missing there.

## Questions to the owner

Write them in the document the owner will review, with options, a proposed answer, its reason and
the strongest evidence against it. Keep working on what does not depend on the answer
([the rule](references/flow.md#questions-to-the-owner)). When the owner has said not to wait, use
[the table of decisions taken for them](references/flow.md#decisions-taken-for-the-owner).

## Never

Follow [the list in the flow](references/flow.md#what-an-agent-never-does). At this step above all:
do not write a purpose or a task without the owner's words for it, and do not record a proposal,
silence or "as proposed" as the owner's answer.
