---
name: project-flow
description: >-
  Find which step of the six-step flow a piece of work is at, and run step 1, the decision brief.
  Use at the start of a new project or tool, a new feature or verb, or a rewrite, or when joining a
  project and unsure what exists. Not for a bug fix or a refactor that keeps behaviour.
---

# Project flow

The flow goes from "why build it" to checked and proved code, and back. Read
[flow.md](references/flow.md) first; it has the whole table, what may be skipped, and the words
for evidence.

| Step | Artifact | How |
|---|---|---|
| 1 Decision brief | `docs/decision-brief.md` | below |
| 2 World charter | `docs/world-inventory.md`, `docs/world-charter.md` | the [world-charter](../world-charter/SKILL.md) skill |
| 3 Objective checks | `docs/checks/` | the [objective-check](../objective-check/SKILL.md) skill |
| 4 RFCs for the verbs | the project's RFC | below |
| 5 Build under tauten | code, tests, proofs | [step 5](references/step-5-build.md) and the [rust-architecture](../rust-architecture/SKILL.md) skill |
| 6 Loop back | an amendment | below |

One check has been run under step 3 (Collet O1, 1 January 2027). Steps 4 to 6 have not been run.

## Find the step

1. Read the project's `AGENTS.md` for the lines that name the brief, the inventory and the charter.
   If there are none, look for the files.
2. No signed brief: step 1. Signed brief, no signed charter: step 2. An objective at
   `parameter signed`: step 3. A task or a counterexample that needs a verb: step 4. An accepted
   RFC: step 5. Evidence against the charter: step 6.
3. Check the table "What may be skipped" in the flow. A bug fix goes straight to step 5.
4. Say which step the work is at, and why, in one sentence.

## Step 1: the brief

1. Interview the owner with the questions in
   [step 1](references/step-1-decision-brief.md#the-interview), one at a time.
2. Copy [decision-brief-template.md](references/decision-brief-template.md). Write sections 1, 2,
   3 and 5 in the owner's words, as quotations. Do your own cited research for section 4.
3. Put what is still unanswered under "Open questions", each with a proposal.
4. Check the form: every task has a source; no section names a verb, a command, a crate or an
   objective; at most 400 words without section 4.
5. **Stop.** The owner signs the whole brief. Record their words and where they were said.

## Step 4: an RFC for a verb

Use the project's own RFC process. Add the sections of
[rfc-sections-template.md](references/rfc-sections-template.md), at most 60 lines together, by the
rules of [step 4](references/step-4-rfcs.md). Attach the run before and after for every objective
whose check names something the RFC touches. **Stop:** the owner accepts the RFC, and answers a
Removal section by itself. Nothing is built or scheduled before that.

## Step 6: an amendment

On one of the triggers in [step 6](references/step-6-loop-back.md), copy
[amendment-template.md](references/amendment-template.md): one signed row, at most 20 lines, with
the list of failures that would stop counting. **Stop:** the charter does not change until the
owner answers. A plain bug is an issue, not an amendment.

## Questions to the owner

Write them in the document the owner will review, with options, a proposed answer, its reason and
the strongest evidence against it. Keep working on what does not depend on the answer
([the rule](references/flow.md#questions-to-the-owner)).

## Never

Follow [the list in the flow](references/flow.md#what-an-agent-never-does). At this step above all:
do not write a purpose or a task without the owner's words for it, and do not record a proposal,
silence or "as proposed" as the owner's answer.
