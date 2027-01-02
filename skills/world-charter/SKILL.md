---
name: world-charter
description: >-
  Take an inventory of a shipped tool and write its world charter for the owner to sign, or write
  the charter of a tool with no code from its decision brief. Use when a project has a signed
  decision brief and no signed charter, or when a charter needs an amendment.
---

# World charter

Step 2 of [the flow](../project-flow/references/flow.md). The full specification is
[step 2](../project-flow/references/step-2-world-charter.md); the menu of objectives is in
[objectives.md](../project-flow/references/objectives.md), sections 3 and 4.

**Before you start:** a signed decision brief. Without one, use the
[project-flow](../project-flow/SKILL.md) skill; a charter drafted without it stays `draft`.

## The work, in order

1. **Inventory** (shipped code). From a clean export of one commit, fill
   [inventory-template.md](references/inventory-template.md) by
   [its rules](references/inventory-rules.md). It records facts with marks and chooses nothing.
   File an issue for each place where prose and code disagree. Write a
   [probe](../project-flow/references/step-4-candidate.md#1-probes) for each need from a platform (B2)
   that a short command can test. Commit it.
   With no code there is no inventory, unless there are design documents worth surveying.
2. **Sample it.** As the charter's writer, follow the citations of ten rows and report
   corrections.
3. **The world stop.** Copy [charter-template.md](references/charter-template.md). Draft the header
   and section 1 only, with what the tool owns and each verb's answers to
   [does it belong here](../project-flow/references/belongs-here.md). Each assumption names its probe or reads `unprobed`. Ask a second session what is
   missing, then ask the owner D1: is this the world? **Stop** drafting until it is answered.
   Meanwhile correct the inventory, file issues, and fill the seam ledger if there are siblings.
4. **Objectives.** For each menu entry: is the ingredient there, is there a named failure, which
   task of the brief does it protect? Rank by stake and take the first three at most. Beside each, go
   through the [list of cheats](../project-flow/references/flow.md#the-cheapest-cheat) and write what
   rejects each: words of the statement, or another objective by id. If nothing does, reword the
   statement. Write one concrete outcome the objective accepts and one near miss it must refuse.
5. **Decisions.** Sort every choice by
   [the sorting rule](references/charter-rules.md#3-decisions) into asked, default, deferred or
   issue. Give each asked row a proposal with its reason, and the strongest evidence against it.
6. **Review.** A second session checks the draft with the six questions of step 2d. It also asks:
   do the brief's tasks only describe what today's commands already do? Does any stated principle
   exist only to excuse a missing mode? For a first charter, use the
   [second-opinion](../second-opinion/SKILL.md) skill.
7. **Sign-off. Stop.** The `Checked` line reads `candidate`, with what was checked. One message: each
   objective's accepted outcome and near miss, for the owner to judge, since nothing else can refute a
   misunderstanding; then the contested rows, three lines each; then the other asked rows; then "Defaults and deferred rows are in 3b and 3c; strike any." Copy the owner's
   words into the acceptance record. Ask again only for rows that are still open.
8. Name the brief, the inventory and the charter in the project's `AGENTS.md`.

## Limits

Sections 1 to 5: 1,500 words and 150 lines. At most 3 objectives and 7 asked decisions at one
sign-off (both caps are proposed, not yet decided by the owner). Over a limit, carry an objective to
the next sign-off. There is no lower limit. All budgets: [charter-rules.md](references/charter-rules.md).
A filled-in charter: [charter-example.md](references/charter-example.md).

## An amendment

Facts are updated and logged by the agent. Any change to a decision, an objective or an assumption
is proposed to the owner: [step 6](../project-flow/references/step-6-loop-back.md).

## Never

- Write an assumption about a platform without its probe or the word `unprobed`.
- Answer a row, or infer an answer from silence or from another project.
- Take "accepted as proposed" as the answer to a contested row.
- Put a bug to the owner as a choice, or write options into the inventory.
- Copy facts into the charter that an inventory row can carry.
- Print the expected result of a check, or known failures outside section 2b.
- With no code: write shipped, proved, verified, complete, closed, minimal, sound or formally.
