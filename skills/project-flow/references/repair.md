# Repair: when a design of several parts breaks

What to do when a review or a check breaks a design of more than one part, at any step. A defect that stays
inside one part needs only [the repair by class](step-4-candidate.md#6-attack). The first section holds for
every project at all times, repair or not. The procedure was used once before it was written down, and
[the record](https://github.com/tauten-dev/tauten/blob/v3/docs/method/2027-01-01-four-grounds.md#what-the-repair-itself-taught)
says what that taught.

## Whatever is derived

A model, a skeleton, a page, a probe, a generated file: anything that mirrors a definition is derived from it.

- **It records the revision (a hash) of every definition it mirrors**, in itself or in a file beside it.
- **A check in the gate fails when a definition has moved and the derived thing has not.** "Run it again when
  a definition changes" depends on somebody remembering; the check does not.
- **The first act of a repair or a rewrite** is to list what is derived from the definitions about to change,
  and to stop or retarget each, work that is running now included. Otherwise it goes on for hours about
  definitions that are gone.
- **A stale thing says so in its status line until it is rebuilt**: `stale: <definition> moved, <old hash> to
  <new hash>`. A reader who opens it does not see the gate.
- Update the recorded hash only by rebuilding or rerunning. A hash edited by hand turns the check green and
  leaves the thing stale.

## The procedure

In this order. Nothing is rewritten before step 6.

0. **List what is derived**, and stop or retarget it ([above](#whatever-is-derived)).
1. **Triage every finding.** One row each: reproduced or not; known (already listed as open or as a limit) or a
   surprise; and the [ground](flow.md#the-four-grounds) that should have caught it.
2. **Sweep by class.** For each class of defect, search the whole design for its siblings before repairing
   anything, because a repair made for one sibling is often wrong for the next.
3. **Write the repair decisions**, each with what would reverse it. Nothing in them is checked yet, and their
   `Checked` line says so.
4. **Have the decisions attacked** by a seat that did not write them
   ([second-opinion](../../second-opinion/SKILL.md)), before anything is rewritten from them: a wrong decision
   is copied into every part.
5. **Ask the charter's objectives of the repaired definitions**, in the world model and with its adversary
   ([gate 2b](step-4-candidate.md#2b-the-objectives-asked-of-the-design)), before the work order is fixed. It is
   the only check that looks between the parts, and done last it finds its holes after everything has been
   rewritten. It has found two this way: a failing result that is forgotten, so that a run can be repeated until
   it passes; and a refuted law removed before anything compared against it. A hole goes back to step 3.
6. **Cut the work order.**

## The work order

The repair is cut into packages. Each one names:

| Field | Rule |
|---|---|
| Owns | its files. No two packages share a file. Generated files are rebuilt after a merge, never merged by hand |
| Applies | the decisions, by id |
| Check | what must be red on the wrong version and green on the right one |
| After | what must be merged before it starts |
| Size | an estimate, so that a package too large for one seat is cut again |

- **A frame goes first, and alone**: the one command that runs every check, and whatever makes pages quote their
  sources. Every later package is judged by it.
- **An interface between two packages is published by its owner before the other starts.** Otherwise each side
  invents its own, and they differ.
- **A package's report lists what it needs from others, and what it found wrong in the decisions.** The
  coordinator keeps one running list of these, each with an owner, so that none is lost between packages.

## Inside a package

1. **The control first.** Reproduce every counterexample as a check that is red on the statement as it stood,
   and keep it for ever. One that does not reproduce is reported, not dropped, and no repair is invented for it.
2. **Then the repair, in the sources.**
3. **Then the pages, from the sources.**
4. A statement that the package could not settle is `open`, with what would settle it.

The package is merged by the rule for [every merge](step-5-build.md#before-a-merge). The design is a candidate
again when the [gates](step-4-candidate.md#the-gates) that the repair voided have been run again.
