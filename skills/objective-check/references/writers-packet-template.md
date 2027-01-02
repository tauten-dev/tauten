# Packet: <O-id> <name>

Prepared by: <coordinator>, <date>. Charter v<N>, signed <date>, at <commit>.

## The task
Try to break the objective below. Deliver counterexamples, or say that none was found and to what
bound. Write one check, and its report from check-report-template.md.
Order: model first | probes first. For model first the packet is sent without the binaries and without any
probe result; the binaries follow when the first meaningful model is committed, with its asserts, bounds
and results.
Run in a world that is its own `git init` root, with `GIT_CEILING_DIRECTORIES`, a built (not
inherited) environment including a temporary `HOME` and `VISUAL`/`EDITOR`, and stdin from `/dev/null`.

## The world
<the charter's header and section 1, copied without the "Probe" and "Seen to fail" columns of its Seams and
Assumptions tables, as for inventory B2 below>

## The objective
Statement:  <copied>
Parameter:  <each decision it depends on: the question, and the option the owner chose with the
            owner's words. Not the other options, and not the "Against" cell.>
Where the parameter names documents or chains, quote each chain with the sentence that says what it
does. A pairing with no such sentence is written `no stated effect`; the report marks any oracle for
it as the writer's.

Outcomes: one row per bad outcome the parameter names: the outcome; its shape (objectives.md,
section 4); the tool for it. `no shape` when none fits: then name an executable alternative (a test on a
pseudo-terminal, a geometry check). With none, it is a question to the owner, not a task for the writer.

| Outcome | Shape | Tool |
|---|---|---|

<coordinator: outcomes of different shapes mean that the objective is split. A filled-in example is
in step-3-objective-checks.md, "One tool per outcome". Delete this note.>

## Facts
<inventory sections A, B, B2, C1, D, E, F. B2 without its "Probe" column, a need that a probe refuted
written `not established`; D without its "Tried?" column, E without its "Issue" column.>
C2, one row per verb that writes: each read in order (what, and whether by name or by handle), whether
it is repeated before the write, and each write in order (by name or by handle). Where the inventory
does not establish a repeat, write `not established`; the writer then models both, and the replay
decides. (Filled from inventory section C4. The inventory's own C2, verbs not shipped, is not sent.)

| Verb | Reads, in order | Repeated before the write? | Writes, in order |
|---|---|---|---|

<coordinator: such a row can give a failure away ("membership: not re-read"). Note, outside the
packet, which held-back failures it implies. Delete this note.>

Pairings in scope are those the parameter names; list any other under "outside the parameter". The
task must not widen this.

## The design's definitions
<Once a design exists: its definitions, copied from <path> at <commit>, without its reasons. Build the
model on these. Otherwise: "no design yet"; every mechanism you add is a guess, and the report lists it
as an `unlisted premise`.>

## Real formats
<captured output of the binary, schemas, --help, with the version they came from>

## Method
objectives.md, sections 3, 4, 7 and 8. The referee README and model-rules.md (models only).

## Held back from you
Something was left out on purpose: why this objective is here (charter 2b), its `Cheapest cheat`
and `Accepts / refuses` lines, the results of probes (left out of the charter's tables and the inventory's),
known failures, strong statements and earlier verdicts (inventory C3, G, I, J), the issue tracker for this objective, and
earlier models of this project. Do not look for them. If you come across one, say so in the report.
