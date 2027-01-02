# Rules for the world charter

The file to copy is [charter-template.md](charter-template.md); a worked example is
[charter-example.md](charter-example.md).

The charter is the one page the owner signs at step 2. It holds **choices**. Facts are in the
inventory and are cited by row id.

It was designed against what happened on 2027-01-01: three charters of 3,900 to 4,400 words, each
putting 24 to 26 decisions to the owner at once, all accepted in one sentence, including choices
the charter's own evidence argued against.

## Budgets (hard)

The caps on objectives (3) and on decisions (7) at one sign-off, and the rule that a contested row
is answered by itself, are *proposed, not yet decided by the owner*.

| Limit | Value | Check |
|---|---|---|
| Length, sections 1 to 5 | **1,500 words and 150 lines** | `wc -w -l` on the file without sections 6 and 7 |
| Section 1, the world, without the Seams table, what it owns and the belonging answers | 350 words; at most 15 entity rows, 8 actors, 5 assumptions | |
| The Seams table | 8 rows, 40 words a cell; counts toward the 1,500 words, not the 350 | |
| What it owns, and the belonging answers | count toward the 1,500 words, not the 350 | |
| Objectives at one sign-off | **at most 3** | |
| Each objective | 200 words | |
| Decisions asked at one sign-off | **at most 7** | rows in table 3a |
| A table cell | 40 words | |

When a draft is over a limit, the writer removes an objective (lowest stake first) and carries
it to the next sign-off. It does not shorten sentences until they are unclear, and it never
raises a limit. There is no lower limit and no target: a charter with one objective and three
decisions is complete.

## Section by section: must contain, must not contain

### Header

Must contain the [`Checked` line](../../project-flow/references/flow.md#what-a-document-says-about-itself), the status, the signed brief, the inventory with its commit (or "none, no code
yet"), and the line about what was run. An inventory that is not kept on the main branch is cited by
its full commit hash with a permanent link
([where it is kept](inventory-rules.md#a-dated-snapshot)).

Status values:

- `draft`: nothing answered.
- `world signed <date>`: the owner has answered D1 (this is the world).
- `signed v<N> <date>`: every row of 3a, and every objective's two outcomes, has an entry in section 6.

### 1. The world

**Must contain** the entities, actors, verbs and assumptions that the objectives in section 2
mention, and a count of the rest with the inventory section. Every row cites an inventory id.
It also contains the line that takes the shared world, the durable things the tool owns, and for **every** verb its two
answers to [does it belong here](../../project-flow/references/belongs-here.md). Those answers are judgements, and cite
no inventory id.

**Must not contain** what a verb reads, writes and emits (inventory C1); code types and line
numbers (inventory A); the lists of unshipped or undocumented verbs (inventory C2); any fact not
in the inventory. If the charter writer finds a new fact, it goes into the inventory first.

**Outside actors.** When the tool judges something, the thing being judged is an actor, with what it can change
([why](../../project-flow/references/step-4-candidate.md#who-computes-each-input-of-a-judgement)). So is anyone who
holds the owner's credentials: either that is a stated trust, or the design closes it.

**Assumptions.** Each row about a platform (a compiler, a filesystem, a kernel interface, a terminal, a
protocol, a file format, a library, another tool's output) has a probe and the run in which it was seen
to fail, or reads `unprobed` ([probes](../../project-flow/references/step-4-candidate.md#1-probes)).
`unprobed` is allowed here and is settled in step 4. An assumption that a probe refuted is not put to
the owner: reword it to what the platform does.

**Seams.** When the project is designed or built alongside first-party siblings that call it or that
it calls, section 1 has a Seams table: the sibling; what this project needs from it, with
its probe or `unprobed`; what this project provides to it; the row of the shared seam ledger. The ledger is one file for the family,
kept in one repository and cited by commit from the others
([its columns and statuses](../../project-flow/references/step-2-world-charter.md#sibling-projects)).
A needs-row whose ledger status is not `agrees` is an issue or a row in Decisions, by the sorting
rule below. Closure across a seam (what one tool emits lies within what the other accepts) is an
ordinary candidate objective. The table has its own budget:
at most 8 rows and 40 words a cell, outside the 350 words of section 1 and inside the 1,500 words of
sections 1 to 5.

### 2. Objectives

**Must contain**, per objective, the nine lines of the template and nothing else.

- **Statement.** One sentence that could be false. It names this project's things.
  Good: "Whatever the author or a hostile input writes, Tympan never reports `ok` for a drawing
  that breaks a stated rule without an `[[allow]]`" (Tympan charter 4.1).
  Bad: "Closure: every surface obeys its operational closures" (the earlier skills).
- **Cheapest cheat.** For each cheat on [the list](../../project-flow/references/flow.md#the-cheapest-cheat),
  the words that reject it. The good statement above still lets one through: a tool that never reports
  `ok`. Reword it, or name the objective that rejects the cheat. Objectives that only together reject a
  cheat cite each other by id, go to the same sign-off and are tested together at step 3. The line is
  not given to the writer of the check; the reviewer uses it.
- **Accepts / refuses.** One concrete outcome that the objective accepts and one near miss that it must
  refuse, each a situation in this project's words. The owner judges both before signing: a
  misunderstanding of what they want cannot be found by any check. The line is not given to the writer of
  the check.
- **Status.** One of: `proposed`, `parameter signed`, `check written`, `measured`, `replayed`,
  `holding`, `failing (#issue)`, `dropped`. Only `proposed` and `parameter signed` can be reached
  at step 2. Each later value needs a link to the check report that earned it.
- **Evidence today.** The words for evidence, and "none" where there is none. Never a count of
  tests or checks.

**Must not contain** the list of known failures (one goes in 2b, the rest stay in inventory G);
evidence tables; more than one sentence on the check to write; the name of a field of
mathematics; the expected result of the check ("expected to fail today").

**Admission.** An objective is in section 2 only if all hold:

1. the inventory shows the ingredient (or, with no code, section 1 does);
2. 2b names a failure: a past bug, an open issue, a suspected gap shown by `[run]` or `[read]`;
   with no code, a scenario in which a named actor makes a named move;
3. it protects at least one task of the brief;
4. its parameter can be settled in at most three rows of 3a;
5. its statement, with the objectives it names by id, rejects every cheat on the list, and by itself would
   fail on the failure named in 2b.

Every outcome that the parameter names fits the form of the statement and has its actor in the actor
parameter. Otherwise the objective is split
([an example](../../project-flow/references/step-3-objective-checks.md#one-tool-per-outcome)).

Minimality is never an objective in a charter. It is a question an RFC answers. *(proposed, not yet decided by the owner)*

### 2b. Why each objective is here

Kept apart so that section 1 and an objective's Statement and Parameter can be handed to the
writer of its check without the answers. The known failures not named here are the test of the
check: after it runs, the reviewer compares what it found with inventory G.

### 3. Decisions

This section is what the owner signs. The three tables are exhaustive: every choice the writer
met is in one of them, or is an issue.

**Sorting a choice.** Apply in order; the first that fits decides.

1. **It is a disagreement between prose and code, or a strong statement without evidence.**
   It is an issue (inventory C3 or I). It does not enter the charter.
2. **It belongs to an objective that is not in section 2.** Deferred, decided when that
   objective is proposed.
3. **Its plausible answers would lead to the same check being written.** Stated default.
4. **A signed document of the project already answers it** (a decision log, an accepted RFC, a
   security policy). Stated default, citing it. Unless the inventory holds evidence against that
   answer: then it is asked.
5. **It can only be answered well after a check has run** (which refusals are meant to be
   permanent; whether an order is an input). Deferred, with the event that decides it.
6. **Otherwise it is asked now.**

If more than seven are asked, remove the objective with the lowest stake and sort again.

**3a. Asked now.**

- *Options*: two or three, each one line, lettered.
- *Proposed*: one letter and its reason in a few words, or "none" where the writer cannot support
  one. Work that has gone ahead on a proposal is noted here as `provisional: <link>`, never in the
  Answer column ([questions to the owner](../../project-flow/references/flow.md#questions-to-the-owner)).
- *Against the proposal*: required. The strongest evidence against the proposed value, with its
  inventory row or citation. If the writer looked and found nothing: "none found; looked in
  inventory G.<entry>, E, and <documents>". An empty cell is not allowed.
- **A proposal must catch its own objective's named failure.** If the evidence shows the
  proposed value would not count that failure as a failure, the writer proposes a different
  value or "none".
- **An option must be one a tool could deliver.** For each option the writer asks: with the actors
  and assumptions of section 1, could any tool do this? If an actor has a move that defeats it
  whatever the tool does, or two situations look the same to the tool and the option needs them
  treated differently, the option is written
  `(cannot be met: <the move or the pair, in one line>)` and is not proposed. It stays in the row, so that the owner sees what was ruled out and
  why. Where the writer has not examined an option, the Against cell says so. The argument is
  prose in the charter's own words; no model is cited for it at step 2.
- A row whose Against cell holds evidence is **contested**: its id is written `D4 (contested)`,
  and contested rows come first in the table.

**3b. Stated defaults.** The default is the **narrowest** value that still makes the named
failure a failure. Narrow first, because widening later adds checks, while narrowing later
removes failures from view. Each default says where it comes from. The owner may strike any of
them, which moves it to 3a at the next sign-off.

**3c. Deferred.** "Decided when" is an event someone can see: "the first run of the O2 check
reports a refusing state", "an RFC proposes a second consumer of `plan --json`". Never a date and
never "later". "Until then, checks assume" is the narrowest value.

### 4. Menu entries not chosen

One line each. No overlap lists, no candidate classes, no questions.

### 5. Pointers

Counts and links only.

### 6. Acceptance record

Written by the agent from the owner's message, quoted exactly.

- One row per decision of 3a, and one per objective for its `Accepts / refuses` line. A row with no entry is
  **open**.
- **"Accepted as proposed" answers only the rows that are not contested.** For a contested row
  the owner's answer must name the row: "D4: b", or "D4: b, I know about the editor remedies".
  Until then the row is open, the objective that depends on it stays `proposed`, and the agent
  asks again with only the contested rows, three lines each.
- Defaults are recorded as one row: "3b: not struck", or the ids struck.
- The header moves to `signed v<N>` only when no row of 3a and no objective's two outcomes are open.
- An agent never fills the Answer column from inference, from silence, or from an answer given
  about another project.

### 7. Amendment log

See [step 6](../../project-flow/references/step-6-loop-back.md). Two kinds of change:

- **Facts** (no signature): a row of section 1 after an accepted RFC; a status that advanced,
  with the link to its report; an "Evidence today" line; a pointer count. The agent logs it.
- **Choices** (the owner signs): anything in section 3; an objective added, dropped or reworded;
  an assumption; a default becoming a choice.

## Two stops, not one

1. **The world stop.** The writer drafts the header and section 1, and asks D1 alone: "Is this
   the world? Anything missing, wrong, or not meant to be there?" It does not draft sections 2
   and 3 until D1 is answered, because an added or removed entity changes which objectives
   apply. D1 counts toward the seven.
2. **The sign-off.** Sections 2 and 3.

Both may happen on the same day.

## A project with no code

The same file, with these differences.

- Header: `Inventory: none, no code yet`. `Code read: none`.
- **Where an inventory of the design documents exists**, the header cites it instead
  ("Inventory: docs/world-inventory.md at <commit>, design only"), section 1 cites its rows as for
  a shipped project, and the table of 12 verbs lists the verbs the objectives mention, with a
  count of the rest. Every entity and verb is still marked `intended`, and the words listed below
  still may not appear.
- **Section 1, Verbs** is the full table, where there is no inventory to cite:

  | Intended verb | Reads | Writes | Emits | C / O / B | Serves |
  |---|---|---|---|---|---|
  | `get` | a file, a span | nothing | the bytes of the span | O | T1, T3 |

  The template adds the two columns of [does it belong here](../../project-flow/references/belongs-here.md).

  At most 12 verbs. A verb that serves no task of the brief is struck, or the brief is amended
  first. Every entity is `intended`.
- **Section 2**: "Evidence today: none" on every objective. "Status: proposed", then
  `parameter signed` once the owner has answered its decisions.
- **2b**: the failure is a scenario: "<actor> does <move> between <verb>'s read and its write;
  the result is <bad outcome>". The actor must be in section 1.
- **Words that may not appear**: shipped, proved, verified, complete, closed, minimal, sound,
  formally. Numbers of passing checks or tasks.
- Earlier documents written under the earlier skills (a "model", a "basis", an Alloy file) are listed
  under section 5 as "earlier claims, not evidence". The charter takes no sentence from them
  without the owner's confirmation.

## How the charter refers to the brief

- The header names the signed brief.
- Every objective has "Protects: T..". An objective that protects no task is not admitted.
- With no code, every verb has "Serves: T..".
- Non-goals are not restated. Section 4 may say "out of scope by the brief, section 3".
- If drafting the charter shows a task is missing or a non-goal is wrong, that is an amendment
  to the brief, by the owner, before the charter goes on.

## Who writes, who checks, what the owner signs

| | |
|---|---|
| Writes | A planning agent. Its first act is to sample the inventory (ten rows) and report corrections. |
| Checks | A second session reads the draft against the inventory: is every Against cell the strongest evidence there? Is any contested row unmarked? Is a bug sitting in 3a? Does each proposal catch its failure? For a first charter, ask a model of another maker (`second-opinion`). |
| The owner signs | D1; the two outcomes of each objective; each row of 3a by id; 3b by not striking; 3c by agreeing these wait. |
| Not signed | The inventory, "Evidence today", "Check to write", section 5. |

## Exit condition (observable)

- `wc -w` on sections 1 to 5 prints at most 1,500; table 3a has at most 7 rows; section 2 has
  at most 3 objectives.
- Every row of 3a has a non-empty Against cell.
- Every objective has a `Cheapest cheat` line, and an `Accepts / refuses` line that the owner has judged; every assumption about a platform has a probe or reads
  `unprobed`.
- Section 6 has an entry, in the owner's words, for every row of 3a; none is filled from "as
  proposed" where the row is contested.
- The pull request that records the signature changes no line of sections 1 to 5 other than
  Status lines.

## A contested row, done right

From the Gripsack charter. As it was written, in a table of ten choices:

> | 5. Controllability: target state | settled; clean (`plan --check` exits 0); the state before the failure | **settled** |

with, forty lines later: "An unreadable generation or root stops `gc` in a home that is already
settled, so #953 is caught only if the target also says that the refused command can run again."
The pull request said "Look first at 4, 5 and 10", and all three were accepted as proposed.

Under this template:

| id | Question | Options | Proposed | Against the proposal | Answer |
|---|---|---|---|---|---|
| D5 (contested) | Recovery must bring the home to which state? | (a) settled: no `pending` stands. (b) settled, and the refused command can run again. (c) the state before the failure. | b | Against (a), which the specs use: a home with an unreadable generation is already settled, so #953 would not count as a failure (R2). Against (b): "can run again" needs a definition per command; none exists. | |

The writer may not propose (a), because (a) does not catch #953, the failure that 2b names.
"As proposed" does not answer this row.

## Failure modes this template is built against

| Seen | Evidence | Rule here |
|---|---|---|
| Half the charter restates the inventory | Collet: 2,231 of 4,204 words in sections 1, 2, 3, 6, 7 | facts by row id; section budgets |
| 24 to 26 decisions at once | all three | cap of 7; sorting rule |
| Bugs asked as decisions | 15, 11, 11 | sorting rule 1 |
| Accepted against its own evidence | Gripsack 4, 5, 10; Tympan Q4, Q5 | Against cell; contested rows; the record |
| Open questions inside an accepted charter | Tympan Q6, Q9, Q10, Q11 "Left open" | 3c, with the deciding event |
| The answers printed beside the check to write | all three; Tympan "expected to fail today" | 2b is separate; no expected results |
| All seven menu entries walked | each charter: chosen plus "not chosen, and why" with questions and overlap lists | section 4, one line each; no Minimality |
| Tiers invented per charter | nine extra tier names across the three | the flow's words for evidence only |
| "In force" before any check exists | headers: "The choices marked 'proposed' below are in force" | objective status |
| An objective passes on the fault that motivated it | seen on 1 January 2027 | the cheapest cheat; admission 5 |
| An option nobody can build is offered | Kerf D2 (c), "any, with no gap", beside RFC 4:148 | options are examined; `cannot be met` |
