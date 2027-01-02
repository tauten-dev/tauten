# Step 2. World charter

**Purpose.** Fix what the project's world is and which few properties matter, each with the
choice that makes it precise, so that checks have something signed to be written against.

Templates to copy: [inventory](../../world-charter/references/inventory-template.md) and
[charter](../../world-charter/references/charter-template.md). Their rules:
[inventory](../../world-charter/references/inventory-rules.md),
[charter](../../world-charter/references/charter-rules.md). Worked example:
[the Collet charter, marked up](../../world-charter/references/charter-example.md).

## Entry condition

- The decision brief is signed (step 1). For an existing project the short form is enough.
- For shipped code: the project builds, or an installed binary exists, and its commit is known.

A charter written without a brief can be drafted, but every "Protects" line is empty and the
status cannot pass `world signed`. The three charters of 2027-01-01 are in this state.

## Inputs

| Kind of project | Inputs |
|---|---|
| Shipped code | the brief; the code at one commit; the binary; the project's documents; its issue history |
| No code | the brief, and the inventory of the design documents if one exists. Earlier "models", "bases" and draft RFCs are claims, not inputs |
| All | the method's menu and shapes ([objectives.md](objectives.md), sections 3 and 4) |

## The work, in order

### 2a. Inventory (shipped code only)

One agent, one session, from a clean export of one commit, following the
[inventory template](../../world-charter/references/inventory-template.md).
It may run the binary on temporary files. It chooses nothing. It files an issue for each
disagreement between prose and code as it goes, or lists them for the project's agents to file.

The inventory is a dated snapshot for one sign-off and is not updated afterwards. Where the
repository's rules keep such documents off its main branch, it is committed on a branch that is never
merged, and the charter cites it by full hash
([the rule](../../world-charter/references/inventory-rules.md#a-dated-snapshot)).

Section B2 lists what the tool needs from each platform, with a
[probe](step-4-candidate.md#1-probes) or `unprobed`. A need that a two-line command can test is probed
now.

Exit: the inventory is committed with a complete header, every row has an id and a mark.

### 2b. The world stop

The charter writer samples ten inventory rows and follows their citations, reports corrections,
then drafts the header and section 1, asks a second session what is missing from them (an entity, an
actor, a verb, something the tool needs from a platform), and asks the owner one question, D1: is this
the world? It does not draft objectives before the answer.

**Does it belong here.** Section 1 also lists [what the tool owns](belongs-here.md#what-it-owns), and puts every verb, new
or existing, through the [crash-window test](belongs-here.md#the-crash-window-test) and the
[removal test](belongs-here.md#the-removal-test). This comes before any objective or model.

**The shared world.** The charter takes the facts that all the owner's tools share from
[one page](https://github.com/tauten-dev/tauten/blob/v3/docs/method/workstation-world.md), and says what it adds or excludes.

When the tool judges something (a checker, a test runner, a comparison), **the thing being judged is listed among
those who can interfere**. Write what it can change: the output, a count, the files it leaves, the time it takes.
Step 4 then asks [who computes each input of the verdict](step-4-candidate.md#who-computes-each-input-of-a-judgement).

Every assumption about a platform names its probe or reads `unprobed`. With no code, write the probes
that are cheap now: they need the platform and not the product. The rest are due in step 4.

While D1 waits, work that does not depend on it goes on: inventory corrections, issues for
disagreements, the seam ledger.

Exit: the owner's answer is in the acceptance record; status `world signed`.

### 2c. Objectives and decisions

For each menu entry the writer asks, from the inventory: is the ingredient there, is there a
named failure, which task of the brief does it protect? Entries that pass are ranked by stake
(how bad, how often, for which task), and the first three at most go into section 2. Each gets its
[cheats](flow.md#the-cheapest-cheat), and is reworded until each is rejected by its own words or by an
objective it names by id. Each also gets one concrete outcome it accepts and one near miss it must
refuse, for the owner to judge. Every choice met on the way is sorted by the
[sorting rule](../../world-charter/references/charter-rules.md#3-decisions) into asked, default, deferred or issue.

### 2d. Review

A second session reads the draft against the inventory with six questions:

1. Is each "Against" cell the strongest evidence the inventory holds? (Search section G and E
   for the objective; compare.)
2. Does each proposed value make its objective's named failure count as a failure?
3. Is anything in 3a a bug (one side is simply wrong) or something the owner cannot answer
   without a run?
4. Could the owner answer each row in one line, without opening another file?
5. Is any option offered that no tool could deliver under section 1?
6. What cheat is missing from the list beside each objective? Is it rejected?

For a project's first charter, put the draft to a model of another maker, or to a fresh agent when none
can be reached (`second-opinion`). The `Checked` line says which.
The reviewer's findings are settled by evidence and recorded in the pull request.

### 2e. Sign-off

The agent presents, in this order and in one message:

1. for each objective, the outcome it accepts and the near miss it must refuse, and the question "are both
   right?" Nothing else in the flow can refute a misunderstanding of what the owner wants;
2. the contested rows, three lines each: the question, the proposal, the evidence against;
3. the other asked rows as a list;
4. one sentence: "Defaults and deferred rows are in 3b and 3c; strike any."

The message points to the charter, where every row already carries its proposal, reason and
counter-evidence, so the owner can review it later and in a batch
([questions to the owner](flow.md#questions-to-the-owner)).

The owner answers by id. The agent copies the owner's words into the acceptance record. Rows not
answered stay open; the agent asks again for those only. An outcome the owner judges the other way is a
misunderstanding: reword the objective before anything is signed.

## Who writes, who checks, what the owner signs

| | Inventory | Charter |
|---|---|---|
| Writes | a survey agent | a planning agent |
| Checks | the charter writer, by sampling | a second session; another maker for a first charter |
| Owner signs | nothing | D1; the two outcomes of each objective; each asked row by id; defaults by not striking; deferrals by agreeing they wait |
| Agent may not | choose, propose, draft options | answer a row; infer an answer; treat "as proposed" as covering a contested row; put a bug to the owner as a choice |

## Exit condition (observable)

1. `world-charter.md` is committed in the project, and `world-inventory.md` (if any) is committed
   there or on its own branch.
2. Sections 1 to 5 of the charter are within 1,500 words and 150 lines; at most three
   objectives; at most seven asked rows; no empty "Against" cell. (The two caps are proposed,
   not yet decided by the owner.)
3. Every objective has its cheats and what rejects each, and the owner's judgement of its two outcomes; every assumption about a platform has a
   probe or reads `unprobed`; the `Checked` line read `candidate` when the owner signed.
4. The acceptance record has the owner's own words for every asked row.
5. Status reads `signed v1 <date>`.
6. Every disagreement and every open failure named has an issue number.
7. The project's `AGENTS.md` names the brief, the inventory and the charter.
8. Section 1 links the shared world and lists what the tool owns; every verb has its two answers of
   [does it belong here](belongs-here.md).

## What good looks like

**Good, a fact with its limits** (Collet charter, line 171): "Proof of the decision only:
`signal_deliver_iff_exact_match` ... real pid reuse is not exercised. None for `cgroup.kill`,
which goes by path with no identity check." It says what the evidence is about, and what it is
not about.

**Good, a failure shown by running** (Collet charter, line 145): "`reel locs --jsonl | stride
pick … | __collet_edit_loc` opens nothing and returns 0. It is documented at
`terminal-basis.md:69` ... **[run]**". One command, one version, one observed result, one
citation for the intent.

**Good, counter-evidence put first** (Gripsack pull request #971): "Look first at 4, 5 and 10.
The evidence argues against the proposed values as worded." This is the presentation step 2e
asks for. What went wrong came next.

**Bad, the acceptance** (all three charters, line 3): "Accepted by the owner on 1 January 2027,
as proposed. The choices marked 'proposed' below are in force." One sentence for 24 to 26
decisions, including the three the same pull request said to look at first, and four that the
Tympan charter itself marks "Left open".

**Bad, a bug asked as a choice** (Collet charter, P3): the help promises the v1 envelope and the
code prints a bare array; "Each row is a decision for the owner: change the code, or change the
prose."

**Bad, the expected result beside the check** (Tympan charter, Q5): an objective proposed "with
the check expected to fail today".

**Bad, a charter's job done by a model document** (`tauten docs/model/the-model.md`): eight
axioms, eight adversaries and six substrates, no owner decision anywhere, "Status: Canonical
living model".

## Failure modes already seen

| Failure | Evidence | Rule that answers it |
|---|---|---|
| The charter carries the inventory | Collet: 2,231 of 4,204 words are facts in sections 1, 2, 3, 6, 7 | facts cited by row id; budget |
| Too many decisions at one stop | 26, 24, 26 | cap of seven; the sorting rule |
| Prose-and-code bugs presented as decisions | 15, 11, 11 | they are issues |
| Acceptance against the charter's own evidence | Gripsack 4, 5, 10; Tympan Q4 ("stricter than what is tested") | contested rows are answered one by one |
| The inventory drafts the options | one option list in the Collet inventory became D4, word for word | the inventory holds no options |
| Inventory facts wrong or stale | binary older than the code (Tympan, Gripsack); closed issues whose fault is still in the code (Tympan #453, #461, #462, #466) | header fields; issue states; sampling by the charter writer |
| Every menu entry is walked | each charter writes up all seven, with questions under the ones "not chosen" | one line each; cap of three |
| New kinds of objective enter by the side door | Gripsack choices 14 and 15 propose "preview agrees with action" and "exact undo", which the method lists as "not yet on the menu"; accepted with the rest | a candidate objective is a proposal to the method (its section 6), asked of the owner by itself |
| The charter precedes the purpose | no project has a brief; no objective says which task it protects | entry condition; "Protects" |
| A fragile tool underneath | none at this step: the inventory and charter use no solver | — |

## The three kinds of project

### No code yet

- No inventory. The charter's section 1 carries the full table of **intended** verbs, at most
  twelve, each with the brief tasks it serves.
- Every "Evidence today" is "none". Every status is `proposed`, then `parameter signed` once the
  owner has answered its decisions.
- Prefer at most two objectives at the first sign-off; the hard limit stays three. With no code there is no failure
  history to rank stakes by, and each objective costs a model at step 3.
- The named failure is a scenario with an actor from section 1.
- Words not used: shipped, proved, verified, complete, closed, minimal, sound, formally.
- What exists already is treated as a claim. One README said "a formally verified ... harness"
  and "`26/26` executable completeness basis" with no crate in the repository. The charter writer
  quotes the owner from such documents where the owner is quoted, lists the rest under "Earlier
  claims, not evidence", and proposes to the owner that the README be reworded (an issue, not an
  edit).
- A charter can be drafted from scope documents, but it should be drafted after the brief,
  because the first thing missing is the list of tasks in the owner's words.

**Where an inventory of the design documents exists**, the charter is smaller. The header cites it
("Inventory: docs/world-inventory.md at <commit>, design only"), section 1 cites its rows as for a
shipped project, and the table of at most twelve verbs lists those the objectives mention, with a
count of the rest. Every entity and verb is still marked **intended**, and the words above are
still not used.

### Shipped code, kernel extracted to Lean (Gripsack, Tympan)

- The inventory records which decisions are in a kernel crate and which theorems exist, in
  section G, using "proved for the kernel function F under assumptions A".
- The charter's "Evidence today" may say "decision proved; wiring tested by T" or "wiring not
  tested". It never shortens this to "proved".

### Shipped code, no extracted kernel (Collet)

- The inventory says so in its header. Collet's route is "proved for the model M, tied to the
  code by differential tests"; where there is no Lean at all, the strongest evidence available
  is "property-tested".
- The charter does not propose extracting a kernel. That is an RFC (step 4).

## Sibling projects

When a project is designed or built alongside first-party siblings that call it or that it calls,
each charter states what crosses between them. Two things carry it.

**The Seams table**, in section 1 of each charter, at most 8 rows and 40 words a cell. It is
not counted in that section's 350 words, but it is in the 1,500 of sections 1 to 5:

| Sibling | What this project needs from it | Probe | What this project provides to it | Ledger row |
|---|---|---|---|---|

A sibling's output is a platform to the project that reads it, so each need has a probe or reads
`unprobed`. The ledger says that both sides wrote the same thing; the probe says that it is so.

**The seam ledger**, one file for the family. It is kept in one repository and cited by commit
from the others. It has one row per call, shared entity or shared convention, with both sides
quoted:

| Row | Call, entity or convention | Consumer says, quoted, with source | Provider says, quoted, with source | Status |
|---|---|---|---|---|

The status is one of: `agrees`, `provider silent`, `provider contradicts`, `consumer assumes
shipped`.

- A needs-row whose ledger status is not `agrees` is an issue or a row in Decisions, by the
  [sorting rule](../../world-charter/references/charter-rules.md#3-decisions).
- Closure across a seam (what one tool emits lies within what the other accepts) is an ordinary
  candidate objective. It is admitted, or not, like any other.

## When this step is skipped

- Always, for work that changes no row of the charter: bug fixes, refactors, and new verbs that
  serve a listed task and touch no objective's parameter (the verb's row of
  [does it belong here](belongs-here.md) is answered first; the RFC carries the world delta, and
  the charter's section 1 is updated as a fact after acceptance).
- Never for a new project, and never "for now": a project without a signed charter is at step
  2, and its RFCs cannot claim an objective as their reason.

## Amendments

See [step 6](step-6-loop-back.md). In short: facts are updated by the agent and logged; any change to
section 3, to an objective or to an assumption is proposed and signed.
