# World charter: <project>

Checked:   sketch: nothing checked | candidate: <inventory sampled; cheats; reviewed by>; argued N, unprobed N, unchecked N, open N
Status:    draft | world signed <date> | signed v<N> <date>
Brief:     docs/decision-brief.md, signed <date>
Inventory: docs/world-inventory.md at <commit>      (or: none, no code yet; or: ... at <commit>, design only;
                                                     or: world-inventory.md at <hash, permanent link> on branch
                                                     charter/world-inventory-<date>; a dated snapshot, not kept on main)
Code read: <commit>                                 (or: none)
Nothing in this charter was run unless marked [run].

<!-- Rules: charter-rules.md. Sections 1 to 5: at most 1,500 words and 150 lines. The rows below are
     examples; replace them. -->

## 1. The world

This charter takes the shared world from
[workstation-world](https://github.com/tauten-dev/tauten/blob/v3/docs/method/workstation-world.md); it adds or excludes: <by id, with the reason, or "nothing">.

### Entities
| Entity | What it is | Inventory |
|--------|------------|-----------|
| Ring   | a session's bounded store of blocks; healthy or degraded | N12 |

### What it owns
The durable things this tool writes and owns. The authority for: <as in the brief>.

| Thing | Where it lives | Lost with a machine |
|---|---|---|
| Ring | a file in the user's state directory | all of it; no promise covers it |

### Outside actors
| Actor | What it can change without the tool | Inventory |
|---|---|---|

### Verbs
By tool, names only, each marked C (changes), O (observes) or B (both), with inventory ids.
`reel`: exec C (V41); last, out, list, locs B, they update a counter (V42-45); status O (V46).
Not shipped though described: 5 (inventory C2). Shipped though not described: 5 (C2).

Does each belong here (rules: project-flow, belongs-here.md)? Every verb is in a row; verbs with the same answers share one.

| Verb | Same crash window as <the promise>; or "no", and the seam with its format and version | Lets the tool remove, or "nothing" |
|---|---|---|

With no code: this table instead, at most 12 rows, every verb marked intended.

| Intended verb | Reads | Writes | Emits | C / O / B | Serves | Same crash window as; or "no", and the seam | Lets the tool remove, or "nothing" |
|---|---|---|---|---|---|---|---|

### Seams
Only with first-party siblings that call this project or that it calls. At most 8 rows, 40 words a cell;
not counted in the 350 words of section 1.
Ledger: <repository>, <file> at <commit>.

| Sibling | What this project needs from it | Probe | What this project provides to it | Ledger row |
|---|---|---|---|---|

### Assumptions
What the host is trusted to provide. Each is named and is carried by every claim that needs it.
Probe: a file the gate runs, and the run in which it was seen to fail; or `unprobed`, and why.

| id | Assumption | Probe | Seen to fail |
|----|------------|-------|--------------|
| A1 | A rename within one directory is atomic. | `probes/A1-rename-atomic` | <command, where it was broken> |
| A2 | ... | `unprobed`: due in step 4 | — |

## 2. Objectives

### O1. <menu entry>: <short name>
Statement:  One sentence about this project's entities and verbs.
Protects:   T2, T5 (brief).
Parameter:  D2, D3.
Cheapest cheat: does nothing, always refuses: rejected by "and an ordinary file is written" (or: by O2, tested
            with this one); always accepts: by "..."; always fails: by "..."; returns its input: cannot be expressed; published
            examples only: by "whatever the path".
Accepts / refuses: accepts <one concrete outcome>; must refuse <a near miss>. Judged by the owner: <date>.
Status:     proposed
Evidence today: one line, in the words for evidence. Detail: inventory G, <entry>.
Check to write: the shape (method, section 4) and the tool (section 8), one line.

### 2b. Why each objective is here          (not given to the writer of its check)
O1: the one failure that best shows the need, with its inventory row or issue, and whether it
    is open. Other known failures: a count and "inventory G".

## 3. Decisions

### 3a. Asked now      (at most 7; contested rows first)
| id | Question | Options | Proposed, and why | Against the proposal | Answer |
|----|----------|---------|----------|----------------------|--------|

### 3b. Stated defaults                 (in force unless the owner strikes one)
| id | Choice | Default | Why this default |
|---|---|---|---|

### 3c. Deferred
| id | Question | Decided when | Until then, checks assume |
|---|---|---|---|

## 4. Menu entries not chosen
One line each, only where the inventory shows the ingredient.
Controllability: ingredient present (R1-R4). Not at this sign-off.

## 5. Pointers
Prose and code disagree in 15 places: inventory C3, filed as #61 to #75.
Strong statements without evidence: 6 (inventory I), tracked in #76.
Concerns outside the menu: inventory H.

## 6. Acceptance record
| id | Answer | The owner's words | Date | Where said |
|----|--------|-------------------|------|------------|

## 7. Amendment log
| # | Date | What changed | Why (evidence) | Signed |
|---|---|---|---|---|
