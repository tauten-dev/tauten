# The Collet charter marked up against the template

Source: `collet-dev/collet` pull request #54, `docs/world-charter.md`, 270 lines and 4,204 words
`[run: wc]`, read in full. Template: [charter-template.md](charter-template.md).

This is a markup, not a replacement. The accepted charter stays in force until the owner signs
an amendment. The re-cut at the end shows that the template's budget can hold this project; it
is an example and carries no signature. It was written before the template had the `Checked` line, the
probe columns and the `Cheapest cheat` and `Accepts / refuses` lines, and does not show them.

## What the charter already does well

Keep these habits; the template takes several of them from here.

- It says what was run and what was only read (line 9), and marks the six reproduced failures
  `**[run]**`.
- It defines its words for evidence before using them (line 13), and refuses to count the
  project's own models (line 15).
- It separates a proof of a decision from what the binary does: "Proof of the decision only ...
  real pid reuse is not exercised. None for `cgroup.kill`, which goes by path with no identity
  check" (line 171). This is the best single row in the three charters.
- It asks "is this the world?" first (D1, line 19).
- It says that leaving hostile remote output out of the objective "does not retire those
  defences" (line 158).

## Section by section

| Section (lines, words) | Verdict | What happens to it |
|---|---|---|
| Header, status and scope (1-15, about 300) | **cut to 6 lines** | Line 3's one-sentence acceptance becomes the acceptance record, one row per decision. Line 7's links and line 11's definitions go: the template and the flow define them. Line 13's tier definitions are replaced by the flow's words. Line 15 becomes a pointer in section 5. |
| 1 Entities (17-52, 516) | **move to the inventory; keep 12 rows** | 32 rows. The three objectives proposed mention about twelve: process, cgroup, bound port, git state, ring, block, terminal, command history, secret, bridge artifact, adoption, location. The other twenty stay in inventory section A. The "Code type" column is inventory material. The last three rows ("prose only") are disagreements and go to C2. |
| 2 Outside actors (54-66, 170) | **keep, shortened** | Eight rows, within the limit. Each cell cut to the moves the objectives use. |
| 3 Tools and verbs (67-132, 700) | **move to the inventory; keep 8 lines** | Five tables of reads, writes and emits are inventory C1. The charter keeps, per tool, the verb names with C, O or B, and the † set, which matters: "four verbs presented as observers also write". Lines 130-132 (not shipped; not in prose) are inventory C2; the charter keeps the two counts. |
| 4 preamble (136) | **cut** | "An objective stays only if ..." restates the method. "No open issue tracks the open failures below" is the most useful sentence in the section and becomes an action: file them (section 5 pointer). |
| 4.1 Closure (138-152, about 330) | **keep statement; split the rest** | Statement: keep. D2 and D3: merge into one stated default (below). The four failures: the first goes to 2b as the named failure; all four go to inventory G, where the three marked `[run]` were missing, since the inventory ran nothing. "Evidence today": one line. "Planned check": one line. |
| 4.2 Safety (154-176, about 400) | **keep statement; split the rest** | D4, D5: asked. The evidence table (four rows with line numbers) moves to inventory G; the charter keeps one line and the `cgroup.kill` gap. The "Suspected" failure (raw mode after SIGTERM) must not be shown to the writer of the check: it is exactly what the check should find by itself. |
| 4.3 Faithfulness (178-193, about 300) | **keep statement; split the rest** | D6: asked, contested (below). Five failures: one to 2b, all to inventory G. |
| 4.4 Idempotence and determinism (195-210, about 300) | **carry to the next sign-off** | The template allows three objectives. This one has the lowest stake: its named failures are fixed (`339d933`, #38) or "by design" (line 206), and the open items are missing tests. D7 and D8 become deferred rows. One line in section 4. |
| 5 Not chosen (212-218, 303) | **cut to 3 lines** | Controllability: one line with the inventory rows; D9 deferred. Coverage: one line; D10 deferred; the paragraph about `tests/basis.rs` is a finding about a strong statement and goes to inventory I. Minimality: the list of 12 overlaps is cut; it leads to no decision, and the template keeps Minimality out of charters. |
| 6 Prose and code disagree (220-240, 410) | **move out entirely** | "Each row is a decision for the owner: change the code, or change the prose." Under the template none is a decision. All 15 go to inventory C3 and each gets an issue. Several have an obvious answer that needs no owner: P3 (help promises an envelope, code prints an array), P14 (header says 18, test asserts 26), P15 (one file contradicts itself). The charter keeps one line: the count and the issue range. |
| 7 Strong statements (242-262, 435) | **move out entirely** | 15 rows, all facts: inventory I. D11 ("add evidence or weaken the wording?") is not a choice the owner has to make row by row: a statement with no evidence is reworded to what is backed, as an issue. The charter keeps one line. |
| 8 Concerns outside the menu (264-270, 127) | **move out** | Inventory H. One pointer line. |

## The 26 decisions, sorted by the template's rule

| Was | Becomes | Rule | Note |
|---|---|---|---|
| D1 the world | **asked** (the world stop) | 6 | asked alone, before sections 2 and 3 are drafted |
| D2 which compositions | **stated default** | 4 | the statement is already about "each pipeline the docs present"; the documents name them |
| D3 outside tools inside? | merged into D2's default | 4 | it follows from D2: the chains name git, rg, cargo and editors |
| D4 which actors | **asked, contested** | 6 | the code defends against the actor the proposal leaves out |
| D5 which outcomes are bad | **asked** | 6 | a stake; only the owner has it |
| D6 which difference is relevant | **asked, contested** | 6 | the proposed value cannot be checked until each tool's scope is written down |
| D7 declared inputs | **deferred** | 2 | belongs to the objective carried over |
| D8 which verbs converge | **deferred** | 2 | the same; it also proposes convergence for three verbs where "no intent is stated today" |
| D9 which refusals are permanent | **deferred** | 2, 5 | Controllability is not proposed |
| D10 is coverage wanted | **deferred** | 2 | needs a class from the owner, which is a brief question |
| D11 add evidence or weaken | **issue** | 1 | strong statements without evidence |
| P1 to P15 | **15 issues** | 1 | prose and code disagree |

Twenty-six decisions become **4 asked** (two of them contested), **1 stated default** (from two),
**4 deferred** and **16 issues**.

What the owner would have had to do: answer D1; then read three objectives and answer D4, D5
and D6, with D4 and D6 each needing their own line.

## What the template would have changed in the outcome

1. **D6 would not have been accepted as worded.** The charter says of its own proposal: "Each
   tool's scope then has to be written down; today it is spread over the RFCs" (line 182). A
   Faithfulness check needs "the relevant difference" to be written. Accepted "as proposed",
   the objective is in force with a parameter no one can apply. Under the template the row is
   contested, stays open, and the owner sees the real choice: write the scopes first (a task),
   or take (a) for one tool.
2. **The check writer would not have been handed the answers.** Sections 4.1 to 4.4 list 13
   failures with file and line beside each "Planned check". A writer given this charter can
   write checks that find exactly those.
3. **Fifteen bugs would be in the tracker.** "No open issue tracks the open failures below"
   (line 136) was true when the charter was accepted and the acceptance did not change it.
4. **The inventory would have been corrected.** The charter writer reproduced six failures by
   running the binaries (pull request #54). They are in the charter only. The inventory still
   says nothing was run.

## The re-cut

Inventory ids are placeholders (`A`, `G.Safety`): the Collet inventory has no row ids yet. Issue
numbers are placeholders.

<!-- recut:begin -->
# World charter: Collet

Status:    draft
Brief:     docs/decision-brief.md (not written yet)
Inventory: docs/world-inventory.md at e7ad58b
Code read: e7ad58b. Binaries run: 0.7.0, on temporary files and processes.

## 1. The world

### Entities
| Entity | What it is | Inventory |
|---|---|---|
| Process | a Linux process, known by pid and start time | A |
| Cgroup | a cgroup v2 path | A |
| Bound port | a listening socket, with its owner when known | A |
| Git state | HEAD, refs, objects, index, worktree | A |
| Location | path, line, column | A |
| Ring | a session's bounded store of blocks; healthy or degraded | A |
| Block | one command line, its output and exit status | A |
| Terminal | the tty and its mode | A |
| Command history | commands run, with exit, time, directory | A |
| Secret | text matching a credential pattern | A |
| Bridge artifact | a generated theme file for another tool | A |
| Adoption | the line in another tool's config that loads an artifact | A |

Twenty more entities: inventory A.

### Outside actors
| Actor | What it can change without the tools | Inventory |
|---|---|---|
| Kernel and time | processes exit, pids are reused, tmpfs fills | B |
| Other programs of the same user | write the repository, bind ports, edit configs, read the ring | B |
| Dotfiles manager | makes config destinations symlinks into a read-only store | B |
| The user by hand | edits the history store and rc files, types a secret | B |
| Package manager | upgrades a tool while an older relay runs | B |
| Upstream of a pipe | closes early, stalls, sends escape sequences | B |
| Terminal emulator | resizes, closes, ignores sequences | B |
| Remote shell | prints bytes that look like local prompt marks | B |

### Verbs
`gauge`: views O; signal bar C; `--json`, `--ports`, `--procs` O; `signal` C.
`seam`: view, `--pick-hunk`, `--locate`, `--json` O.
`stride`: `hook` B; `record`, `jump add`, `import`, `theme apply`, `theme osc` C; `prompt`,
`pick`, `complete`, `doctor`, `theme adopt`, `init bash` O; `history`, `search`, `jump query` B.
`reel`: `exec` C; `last`, `out`, `list`, `locs` B; `status` O.
Four verb groups presented as observers also write (inventory C1, marked †).
Described and not shipped: 5. Shipped and not described: 5 (inventory C2).

### Assumptions
A1. A pid with its start time names one process for the life of the machine.
A2. A rename within one directory is atomic.

## 2. Objectives

### O1. Closure: documented pipelines work
Statement:  For each pipeline the documents present, whatever the left command emits, the right
            command accepts, and the pipeline does what the text beside it says.
Protects:   (brief not written)
Parameter:  default Q1.
Status:     proposed
Evidence today: example tests of parts of three chains; none of a whole chain. Inventory G.Closure.
Check to write: run each intended pipeline on the binaries, with a stub editor and a throwaway
            process (method 4, producer within consumer; tests).

### O2. Safety: no bad outcome whatever the actors do
Statement:  Whatever the named actors do between a tool's read and its write, none of the named
            bad outcomes happens.
Protects:   (brief not written)
Parameter:  D4, D5.
Status:     proposed
Evidence today: signalling decision proved for the model, tied by differential tests; real pid
            reuse not exercised; none for `cgroup.kill`. Inventory G.Safety.
Check to write: a small model where each actor may step between read and write; each
            counterexample replayed on the binary (method 4, attacker's moves written out).

### O3. Faithfulness: differences show, and "could not read" is not "nothing there"
Statement:  If two states differ within what a tool says it shows, its output differs; when a
            tool could not read its source, it says so.
Protects:   (brief not written)
Parameter:  D6.
Status:     proposed
Evidence today: example tests that a seeded difference appears; none for unreadable sources.
            Inventory G.Faithfulness.
Check to write: pairs of states per observer from the real output formats, then a test per pair
            on the binary (method 4, two-world property).

### 2b. Why each objective is here
O1: `reel locs --jsonl | stride pick | __collet_edit_loc` is documented, opens nothing and exits
    0 [run, 0.7.0]. Open, not filed. Three more: inventory G.Closure.
O2: `theme apply` replaces a symlinked destination that `adopt --write` refuses [run, 0.7.0].
    Open, not filed. Three more: inventory G.Safety.
O3: a corrupt git index gives an empty diff and exit 0 [run, 0.7.0]. Open, not filed. Four
    more: inventory G.Faithfulness.

## 3. Decisions

### 3a. Asked now
| id | Question | Options | Proposed, and why | Against the proposal | Answer |
|---|---|---|---|---|---|
| D1 | Is section 1 the world? | yes; or name what is missing, wrong or unwanted | yes: the objectives mention no others | Three entities exist in prose only (carrier, catalogue task, surface) and are left out here; say if they belong. | |
| D4 (contested) | Safety: which actors count? | (a) kernel and time. (b) plus other programs of the same user, dotfiles managers included. (c) plus hostile remote output. | b: O2's named failure needs it | The code already defends against (c) (nonce on prompt marks, sanitising, colour grammar) with proofs; with (c) outside, no check of this objective covers those defences. Nothing found against (b) over (a): O2's failure needs (b). | |
| D6 (contested) | Faithfulness: which difference must show? | (a) any difference in the source, as `git diff` would show. (b) differences within each tool's declared scope. (c) as (b), and unreadable differs from empty. | c: O3's named failure needs it | No tool's scope is written in one place; (b) and (c) cannot be checked until it is. `seam` omits untracked files and submodules, and whether that is declared is unsettled. | |
| D5 | Safety: which outcomes are bad? | the list: wrong process signalled; a secret stored; a user's file changed; the terminal left unusable. Add or strike. | the list: it is the accepted charter's own | None found; looked in inventory G.Safety, E, and RFC-0013 section 2.2, which accepts same-user reading of the ring. | |

### 3b. Stated defaults
| id | Choice | Default | Why this default |
|---|---|---|---|
| Q1 | Closure: which pipelines are intended | those shown in terminal-basis section 3, RFC-0010 section 7 and RFC-0013 section 6, with the outside tools they name | the statement is about documented pipelines; this is the narrowest set holding O1's failure |

### 3c. Deferred
| id | Question | Decided when | Until then, checks assume |
|---|---|---|---|
| Q2 | Determinism: declared inputs | the idempotence objective is proposed | not checked |
| Q3 | Which verbs converge; is `import` one | the same | not checked |
| Q4 | Which refusals are meant to be permanent | an O2 or O3 check reports a refusing state, or controllability is proposed | the two the RFCs state: protected cgroups, no pidfd |
| Q5 | Coverage: of which class | the owner names a class in the brief | none |

## 4. Menu entries not chosen
Idempotence and determinism: ingredient present (inventory F); next sign-off.
Controllability: ingredient present (inventory E, three refusing states, one [run]); Q4.
Coverage: no class stated; Q5.

## 5. Pointers
Prose and code disagree in 15 places: inventory C3, issues #A to #O.
Open failures with no issue: 9 under these objectives (inventory G), issues #P onward.
Strong statements: 15, of which 6 have no evidence and 1 is false for some inputs (inventory I),
issue #Z.
Concerns outside the menu: inventory H.
Earlier claims, not evidence: `models/relational/`, `docs/basis/`.

## 6. Acceptance record
| id | Answer | The owner's words | Date | Where said |
|---|---|---|---|---|

## 7. Amendment log
| # | Date | What changed | Why | Signed |
|---|---|---|---|---|
<!-- recut:end -->

## Measured

The re-cut's header and sections 1 to 5 come to **130 lines and 1,320 words** `[run]`, against
the budget of 150 and 1,500 and the original's 270 and 4,204. Counted with:

```
awk '/recut:begin/{f=1;next} /recut:end/{f=0} f' charter-example.md \
  | awk '/^## 6\. /{exit} {print}' | wc -w -l
```

## What the re-cut shows about the template

1. **It fits**, with three objectives, and the owner's load is four answers.
2. **"Protects" is empty three times.** Collet has no decision brief. Under the flow the short
   brief comes first; the charter cannot say what Safety protects without it. This is a
   gap: the charters answer "what should hold" before "for what".
3. **Two assumptions had to be invented for the example** (A1, A2). The Collet charter states
   none, although its Safety evidence depends on A1. The template's "Assumptions" heading
   surfaces that.
4. **The contested rule is strict.** D4 is contested on mild evidence. That costs the owner one
   line ("D4: b"), which is the intended price.
