# Step 1. Decision brief

**Purpose.** Record, in the owner's own words, why this is worth building, for which tasks, what
it will not do, and what evidence would cancel it.

No model decides what is worth building. This is the only step where that is decided, and it has
no formal content on purpose.

## Entry condition

One of:

- an idea for a new project or tool;
- a change to an existing project that adds or removes a verb or an entity and serves no task
  already in its brief;
- an existing project that is about to get its first charter and has no brief (short form).

## Inputs

- What the owner says: in conversation, in an issue, in earlier notes.
- For an existing project: its README, its issue tracker, and evidence of use (shell history,
  which commands the owner's scripts call). Not its command list.
- For "what exists already": the agent's own research, cited.

## Who writes, who checks, what the owner signs

| | |
|---|---|
| Writes | The owner. An agent may interview and type. Sections 1, 2, 3 and 5 are the owner's words: the agent writes them down as quotations and does not rephrase, extend or complete them. |
| Agent's own text | Section 4 only (what exists already), with citations and marks. |
| Checks | The agent checks form, not content: every task has a source; every cancel condition is something one could observe; no section names a verb, a command, a crate or an objective. |
| The owner signs | The whole brief: one dated line at the end. |

## Artifact: `docs/decision-brief.md`

Budget: **400 words** without section 4, which may add 200. One page.

```markdown
# Decision brief: <project>

Status: draft | signed <date> by <owner> | amended <date> (see log)

## 1. The problem                                   (owner's words)
Who has it, how often, and what they do about it today.
2 to 5 sentences.

## 2. Tasks to be served                            (owner's words)
At most 7. Each is one line: someone does X to get Y.
Each has a source: "I do this weekly", issue #N, "asked by <who>", "lost an hour on <date>".

| T  | Task | Source |
|----|------|--------|
| T1 | ...  | ...    |

## 3. Non-goals                                     (owner's words)
At least 2. What this will not do, even if asked later.

## 4. What exists already                           (agent's research, cited and marked)
For each alternative: what it does for T1..Tn, where it falls short, with a citation.
Then the cheapest step that would serve the tasks, as a heuristic, not a rule:
borrow it as shipped; generate its configuration; present its machine output; build our own.

## 5. What would cancel this                        (owner's words)
At least 1. Evidence that would stop the work or shrink it, stated so that one can see whether
it has happened. "Tool Z ships W." "After two weeks I still reach for the old way."

## 6. Effort before looking again                   (owner's words, optional)
"Two weeks of agent time, then I decide again."

Signed: <owner>, <date>. Where said: <link to the message, issue or commit>.

## Log
<date>  amended: T8 added (owner, <link>).
```

### What it must not contain

- Verbs, commands, flags, file formats, crate names, an architecture.
- Objectives, properties, axioms, a model, the name of a mathematical structure.
- A task the owner did not state. If the agent thinks one is missing, it asks; it does not add.
- A count of tasks "covered". Coverage of this list is not a theorem and is never checked as one.
- A statement that something is verified, complete or minimal.

### Rules for citations and marks

- Sections 1, 2, 3, 5: each item ends with where the owner said it (a link or "in session,
  <date>"). No `[run]`/`[read]` marks: these are wishes, not facts.
- Section 4: every claim about another tool carries `[run]`, `[read]` or `[doc]` with its source.
  "It cannot do X" without a mark is not accepted.

## The interview

The agent asks; the owner answers; the agent writes the answer down as given. Ask one question
at a time and stop when the owner has nothing to add. Never offer a drafted answer to approve.

1. What were you doing the last time you wished this existed?
2. Who else would use it? If nobody, say so.
3. What do you do today instead? What does that cost you, and how often?
4. Name the tasks. For each: what do you start with, and what do you want to end with?
5. Which of these would you give up first if it had to be smaller?
6. What should it never do, even if it would be easy to add?
7. What have you tried that almost works? Why is "almost" not enough?
8. What would make you stop: what could you learn, or what could someone else ship?
9. How will you know in a month that it was worth it?
10. How much effort are you willing to spend before you look at it again?

The agent may add questions that come from section 4's research ("tool Z does T1 and T3; is the
gap T2?"). It may not add tasks, non-goals or cancel conditions.

## Exit condition (observable)

- `docs/decision-brief.md` is committed.
- Its status line reads `signed <date> by <owner>` and the signing line links to where the owner
  said it.
- Tasks are numbered `T1..Tn`, each with a source.
- Section 5 has at least one condition.

## What good looks like

**Good, a cancel condition** (real, `tympan docs/spec/decisions.md:31-32`): "If about ten gallery
figures are not clearly better than D2 0.12 with the same kit at the end of the first milestone,
stop the renderer and keep only the kit and the checker." It names the evidence, the moment and
what is cut. It was then answered, with a date: "Answered 2026-12-23: continue (#30)."

**Good, a priority in the owner's words** (same file, lines 33-35): "refining a figure in small
steps, with each change checked and nothing else moving". One can tell whether it holds, and the
Tympan charter builds an objective on it. Also good, `tauten docs/OWNER-DECISIONS.md:28`: "Owner
asked for tauten to be the one tool through which every project's formal checks run, in a single
image". A purpose, attributed and dated.

**Bad** (real, the README of a project with no code): "a formally verified,
pure-Mealy interactive coding-agent harness ... `26/26` executable completeness basis". The
purpose is written by an agent in the vocabulary of a result, and the "26" are tasks the same
agent wrote and then counted.

**Bad** (real, `collet/docs/terminal-basis.md:50`, as the Collet charter reports it): "complete
across all 26 catalogue tasks". The catalogue header says 18 of 26 pass at one milestone while
the file marks all 26 passing and the test asserts 26 (the charter's P14). A task list that
moves to meet the tool is not a requirement.

## Failure modes already seen

| Failure | Evidence |
|---|---|
| An agent writes the task catalogue, then a checker that counts it, then reports the count as completeness | `tauten docs/basis/check_basis.py:191` (`!= (7, 4, 9)`); Collet charter section 5: the test "searches edges written by hand in TOML and runs no tool" |
| "Non-circular" is claimed for a list whose author also wrote the tools table and the checker | `tauten docs/rfcs/2026-12-31-first-principles-model-and-completeness-basis.md:41` ("a non-circular `TB01–TB20` basis") |
| The purpose is stated as mathematics | `tauten docs/model/the-model.md:1`: "First-Principles Mathematical Model of Tauten"; no sentence says who needs what |
| Work is scheduled before the owner has decided | tauten issues #273 to #290 and four milestones exist for three RFCs that are `draft`, "blocked_on: Owner acceptance" |
| A feature is judged "redundant" against an agent's task list and scheduled for removal | Tympan charter Q24: the RFC removes the plan and the source-writing of `arrange`, both shipped and offered in the README |

## The three kinds of project

| | |
|---|---|
| No code yet | The full brief. Nothing else starts before it is signed. Earlier documents written under the earlier skills (a "model", a "basis", RFCs) are not the brief; the agent may quote the owner from them, and otherwise treats them as claims. |
| Shipped code, with or without an extracted kernel | The short form: sections 1, 2, 3 and 5, about 200 words. Tasks come from use: what the owner actually runs, what the issues ask for. The command list is not a source of tasks. Section 4 may be one line: "it exists; see the inventory". |

## When this step is skipped

- A bug fix, a refactor, documentation, dependency upkeep.
- A new verb that serves a task already in the brief: the RFC cites the task (`T3`).

It is **not** skipped for a new verb that serves no listed task. Then the brief is amended first:
the owner adds the task, in their words, and the log records it. An agent that finds itself
justifying a verb by a task it has just invented has reached this case.

## The optional traceability table

What survives of the old "completeness basis". It is a convenience for the owner and proves
nothing about need.

| T | Command that was executed | On | Result |
|---|---|---|---|
| T1 | `reel locs --jsonl \| stride pick ... \| __collet_edit_loc` | collet 0.7.0 | opens nothing, exit 0 `[run]` |

Rules: one executed command per row; the result is what was seen; no expected column; no totals;
no test that compares a count.
