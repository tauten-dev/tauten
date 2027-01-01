# World inventory: <project>

Checked:        sketch: nothing checked | candidate: every row marked; ten rows sampled by the charter's writer; unprobed N
Read at:        <repo> <branch> <commit>, clean export, <date>
Binary used:    <name> <version> (<commit if known>) | none
Same as code?   yes | no: <what differs>
Ran:            <what was executed, or "nothing">
Not looked at:  <directories or documents excluded, and why>
Written by:     <agent and model>
Evidence only. Chooses nothing, proposes nothing.

<!-- Rules: inventory-rules.md. Delete the prompts and explanations once a section is filled. -->

## A. Entities

The kinds of thing the tool reads, writes or reasons about.

| id | Entity | Definition (one line) | Code type, `file:line` | Prose, `file:line` | In | Mark |
|----|--------|-----------------------|------------------------|--------------------|----|------|

"In" is `both`, `code only` or `prose only`. Prompts: where does state outlive one run? What has
an identity that can be reused (a pid, a path, a revision)? What is named in the prose and has
no type? Which boundary (process, file descriptor, trust, lifetime) decides who can see it?

## B. Outside actors

Who or what changes an entity without going through the tool.

| id | Actor | What it can change, and when | What the code does about it, `file:line` | Mark |
|---|---|---|---|---|

Prompts: the user by hand; another program of the same user; a second copy of the tool; a kill
or power loss between two steps; the network; a hostile input; the clock; a full disk; an
upgrade while something is running; a reused pid; escape sequences printed to the terminal.

**B2. Needs from the platform.** What the code relies on and does not own: a compiler, a filesystem, a
kernel interface, a terminal, a protocol, a file format, a library, another tool's output, and what the
product's own previous version wrote (a cache, a file, a state). "Probe" is the
command that fails if the need is not met, which failure it induced, and what happened; or `unprobed`.

| id | Need (one sentence that could be false) | Platform | Relied on at, `file:line` | Probe | Mark |
|---|---|---|---|---|---|

Prompts: what survives a crash, and in which order? What is reused, and when? What does the other side do
with input it does not know? What differs on another version? What does this version do with what the last one left?

## C. Verbs

**C1. As shipped.** Every operation a user can invoke, from the code.

| id | Verb (and modes) | Reads | Writes | Emits | Changes / observes / both | Exit statuses | Mark |
|---|---|---|---|---|---|---|---|

An observer that writes is marked as such (Collet's `†`).

**C2. In prose, not shipped; shipped, not in prose.** Two lists, each item with its source.

**C3. Where prose and code disagree.** Both sides, unresolved, each filed.

| id | Prose says, `file:line` | Code does, `file:line` | Reproduced? | Filed as |
|----|-------------------------|------------------------|-------------|----------|
| X1 | ... | ... | `[run]` command / `[read]` | #N |

**C4. Order of reads and writes.** One row per verb that writes, in the order in which it happens.
"By" is `name` or `handle`. Where the code does not establish whether a read is repeated before the
write, write `not established`.

| id | Verb | Reads, in order (what, by) | Repeated before the write? | Writes, in order (what, by) | Mark |
|---|---|---|---|---|---|

## D. Composition

Which verb's output is meant to go into which verb, or into a named outside tool, and where the
documents say so.

| id | Producer | Consumer | Documented at | Tried? | Mark |
|---|---|---|---|---|---|

"Tried?" is the executed pipeline and what happened, or `not run`.

## E. Refusing states

States in which the tool stops and will not go on: locks, gates, rejections, degraded modes.

| id | State | How it is reached | Way out the tool offers | Way out by hand | Issue, with state | Mark |
|---|---|---|---|---|---|---|

Prompts: state that has a writer and no reader, restorer or deleter; help text that sends the
user into the tool's own state directory.

## F. Converging verbs

Verbs meant to bring the world to a target and leave it there, and verbs that claim an undo.
Prompt: a hook or trigger that does something one-way inside an operation that promises an undo.

| id | Verb | Claims (repeat is a no-op; output depends only on ...; undo is exact) | Where claimed | Mark |
|---|---|---|---|---|

## G. Evidence for each menu entry

<!-- One block per entry of the menu (objectives.md, section 3). Facts only: nothing is put forward
     here. The block below is an example; replace it. -->

#### Safety
Ingredient present: yes (N4, N12; A1, A3) | no
Failures in the history it would have caught:
  - #921 rollback deleted a pre-existing file. fixed in <commit>. [doc]
  - `theme apply` replaces a symlinked destination. open, not filed. [run] <command>, <version>
Evidence that exists:
  - proof for the kernel function `signal_decide`, assuming a pid with its start time names one
    process: lean/Collet/Proc.lean:249 [read]
  - example test: tests/pty_smoke.rs:430 [read, not run]

The evidence lines use the flow's "Words for evidence" and no others.

## H. Recurring concerns that fit no entry

| id | Concern | Where it shows in the history | Mark |
|---|---|---|---|

## I. Strong statements in the project's own documents

Every "never", "always", "any", "complete", "proved", "verified", "race-free", "crash-safe".

| id | Statement, quoted | Where | What backs it, with the words for evidence | Mark |
|---|---|---|---|---|

## J. Earlier verdicts, recorded as claims only

Results of earlier models, bases, audits and agent reports. Not used as evidence in A to I.

## K. Not confirmed

Everything marked `[doc]` or `[inferred]` that a later reader should check first, in one list.
