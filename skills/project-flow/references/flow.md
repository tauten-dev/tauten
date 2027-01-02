# The flow: six steps from "why build it" to a proved kernel and back

## The card

Two minutes. The rest of this page, and every page it links, only elaborates this.

**Ask three questions at every step.**

1. **What could prove this wrong?** A *model* (a small formal description that a tool searches for a case that
   breaks it), the *platform* (what we rely on and do not own: try it), a *real program* written against the
   design, or the *shipped binary*. Use the one that could say no.
2. **What is the cheapest cheat that would pass it?** "Always refuse", for example. If it passes, the statement is wrong.
3. **What checked it?** Nothing, or not everything: it is a *sketch*, good for judging direction. All that its
   step asks for: it is a *candidate*, and only a candidate can be accepted.

| Step | The owner | The agent | What comes out |
|---|---|---|---|
| 1 Why | says why, for which tasks, and what would cancel it; signs | asks, and writes it in the owner's words | the *brief*, a page |
| 2 What must hold | chooses the few properties that must hold (*objectives*); signs | lists what exists and who can interfere; proposes | the *charter* |
| 3 Try to break it | nothing, unless a result questions the charter | looks for a case that breaks an objective; replays it on the binary, if there is one; has a stranger attack the model | such cases, or "none found up to this size" |
| 4 Design | judges the sketch; accepts the candidate | designs a command or a change, and takes it through the gates below | an accepted design |
| 5 Build | is asked before a promise or a check is weakened | builds it; every breaking case becomes a test | code, tests, proofs |
| 6 Loop back | answers each proposed change to the charter | proposes one when evidence contradicts the charter | a changed charter, or a no |

**The seven gates of step 4**

1. Try out everything the design relies on and does not own.
2. Check the design's own statements in a tool; then ask the objectives of it, while whoever can interfere does so.
3. Write the thinnest real program, with a path for every command.
4. Follow one item through every part, and look for the place where its meaning changes.
5. Try the cheapest cheats on every statement.
6. Mark every statement with what checked it, and run every example.
7. Have someone who did not write it attack it.

**The least that is owed.** Before any merge that guards something, someone other than the author breaks it and sees a check fail.
- A bug fix: a test that failed before and passes after, a search for the same fault elsewhere, and which check missed it.
- A new command: steps 4 and 5, with the gates that apply to it, and step 3 again for the objectives it touches.
- A small new tool: all six steps, each kept small, with the cheats and the riskiest trials first.
- A design of several parts: all seven gates on the whole; when a finding breaks it, the steps in [Repair](repair.md).

Step 4's gates have been run once, on one design, and steps 5 and 6 have not yet been run under these rules; what proves too heavy for a small tool is cut after the first small rehearsal, not defended.

## About this page

Each step has its own file with the full specification.
Steps 1 and 2 have been exercised on three projects. One check has been run under the method
(Collet O1, 1 January 2027): 14 counterexamples, all replayed; its review proposed eleven changes.
Designs drafted on that day showed what step 4 lacked; the rules that
answer it ([the four grounds](#the-four-grounds), [why](https://github.com/tauten-dev/tauten/blob/v3/docs/method/2027-01-01-four-grounds.md))
are new.

[1 Decision brief](step-1-decision-brief.md) ·
[2 World charter](step-2-world-charter.md) ·
[3 Objective checks](step-3-objective-checks.md) ·
[4 RFCs for the verbs](step-4-rfcs.md) ·
[5 Build under tauten](step-5-build.md) ·
[6 Loop back](step-6-loop-back.md).
When a review or a check breaks a design: [Repair](repair.md).
The menu of objectives and the shapes of a checkable property are in
[objectives.md](objectives.md).

Formal work used to start at step 5. Steps 2, 3 and 4 now carry it too, and what "it holds"
means differs at each. The [words for evidence](#words-for-evidence) keep them apart.

## The steps

| # | Step | Purpose | Enter when | Artifact | The owner signs | Leave when |
|---|---|---|---|---|---|---|
| 1 | Decision brief | Record, in the owner's words, why this is worth building and what would cancel it | there is an idea for a project, a tool, or a change that adds or removes a verb or an entity and serves no task already in the brief | `decision-brief.md`, at most 400 words (plus 200 on what exists already) | the whole brief | the file is committed with the owner's dated line, and its tasks are numbered |
| 2 | World charter | Fix what the world is and which few properties matter, with the choice that makes each precise | the brief is signed. Shipped code: the inventory is committed first | `world-inventory.md` (not signed) and `world-charter.md`, at most 1,500 words | each decision in the charter's decision table | every decision asked now has the owner's own answer in the acceptance record |
| 3 | Objective checks | Try to break one signed objective and hand over the counterexamples | the objective's parameter is signed | one small model or test per objective, and a check report of at most 60 lines | nothing, unless a result asks for a charter change (then step 6) | the report exists with its raw outputs, every counterexample has a replay status, and every reproduced one an issue |
| 4 | RFCs for the verbs | Propose a new or changed verb with the evidence that it is needed and breaks no signed objective | a brief task or a counterexample needs a verb or a guard | the project's RFC with five added sections and its evidence, or an [architecture](step-4-rfcs.md#an-architecture) that RFCs will be cut from; first a sketch, then a [candidate](step-4-candidate.md) | the RFC, once it is a candidate; this is also the signature on its world delta | the owner's acceptance is recorded by the owner's word, and the charter's log has the entry |
| 5 | Build under tauten | Implement accepted verbs so that decisions are pure, proved where the kernel is extracted, and every step 3 counterexample is a test on the binary | the RFC is accepted | code, tests, proofs; the counterexample ledger in the check report | nothing, unless a budget or a claim is weakened | each counterexample's test was seen to fail before the change and pass after; the wired program agrees with its decisions and a planted wiring fault was caught; the gates pass |
| 6 | Loop back | Keep the charter true when evidence contradicts it | a check or a shipped verb contradicts the charter; a deferred choice comes due | an amendment, at most 20 lines | the amendment | the owner's answer is in the charter's log, or the proposal is closed as declined |

## The four grounds

Sort every claim a step produces by the thing that can refute it: an objective, an assumption, an
assert of a model, a law of a design, a sentence in a README that promises something. Ask "could this
kind of check have said no?", because a check on the wrong ground passes whatever is true.

| Ground | Refutes claims about | By |
|---|---|---|
| 1 **the model** | the logic of the world, and of a design's own definitions | Alloy through the referee; a proof checker where the word "proved" is used |
| 2 **the platform** | anything the product relies on and does not own: a compiler, a filesystem, a kernel interface, a terminal, a protocol, a file format, a library, another tool's output, and what the product's own previous version wrote | a [probe](step-4-candidate.md#1-probes) |
| 3 **the program** | whether the designed interfaces can carry what the product must do | a [walking skeleton](step-4-candidate.md#3-the-walking-skeleton) |
| 4 **the shipped binary** | what the built product does | [replay](step-3-objective-checks.md), and tests on the binary |

A claim that needs two grounds is split into two claims. A claim with no ground is labelled `argued`
and counted. It is not forbidden, but no unconditional promise may rest on it
([evidence rows](#evidence-rows)).

**The owner's intent is outside the four.** A misunderstanding, built perfectly, survives all of them.
Only the owner can refute it. So before a charter is signed, the owner is shown for each objective one
concrete outcome that it accepts and one near miss that it must refuse, and judges both
([step 2](step-2-world-charter.md#2e-sign-off)).

| Step | Grounds it uses |
|---|---|
| 1 Decision brief | none: nothing refutes what the owner wants |
| 2 World charter | 2 begins: each assumption has a probe or reads `unprobed`. Each objective has its cheapest cheat |
| 3 Objective checks | 1 and 4; what the model cannot say is sent to 2, 3 or 4 |
| 4 RFCs for the verbs | 1, 2 and 3, before the owner accepts |
| 5 Build | 4; the probes and the skeleton's paths go on running with the gate |
| 6 Loop back | every escaped fault is sorted by the ground that should have caught it |

### What the grounds do not catch

- an objective that is the wrong one, where the owner's judgement missed it too;
- a platform behaviour that nobody wrote down and the skeleton never touched;
- rare timing, and a real loss of power;
- a cheat nobody imagined, or any blind spot that every seat shares;
- a verb missing from the charter;
- scale beyond what the skeleton ran;
- faults of the checkers themselves.

Do not present a design that passed every gate as free of these.

## The cheapest cheat

Beside every statement that will act as a gate (an objective, an assert, a law or specification, a
test), write the laziest or most dishonest thing that satisfies it as worded. Then show that the
statement rejects it. "It holds" never asks whether something else would satisfy it too.

1. **Try the whole list, and record each outcome.** The list is fixed, so that nobody picks the easy one:

   | Cheat | Outcome | Witness kept |
   |---|---|---|
   | does nothing | rejected, or gets through | the failing run, or the implementation that survived |
   | always refuses | | |
   | always accepts | | |
   | always fails: ends in an error, or never answers, on every input | | |
   | returns its input | | |
   | answers the published examples only | | |
   | at least one that the reviewer adds | | |

   A cheat that the statement's form cannot express is written so, with the reason.
   "Always fails" is not "always refuses": a refusal is an answer. "Every total that is printed is right" is
   satisfied by a program that crashes before it prints.
2. **Show each rejection on the statement's own ground:** a counterexample with the cheat in place of the
   mechanism, a failing test, a run. At step 2 nothing can be run yet: quote the words of the statement
   that reject the cheat, and step 3 runs it.
3. **Show one input on which the intended mechanism passes and the cheat fails.** Otherwise a broken
   baseline, which fails on everything, stands in for the rejection.
4. **A cheat that gets through condemns the statement**, and it is rewritten before anything relies on it.
   Where the missing half has another shape ("never accepts a bad one" is satisfied by refusing
   everything), it is a second statement. The two cite each other by id, they are **tested together**, the
   cheat must be rejected by one of them, and neither is relied on without the other.
   A statement that no cheat on the list fails is not a goal by itself. Say which statement beside it is.
5. **A cheat that is rejected earns nothing more.** It shows that the statement excludes this cheat, not
   that the check is sensitive. Rule 7 below stands.
6. **Replay the failure that motivated the statement** against it, as a case of its own. An objective can
   exclude, in how it is made executable, the very fault it was written for.

### Every line of a list

A probe and a cheat have to be seen to fail. So does **each line** of a list that a gate reads: an
allow-list, a table of rules, a set of conditions, a configuration. The list as a whole can work while a line
in it does nothing, and a reader takes that line for a guard.

Flip each line alone (remove it, or turn its answer round), ask the gate, and record one of:

| Record | Means |
|---|---|
| tried | the verdict that the line is about changes, on a recorded case. A changed checksum, a changed count of diagnostics or a list that no longer parses earns nothing |
| shadowed by <lines> | alone it changes nothing; **with the lines named already flipped**, flipping it changes the verdict. The case that shows it is kept |
| untried | neither. Add a case that needs the line, or delete it; until then it is not evidence |

"Flipping them together changes an answer" is not enough for `shadowed`. Let line A be read by nobody, and
line B be the only one that allows a case:

| Flipped | nothing | A | B | A and B |
|---|---|---|---|---|
| Answer | allow | allow | refuse | refuse |

Flipping both changes the answer, and A did none of it: with B flipped, A changes nothing. A is `untried`.

A script does the flipping and runs with the gate. It asks the gate's own check, and not a command that starts
the script again. The page that shows the list prints the three counts.

## What a document says about itself

The first line under the title of every document handed to the owner is one of:

```
Checked: sketch: nothing checked
Checked: candidate: <the gates it has passed>; argued N, unprobed N, unchecked N, open N
```

With some gates passed and others not, it is still a sketch: `sketch: only <gates> checked; missing
<gates>`. The line stands beside the document's own `Status`, which records what the owner decided.

- **The owner may read a sketch at any time**, to judge direction. Show it early. What the owner says
  about a sketch is direction, and is never recorded as acceptance.
- **Only a candidate can be accepted or signed.** If the owner accepts a sketch, say that it is one,
  and what is unchecked, before recording anything.
- **A sketch does not use** the words theorem, proved, verified or guarantees, outside quotations.
- **In a candidate every statement carries what checked it:** in a brief its source, in a charter its
  inventory id or `argued`, in a design [the marks of step 4](step-4-candidate.md#5-marks-snippets-and-examples).
- An edit to a checked statement voids its gate. Run the gate again, or take it off the line.
- Name the gates that ran. The four numbers count what is missing; passes are not counted.

### Evidence rows

Each claim that a document relies on has one row, in the document or in a table it links:

| Claim | Depends on | Result | For revision |
|---|---|---|---|
| its id | the ids of the claims, assumptions and definitions under it | what checked it, in the [words for evidence](#words-for-evidence), with the run; or `argued`, `unprobed`, `unchecked`, `open`, `refuted` | the commit or hash of the definitions, files and version the run was on |

Where a template already has a table for a kind of claim (the charter's assumptions, a report's passes),
its rows are these rows; do not write them twice.

- A result whose definition changed after the run is **stale**, and counts as `unchecked` until it is run
  again. `unchecked` is a claim that something could check and nothing has.
- **A promise is no stronger than what it depends on.** One that rests on a claim that is `unprobed`,
  `unchecked`, `argued`, `open`, stale or refuted is either written as conditional on that claim, by id ("if A7
  holds, ..."), or taken out of the candidate's scope. A candidate states no unconditional promise over
  missing evidence. Otherwise an author gets a respectable candidate by carefully listing what was never
  established.
- **The line is derived from the rows.** Until a tool does it
  ([#414](https://github.com/tauten-dev/tauten/issues/414)) the line is written by hand, and the
  [attack](step-4-candidate.md#6-attack) checks it against them.

### Reported, or rerun

**Every report to the owner separates what was verified from what was reported.** A result that the coordinator
did not run again is named so: "reported by the author, not rerun". Written without that, somebody's claim
reaches the owner as a fact.

"Rerun" comes with its evidence: the id of the claim, the revision, the command, the inputs, the bound and the
outcome. If the scope was smaller than the author's, or the outcome was different, the report says so. A rerun
that failed is reported too.

### When a document is a candidate

| Document | Is a candidate when |
|---|---|
| Decision brief | its form is checked (step 1). Nobody attacks it: its content is the owner's |
| Charter, at the world stop | section 1 is drafted, the inventory (if any) is sampled, and a second session was asked what is missing |
| Charter, at the sign-off | every objective has the outcome of each cheat, and an accepted outcome and a near miss for the owner to judge; every assumption has a probe or `unprobed`; the review of step 2d is settled |
| Design, architecture or RFC | the [gates of step 4](step-4-candidate.md#the-gates) are passed, and every promise is no stronger than its evidence rows |
| Amendment | its evidence was run or cited, and a second session checked the narrowing list |
| Inventory, check report | not signed; the line says what was sampled, run, replayed and reviewed |

## Who does what

- **The owner** writes the purpose, the tasks, the non-goals and the cancel conditions; chooses
  objectives and parameters; accepts RFCs; decides removals.
- **A planning agent** interviews, takes inventories, drafts charters, RFCs and
  amendments, and reviews. It does not implement.
- **An implementing agent** writes checks, probes, the skeleton, tests, code and proofs.
- **The coordinator** hands out the work, merges what others wrote and reports to the owner.
- **Every agent** keeps its temporary files in a folder of its own. Two agents that shared one file name in a
  common folder put one pull request's description on another.
- **A second session**, with a model of another maker where it matters, reviews the charter before sign-off
  and each model against the charter and the code, and attacks a design before it is a candidate
  (`second-opinion`).

## What an agent never does

1. Write the purpose of a project, or a task "the user needs", without the owner's words for it.
2. Mark a brief, a charter, a decision or an RFC accepted. It records the owner's words, with
   where they were said.
3. Treat "accepted as proposed" as an answer to a decision that has evidence against it.
4. Change a signed line of a charter. It proposes an amendment.
5. Weaken an assert, add a fact, restrict an actor or lower a scope after a failing run without
   recording it as a finding and putting it to the owner.
6. Write a check and the result it is expected to give, or a gate and its expected count.
7. Pick the faults that show its own check can fail.
8. Remove a shipped feature, schedule its removal, or close an issue as not planned.
9. Run Alloy other than through `alloy-capped`, with output on disk, at most two processes.
10. Use "proved", "verified" or "shipped" about something unbuilt or bounded.
11. Present a model, a proof or a solver's output to the owner as the thing to accept. The owner
    is shown the situation in the charter's words, and what each answer costs.
12. Hand over a document without its `Checked` line, or call a sketch a candidate.
13. Fill in a section that has no run behind it. Empty is counted; filled-in is believed.

## Questions to the owner

This rule applies to every step. **Questions live in documents and carry a recommendation.** An
agent does not stop work to ask the owner in conversation what it can write down.

- **Where.** Every question is written where the owner will review it: an open question of the
  brief, a row of the charter's decisions, the "open questions" section of an RFC, or an issue
  labelled for the owner.
- **With what.** Its options, a proposed answer, the reason for it, and the strongest evidence
  against it.
- **Meanwhile.** Work that does not depend on the answer continues. Work that depends on it
  continues on the proposed answer only where it can be undone, and is marked `provisional` on
  that row.
- **What waits.** Anything that cannot be undone waits for the owner's answer: a release, a
  removal, a closure as not planned, accepting an RFC, publishing outside the repository.
- **A proposal is never recorded as an answer.** An acceptance record is filled only from the
  owner's words.

### Decisions taken for the owner

When the owner has said not to wait, a decision that is theirs is taken on the evidence, and work goes on from
it. Each is entered in **one table for the project**:

| Decision, `provisional` | The owner's words, where they were said, and what they cover | Evidence | Work that rests on it | What would reverse it, and how it is undone |
|---|---|---|---|---|

- **The words must cover this decision.** "Do not wait", said about one batch of work, is not reused for another.
- The table is what the owner reviews in a batch. A decision that is not in it was taken behind their back.
- It **never** holds a release, a tag, a signature on a charter, or anything that a security policy reserves,
  nothing under "What waits" above, and nothing for which a step says that the owner is asked first
  ([step 5](step-5-build.md#who-writes-who-checks-what-the-owner-signs), for example). "Do not wait" does not
  cover these.
- A row is not the owner's answer. It becomes one when they rule on it, in their words.

### The owner's words in public text

An owner's sentence can carry personal detail that the decision does not need.

- **In a public repository a decision is paraphrased, with its date.** The owner's sentences are not copied in.
  Wherever a page of this flow asks for the owner's words in an acceptance record, a log, a table or a commit,
  a public repository gets the paraphrase, and the words stay in a private document. For example: "3 March: the
  owner chose to keep the old file format for one more release."
- **The brief is different**: it is the owner's own text. They read it as it will be published before they sign it.
- **A quotation is found in its source first.** Where words are given as the owner's, in a private document or in
  a table of decisions, whoever writes them finds the sentence where it was said. A quotation that nobody can find
  is a fault: take it out, and ask again for the decision that rested on it.

### Review in batches

The owner reviews in batches. The two stops of step 2 and the rule for contested rows stand;
between stops the agent keeps working and writes its proposals down.

## What may be skipped

| Work | Steps | Why |
|---|---|---|
| A bug fix that restores documented behaviour | 5 only; the failing case becomes a test, and the fix says [which ground missed it](step-6-loop-back.md#sort-every-escaped-fault) | nothing in the world changes |
| A refactor that keeps behaviour; dependency upkeep; documentation | 5 only | the same |
| A new verb, or a verb whose reads, writes or output change, serving a task already in the brief | 4, 5; step 3 again for [the objectives it touches](step-4-candidate.md#which-objectives-to-ask) | the brief and the charter's choices stand; the RFC carries the world delta |
| A new verb that serves no task in the brief | 1 (an amendment to the brief), then 4, 5 | what is worth building is decided at step 1 only |
| A new entity or outside actor that comes with a verb serving a listed task | 4, 5; step 3 again as above | the RFC's world delta carries it, and the owner signs the RFC |
| A new objective, a changed parameter, or a changed assumption | 6 (amendment), then 3, 4, 5 | these are the signed choices |
| A new project or tool | all six | |
| An existing project with no charter | 1 in its short form, then 2 with an inventory | |

A small change does not need a charter revision. The test: does the change alter a decision, an
objective or an assumption of the charter? If not, there is no step 2 or 6. A changed row of the
charter's world summary is carried by the RFC and logged in the charter after acceptance.

## Three kinds of project

| | No code yet | Shipped code, kernel extracted to Lean | Shipped code, no extracted kernel |
|---|---|---|---|
| Step 1 | full brief | short brief: tasks taken from use (history, issues), not from the command list | the same |
| Step 2 | no inventory of code (an inventory of the design documents may exist); verbs are **intended**; every claim's tier is `none` | inventory first; verbs from the code | the same |
| Step 3 | models only, on the charter until a design exists and then on [its definitions](step-4-candidate.md#2-the-model-is-of-the-design); counterexamples go to the RFCs; replay is owed | tests on the binary first; a model where a test cannot enumerate; replay is required | the same |
| Step 4 | the first RFCs define the first verbs; each cites the brief tasks it serves; the skeleton is a new program | RFCs for changes only; the shipped program is the skeleton | the same; an RFC says which decisions, if any, move into a kernel crate |
| Step 5 | the skeleton is the first commit; rings (`rust-architecture`), then `cargo tauten init --write`; no ratchet | [`ADOPTING-2.0.md`](https://github.com/tauten-dev/tauten/blob/main/docs/ADOPTING-2.0.md); the shrink-only ratchet is allowed | decisions stay where they are; counterexample tests are still required; the strongest tier available is "property-tested"; moving a decision into a kernel is its own RFC |
| Step 6 | the same | the same | the same |

## Words for evidence

Ask two things of any evidence: **what is it about** (a model of the tool, or the shipped code)
and **how many cases** (one; many generated; all up to a size; all).

| Words to use | About | Cases | Produced at |
|---|---|---|---|
| none | — | — | any statement with nothing behind it |
| argued | — | — | prose reasoning; counted in the `Checked` line |
| unchecked | anything a check could reach and none has; or a result that is stale | — | any |
| unprobed | an assumption about a platform | — | 2, 4 (no probe yet, or none possible, or the probe was `inconclusive`) |
| probed on <platform, version> | the platform, not our code | the cases the probe runs | 2, 4, 5 |
| argued, checked for the worlds listed | a list of worlds its author wrote | all listed | 2, 3 (a limit; a Lean or Alloy file over hand-written worlds) |
| example test | the code | one fixed case | 5 |
| planted | the check, not the code | one faulty implementation, chosen by the reviewer | 5; never counted with regressions |
| model-checked to size N | a model | all, up to N | 3 |
| replayed | the code | one case, found by the model | 3, 5 |
| property-tested (generator G, K cases) | the code | many generated | 3, 5 |
| checked by the compiler | the code | all, for what the type or the MIR check says | 5 (`cargo tauten check`) |
| proved for the model M, tied to the code by differential tests | a hand-written Lean model, plus tests | all for the model; many for the code | 5 (Collet's route) |
| proved for the kernel function F under assumptions A | code translated from the shipped Rust | all | 5 |

Rules:

1. These are not rungs of one ladder. "Model-checked to size 6" says nothing about the code
   until a case is replayed; "property-tested" says nothing beyond the cases generated.
2. "Proved" is never written without its object: the function, and the assumptions.
3. A proof about the kernel says nothing about the code that calls it. Write "decision proved;
   wiring tested by T", or "wiring not tested".
4. "Verified", "complete", "closed" and "sound" are not used about a project without the
   parameter, the bound and the words above.
5. A count of passing checks is never evidence. A counterexample is.
6. A result over worlds the author listed shows that the argument has no slip. It does not show
   that those are the worlds: that is the claim, and it is what the reviewer examines. The number
   of checkers, kernels or theorems is never given as its strength.

## Marks for statements of fact

Every factual row in an inventory, a charter or a check report carries one mark:

| Mark | Meaning | Must come with |
|---|---|---|
| `[run]` | I executed it and saw this | the exact command and the version or commit it ran on |
| `[read]` | I read it in the code | `file:line` at a named commit |
| `[doc]` | a document says so; I did not check the code | `file:line`, or issue or pull-request number |
| `[inferred]` | my conclusion from the above | what it was inferred from |

An unmarked statement of fact is treated as `[inferred]` by the reviewer and sent back. "A test
exists" is `[read]`; "the test passes" is `[run]` or it is not said.

## Where things live in a project

A project that follows the flow says so in its `AGENTS.md`. It needs no copy of the skills:

```
This project follows the tauten flow (tauten <tag>, skills/project-flow).
Brief:     docs/decision-brief.md        signed 2027-01-03
Inventory: docs/world-inventory.md       at <commit>
Charter:   docs/world-charter.md         signed v2, 2027-01-09
Checks:    docs/checks/                  models in models/objectives/
```

**Adopting the flow in a repository.** Add these lines to its `AGENTS.md`: the `project-flow` skill
looks for them. Then reconcile any rule there that the flow's documents would break, for example one
about which artefacts may stay in the tree, by a change the owner reviews. An agent does not leave the
two in contradiction silently, and does not edit such a rule on its own authority without saying so
in the pull request.

Projects that call each other also share one seam ledger, kept in one of their repositories:
see [step 2](step-2-world-charter.md#sibling-projects).

## About the examples

The step files quote real material, good and bad. Citations of tauten are to commit `53a4949`,
before the texts they criticise were corrected. "The three charters" are those of Collet, Tympan
and Gripsack, accepted on 2027-01-01; "the inventories" are the surveys they were written from.
"The earlier skills" are the two that this flow replaces.
