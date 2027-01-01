# The flow: six steps from "why build it" to a proved kernel and back

Each step has its own file with the full specification; this page is what an agent reads first.
Steps 1 and 2 have been exercised on three projects. One check has been run under the method
(Collet O1, 1 January 2027): 14 counterexamples, all replayed; its review proposed eleven changes.
Steps 4 to 6 have not been run.

[1 Decision brief](step-1-decision-brief.md) ·
[2 World charter](step-2-world-charter.md) ·
[3 Objective checks](step-3-objective-checks.md) ·
[4 RFCs for the verbs](step-4-rfcs.md) ·
[5 Build under tauten](step-5-build.md) ·
[6 Loop back](step-6-loop-back.md).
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
| 4 | RFCs for the verbs | Propose a new or changed verb with the evidence that it is needed and breaks no signed objective | a brief task or a counterexample needs a verb or a guard | the project's RFC with four added sections, and a fifth, Limits *(proposed, not yet decided by the owner: [#358](https://github.com/tauten-dev/tauten/issues/358))* | the RFC, which is also the signature on its world delta | the owner's acceptance is recorded by the owner's word, and the charter's log has the entry |
| 5 | Build under tauten | Implement accepted verbs so that decisions are pure, proved where the kernel is extracted, and every step 3 counterexample is a test on the binary | the RFC is accepted | code, tests, proofs; the counterexample ledger in the check report | nothing, unless a budget or a claim is weakened | each counterexample's test was seen to fail before the change and pass after; the gates pass |
| 6 | Loop back | Keep the charter true when evidence contradicts it | a check or a shipped verb contradicts the charter; a deferred choice comes due | an amendment, at most 20 lines | the amendment | the owner's answer is in the charter's log, or the proposal is closed as declined |

## Who does what

- **The owner** writes the purpose, the tasks, the non-goals and the cancel conditions; chooses
  objectives and parameters; accepts RFCs; decides removals.
- **A planning agent** interviews, takes inventories, drafts charters, RFCs and
  amendments, and reviews. It does not implement.
- **An implementing agent** writes checks, tests, code and proofs.
- **A second session**, with a model of another maker where it matters, reviews the charter before sign-off
  and each model against the charter and the code (`second-opinion`).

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
11. *(proposed, not yet decided by the owner: [#358](https://github.com/tauten-dev/tauten/issues/358))*
    Present a model, a proof or a solver's output to the owner as the thing to accept. The owner
    is shown the situation in the charter's words, and what each answer costs.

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

The owner reviews in batches. The two stops of step 2 and the rule for contested rows stand;
between stops the agent keeps working and writes its proposals down.

## What may be skipped

| Work | Steps | Why |
|---|---|---|
| A bug fix that restores documented behaviour | 5 only; the failing case becomes a test | nothing in the world changes |
| A refactor that keeps behaviour; dependency upkeep; documentation | 5 only | the same |
| A new verb, or a verb whose reads, writes or output change, serving a task already in the brief | 4, 5; step 3 again for each objective whose check names an entity or verb the RFC touches | the brief and the charter's choices stand; the RFC carries the world delta |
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
| Step 3 | models only; counterexamples go to the RFCs; replay is owed | tests on the binary first; a model where a test cannot enumerate; replay is required | the same |
| Step 4 | the first RFCs define the first verbs; each cites the brief tasks it serves | RFCs for changes only | the same; an RFC says which decisions, if any, move into a kernel crate |
| Step 5 | rings first (`rust-architecture`), then `cargo tauten init --write`; no ratchet | [`ADOPTING-2.0.md`](https://github.com/tauten-dev/tauten/blob/main/docs/ADOPTING-2.0.md); the shrink-only ratchet is allowed | decisions stay where they are; counterexample tests are still required; the strongest tier available is "property-tested"; moving a decision into a kernel is its own RFC |
| Step 6 | the same | the same | the same |

## Words for evidence

Ask two things of any evidence: **what is it about** (a model of the tool, or the shipped code)
and **how many cases** (one; many generated; all up to a size; all).

| Words to use | About | Cases | Produced at |
|---|---|---|---|
| none | — | — | any statement with nothing behind it |
| argued | — | — | prose reasoning |
| argued, checked for the worlds listed *(proposed, not yet decided by the owner: [#358](https://github.com/tauten-dev/tauten/issues/358))* | a list of worlds its author wrote | all listed | 2, 3 (a limit; a Lean or Alloy file over hand-written worlds) |
| example test | the code | one fixed case | 5 |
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
6. *(proposed, not yet decided by the owner: [#358](https://github.com/tauten-dev/tauten/issues/358))*
   A result over worlds the author listed shows that the argument has no slip. It does not show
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
