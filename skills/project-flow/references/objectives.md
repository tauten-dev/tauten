# World models and their objectives

> **Status: accepted by the owner on 2027-01-01.** Steps 1 and 2 of [the flow](flow.md) have
> been exercised on three projects. One check has been run under the method (Collet O1,
> 1 January 2027): 14 counterexamples, all replayed; its review proposed eleven changes. Steps 4
> to 6 have not been run. Only the owner accepts a change to this document. A rule marked
> "proposed, not yet decided by the owner" is not part of what was accepted.
>
> **Changes accepted by the owner on 2027-01-01** ([#358](https://github.com/tauten-dev/tauten/issues/358),
> question 0), in the words of the list the owner was shown:
>
> - "Limits" as a kind of objective: things the design can't give, found by showing two situations
>   the tool can't tell apart (section 4).
> - A rule for admitting any new formal tool (section 8).
> - Sharper wording for the closure objective (section 3).
> - An evidence word for results argued over hand-listed worlds ([the flow](flow.md#words-for-evidence)).
>
> The owner's words: "I accept all, thanks".

World-first modeling means writing down a project's world before designing its features:
what exists, who can change it, what the tool can do to it, and what must always be true.
Those statements are then checked. Where a tool ships, the first check is a test on it. A
model is for questions a test cannot enumerate: moves of outside actors in any order, and which
refusing states can be reached. Models here are mostly written for Alloy 6, a tool that searches
every case up to a chosen size for one that breaks a stated property. One check has been run under
the method (Collet O1, 1 January 2027): 14 counterexamples, all replayed; its review proposed
eleven changes. Steps 4 to 6 have not been run.

Nine models written this way turned out to certify themselves. Their assertions (the
properties to be checked) repeated their own premises, their hand-picked "mutants" (copies
with one deliberate fault, which a good check must catch) were not mutants, and their pass
counts therefore meant nothing. The [alloy-referee](https://github.com/tauten-dev/tauten/blob/main/tools/alloy-referee/README.md)
measures that problem in a given file. This document covers what comes before and around
the file: what to state, which objectives to choose, and what a result allows you to say.

## 1. What a world model states

Each project states five things in its own **world charter**, the document the owner signs
([step 2](step-2-world-charter.md)):

- **Entities:** the kinds of thing the tool reads, writes or reasons about.
- **Outside actors:** who or what can change an entity without going through the tool: the
  user by hand, another program, a crash, an attacker.
- **Verbs:** every operation a user can invoke. For each verb, record what it reads, what it
  writes, what it emits (its output), and whether it changes the world, observes it, or both.
- **Assumptions:** what the host is trusted to provide, such as an atomic rename. Each is named
  (`A1`, `A2`) and is carried by every claim that relies on it.
- **Objectives:** properties the verbs must have. Each comes with its *parameter*, the
  project-specific choice that makes the property precise (section 3).

Where code exists, take the verbs from the shipped code, not from the design prose. Do not
derive the goals from them: what the project is for comes from the decision brief
([step 1](step-1-decision-brief.md)).

Where prose and code differ, record both in the inventory and file an issue. A difference
reaches the charter only if it changes an objective's parameter.

## 2. What a model can and cannot decide

Given the world, a model can show, for the model and up to a size:

- whether a design contradicts itself;
- whether a guard (a condition that must hold before a verb proceeds) or a verb is missing
  for a stated objective;
- whether a verb is redundant or breaks an objective.

A model cannot decide:

- which entities belong to the world;
- which tasks matter to users;
- whether an objective is wanted at all.

Those three are the owner's decisions, and they are written down as such.

It follows that "completeness against a task list" is not an objective in the model. A task
list is a requirement the owner maintains. A table that traces tasks to verbs is useful, but
it proves nothing about need.

## 3. The menu of objectives

This is a menu to pick from for each project. It is not a basis that every project must
fill, and it is not a closed list. Each entry gives:

- the **statement**, in one sentence;
- the **ingredient** a project must have for the entry to apply;
- the **parameter** the owner must choose;
- the **form** in which it can be checked;
- the known **trap**, a way to pass the check without learning anything.

### Safety

- **Statement:** nothing bad happens, whatever the outside actors do.
- **Ingredient:** durable state (state that outlives one run of the tool) or an attacker.
- **Parameter:** which actors, and which bad outcomes.
- **Form:** the adversary (the modeled outside actor working against the tool) may take each
  of its steps, and a check shows that the bad outcome is unreachable.
- **Trap:** an adversary removed by a precondition has not been refused; it was never there.
  Require a witness run, an example trace found by the solver, that shows the attempt
  reaching the guard.

### Controllability

- **Statement:** from every state in which the tool refuses to proceed, shipped verbs lead
  out.
- **Ingredient:** refusing states, such as locks, gates and rejections.
- **Parameter:** who recovers, with what authority, and to which state; and which refusals
  are meant to be permanent.
- **Form:** in every non-clean state, apart from the refusals meant to be permanent, some
  recovery verb is enabled (allowed to run) and strictly reduces a finite measure, a count
  that cannot go down forever.
- **Trap:** this one concerns a model that lists the states as atoms and asks, for every state,
  for a path or a successor among them. A bounded solver searches only among states that fit its
  scope (the size limit of the search), so it reports failures that are not real. Use the
  enabled-and-decreasing form. The trap does not apply in this form to a temporal check, where
  the states are steps of a trace.

### Faithfulness

- **Statement:** every difference in managed state is visible through some observing verb.
- **Ingredient:** state that changes outside the tool.
- **Parameter:** what counts as a managed difference.
- **Form:** for any two worlds that differ in a managed aspect, some observer's output
  differs. Each observer's output is defined from what the verb really emits.
- **Trap:** a Boolean such as `canDetectDrift` is a confession, not an observation: the
  model's author has written the answer into the model.

### Closure

- **Statement:** what one verb emits, the verbs meant to consume it accept, and the composition
  has the effect stated for it.
- **Ingredient:** verbs that consume the output of other verbs.
- **Parameter:** which compositions (verbs used one after another) are intended.
- **Form:** every output of the producer is in the accepted input of the consumer. Between
  shipped verbs: run the real pipeline for each intended pairing. For a space of combinations
  too large to run (which views may stand in which cells): a small model lists the pairs, and
  each refused pair is replayed on the tool. Assert what arrived at the far end (the editor's
  arguments, the process, the index), never the exit status alone; include cancel and empty
  selection; run each composition again in the world it leaves.
- **Trap:** "every output feeds every consumer" is too strong. State the intended pairings. Every
  step exiting 0 is not acceptance.

### Idempotence and determinism

- **Statement:** repeating a converging verb changes nothing more (idempotence), and its
  result depends only on declared inputs (determinism).
- **Ingredient:** verbs meant to converge, that is, to bring the world to a target state and
  leave it there, such as apply or format.
- **Parameter:** which inputs count as declared.
- **Form:** prefer a property test on the shipped binary: a test that generates many inputs
  and checks the property on each.
- **Trap:** in a model where `apply` is written as "the world becomes the target",
  idempotence is true by definition, and checking it shows nothing.

### Coverage

- **Statement:** every object of a stated class can be produced or represented by the verbs.
- **Ingredient:** a class the tool claims to handle. For a diagram tool, this could be the
  diagrams built from the entity and relation kinds its world names.
- **Parameter:** the class.
- **Form:** a generator of the class up to a size, fed to the model or to the shipped binary.
- **Trap:** "any" without a class is not a statement.

### Minimality

- **Statement:** no verb's effect can be obtained from the other verbs.
- **Ingredient:** a proposal to add or remove a verb. Use this entry as a question at that
  moment, not as a standing law: some redundancy is a legitimate choice, made for
  convenience or for atomicity (one step that cannot be left half done). It never appears in a
  charter; an RFC that adds or removes a verb answers it *(proposed, not yet decided by the
  owner)*.
- **Parameter:** which verbs are compared, and what counts as the same effect.
- **Form:** to show that a verb is needed, name a property that every other verb preserves
  and this one does not.
- **Trap:** "no composition of the others reproduces it" is only ever checked up to a length.

### Two notes on the menu

**The pairing is a mnemonic.** Six of the entries pair up in a way that helps memory: safety
with controllability, faithfulness with closure, minimality with idempotence. That is not a
proof that the list is complete. Concerns outside it exist, for example what a half-finished
verb leaves behind after a crash. Control theory pairs observability (faithfulness here) with
controllability, which is a different pairing from the mnemonic above, and a sign that the
pairs are an aid and not structure.

**A project uses a few entries, not all of them.** No number is a target. An objective enters a
charter only with a named failure and a stake the owner has stated. The entries not chosen get
one line each, at most.

## 4. Shapes of a checkable property

The menu says what to want. This section says which form a statement takes so that it can be
checked. The "Search for" column is a reading pointer, not something to cite as evidence.

| Shape | Serves | Search for | Tool |
| --- | --- | --- | --- |
| **Invariant with the attacker's moves written out.** An invariant is a property that holds after every step. The attacker's steps are in the model, and each has a witness run showing the attempt reaches the guard. | Safety | Dolev-Yao attacker | Alloy for the moves possible in one state; [an executable world](../../objective-check/references/world-rules.md) for their orders; proof for kernel code |
| **Two-world property.** A statement that compares two worlds or two runs with each other, not about one alone. | Faithfulness, determinism, confidentiality (secrets do not show in outputs) | hyperproperties | A small static Alloy file (no steps); property tests that build both worlds |
| **Limit.** Two situations that look the same to the tool and that the statement needs treated differently; or a move of an outside actor that no verb can answer. It states something the design does *not* give. | Deciding whether an objective, or an option in a decision row, can be met by any tool; naming the evidence or the authority that is missing | indistinguishability; safety games | The pair or the move in prose first. Where the situations are too many to list: a small static Alloy file in which each world is a set of events and a `run Limit_<name>` finds the pair. Never a file in which the author lists the worlds and then shows that they look alike |
| **One-way measure.** A quantity that every verb moves in one direction only, such as a ratchet that only tightens or a trust rank that only drops. | Safety | order theory | Alloy; proof for kernel code |
| **Enabled and decreasing.** In every non-clean state, apart from the refusals meant to be permanent, a recovery verb is enabled and strictly reduces a finite measure. | Controllability | termination arguments; control theory | Alloy |
| **Round trip.** Doing then undoing restores the stated aspects; reading back what was written returns it; a preview reports what the action then does. | Two candidate objectives, not yet on the menu: "exact undo" and "preview agrees with action" | bidirectional transformations, lens laws | Property tests on the shipped binary |
| **Order independence.** Two steps applied in either order give the same result. | Determinism | rewriting theory, confluence | Alloy for small structural cases; property tests |
| **Repeat changes nothing.** Running a verb a second time leaves the world as the first run left it. | Idempotence | idempotence | Property tests on the shipped binary |
| **Producer within consumer.** Everything one verb can emit lies within what the consuming verb accepts. | Closure | set inclusion | Tests that run the real pipeline; for a space of combinations too large to run, a small model that lists the pairs, each refused pair replayed on the tool |
| **Recognizer agreement.** Input is fully recognized (checked against its format) before it is acted on, and two readers of one format accept the same inputs. | Safety, where a tool parses | language-theoretic security | Differential tests (the same input to both readers) and fuzzing (many generated inputs), not Alloy |
| **Abstraction map.** A function from implementation states to model states under which every implementation step is a model step. | Conformance of code to model | refinement | Property tests against a small reference model; proof for kernel code |

Some of the referee's own defects were of the recognizer kind: its splitter disagreed with
Alloy's parser.

Four rules apply to this table:

- A shape appears in a project's charter only as a concrete statement about that project's
  entities and verbs. Naming the field it comes from is not evidence and adds nothing to a
  claim.
- A shape joins the table the way an objective joins the menu (section 6): it has a checkable
  form and it caught a real defect.
- The fields themselves are not formalized. No library of lattices or algebras is built in
  Alloy or elsewhere; only a project's own statements are checked.
- A limit is a result about the worlds its author admitted and about nothing else. It is reported
  with the choices that carry it (which events exist, which comes first), and the reviewer changes
  one of them and reports what becomes of the result.

## 5. When an objective belongs in a project

Three conditions admit an objective to a signed charter:

1. The project has the ingredient.
2. A concrete failure the objective would catch can be named: a past bug, an issue, a
   suspected gap or a proposed change.
3. The owner has signed off its parameter.

Two more keep it there after its first check:

4. Removing some verb or guard makes its check fail. The removals are generated by the referee,
   or chosen by someone who did not write the check. A check whose core (the clauses its result
   depends on) restates it does not count.
5. Its counterexamples (the failing cases the tool finds) replay on the shipped
   implementation, where one exists.

An objective whose check has never failed under any removal is proposed to the owner for
removal ([step 6](step-6-loop-back.md)). An agent does not delete it.

An objective carries a **status**, so that "chosen" is not read as "checked":

| Status | Reached when |
| --- | --- |
| `proposed` | it is written in a charter |
| `parameter signed` | the owner has answered every decision it depends on |
| `check written` | the check exists |
| `measured` | the check was run and, for a model, refereed |
| `replayed` | every counterexample has a final replay status |
| `holding` | no counterexample is reproduced on the shipped tool, and the reviewer accepted the check ([step 3](step-3-objective-checks.md)) |
| `failing (#issue)` | a counterexample is reproduced and not yet fixed |
| `dropped` | the owner signed its removal |

Adding objectives has a cost. Each one is a model to keep in step with the verbs, and one
that nothing could violate passes trivially and then reads as evidence.

## 6. When a new kind of objective joins the menu

All four conditions must hold:

1. It is a property of the world and its verbs, with a stated parameter.
2. It has a checkable form.
3. It has a real defect behind it. A failure in a project's history that a check of this kind
   would have caught admits a *candidate*. A check of this kind that caught one *confirms* it.
4. It is not an instance of an existing entry.

## 7. Strong statements

A statement such as "X is closed" or "X can draw any diagram" may be made about a project
only with three things attached: the **parameter** it is relative to, the **bound** (the
largest size or number of cases examined), and the **evidence**, in the words of the flow
([words for evidence](flow.md#words-for-evidence)). Those words say what the evidence is about,
a model or the shipped code, and how many cases it covers. They are not rungs of one ladder.

A proof is about either of two things, and the claim names which:

- **the kernel function F, under assumptions A:** the small decision-making part of a project
  that is translated from its shipped Rust to Lean, a proof checker, and proved there;
- **a model M, tied to the code by differential tests:** a hand-written Lean model is proved, and
  the Rust is compared with it on many generated inputs. This is Collet's route.

The words "shipped", "proved" and "verified" are not used about unbuilt or bounded work.

## 8. Which tool for which claim

| Claim | Tool |
| --- | --- |
| Relational structure, small what-if questions, and the section 3 objectives whose stated form is a model check | Alloy, in a small file separate from any large temporal model (one that describes sequences of steps) |
| Protocols with interleavings (steps of several processes in any order), crashes and retries | An executable world under [the world rules](../../objective-check/references/world-rules.md). A model checker for temporal logic (TLA+ or a similar tool) remains an option that nobody here has used |
| Arithmetic, geometry, timing | Property tests, benchmarks, or proof over extracted code; not Alloy, whose integers are a few bits wide |
| Whether code conforms to the model | Tests generated from the model's counterexamples, and property tests against a small reference model |
| Whether to build something | A decision record by the owner |

A tool joins this table, and the toolchain image, only when all of these hold:

1. A signed objective, or an open decision row, has a question that the tools above were run on and
   could not answer. The run is linked.
2. It runs from a command line, without a graphical program, at a version pinned by digest in the
   image.
3. It has been seen to fail: it catches a planted fault picked by someone who did not write the
   check.
4. A second session that did not write the check can read its result, and replay it on the shipped
   tool where one exists.
5. What it adds to the things trusted is written in the project's trust page.

One tool is on trial at a time. A trial that ends without 1 to 4 is recorded in the issue of parked
ideas, with the event that would reopen it.

## 9. Who writes and who checks

- **The owner signs off the world:** entities, actors, verbs, assumptions, objectives and
  parameters.
- **The writer does not know the answer.** The agent that writes a check is given the
  signed-off world and the real tool's output formats. It is not told the expected result, and
  it is not given the known failures. Those are kept back as the test of the check.
- **Every Alloy file is measured** with the referee, through `alloy-capped`. The referee's
  flags are reported as measured. A change to a model after a referee run is recorded with its
  reason, like a change after a counterexample. The referee's allow file is changed only with
  the owner's word. Exit status 0 means no flag was found, not that the checks test something.
- **A different session reviews** the model against the prose and the code.

A counterexample is a result to report, not an obstacle to remove. If, after a failing run,
someone weakens an assert, adds a fact (a statement the model assumes to be true), restricts
the adversary or lowers a scope, that change is recorded as a finding with its reason and put
to the owner ([step 6](step-6-loop-back.md)).

An agent never does any of these on its own:

- mark a brief, a charter, a decision or an RFC accepted;
- change a signed line of a charter: a revision is proposed to the owner;
- close an issue as not planned;
- remove a feature or schedule its removal;
- write both a gate and its expected count.

*Proposed, not yet decided by the owner:* an owner may delegate merges, releases and the
acceptance of RFCs that change no entity, verb or objective. Never delegated: the brief, a
charter's sign-off or amendment, an objective's parameter, the removal of a shipped feature, and
an RFC that changes the world.

## 10. Order of work

The order of work is [the flow](flow.md): six steps, from a decision brief to a built and
checked verb and back. It replaces the list that stood here.

## 11. Pointers

- [The flow](flow.md): the six steps, who does what, and the words for evidence.
- [`tools/alloy-referee/README.md`](https://github.com/tauten-dev/tauten/blob/main/tools/alloy-referee/README.md):
  the referee, its limits, and running Alloy on a shared machine.
