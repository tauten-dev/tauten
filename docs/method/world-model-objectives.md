# World models and their objectives

> **Status: Draft.** This document will be revised after a pilot on two projects. Only the
> owner accepts it. Until then, treat it as the proposed method, not as settled policy.

World-first modeling means writing down a project's world before designing its features:
what exists, who can change it, what the tool can do to it, and what must always be true.
Those statements are then checked, mostly with Alloy 6, a tool that searches every case up
to a chosen size for one that breaks a stated property.

Nine models written this way turned out to certify themselves. Their assertions (the
properties to be checked) repeated their own premises, their hand-picked "mutants" (copies
with one deliberate fault, which a good check must catch) were not mutants, and their pass
counts therefore meant nothing. The [alloy-referee](../../tools/alloy-referee/README.md)
measures that problem in a given file. This document covers what comes before and around
the file: what to state, which objectives to choose, and what a result allows you to say.

## 1. What a world model states

Each project states four things in its own model document:

- **Entities:** the kinds of thing the tool reads, writes or reasons about.
- **Outside actors:** who or what can change an entity without going through the tool: the
  user by hand, another program, a crash, an attacker.
- **Verbs:** every operation a user can invoke. For each verb, record what it reads, what it
  writes, what it emits (its output), and whether it changes the world, observes it, or both.
- **Objectives:** properties the verbs must have. Each comes with its *parameter*, the
  project-specific choice that makes the property precise (section 3).

Where code exists, take the verbs from the shipped code, not from the design prose. Where
the two differ, record both.

## 2. What a model can and cannot decide

Given the world, a model can decide:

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
- **Trap:** "from every state there exists a path" asks the solver to find something for
  every state. A bounded solver searches only among states that fit its scope (the size
  limit of the search), so it reports failures that are not real. Use the
  enabled-and-decreasing form.

### Faithfulness

- **Statement:** every difference in managed state is visible through some observing verb.
- **Ingredient:** state that changes outside the tool.
- **Parameter:** what counts as a managed difference.
- **Form:** for any two worlds that differ in a managed aspect, some observer's output
  differs. Each observer's output is defined from what the verb really emits.
- **Trap:** a Boolean such as `canDetectDrift` is a confession, not an observation: the
  model's author has written the answer into the model.

### Closure

- **Statement:** what one verb emits, the verbs meant to consume it accept.
- **Ingredient:** verbs that consume the output of other verbs.
- **Parameter:** which compositions (verbs used one after another) are intended.
- **Form:** for each intended pairing, every output of the producer is in the accepted input
  of the consumer.
- **Trap:** "every output feeds every consumer" is too strong. State the intended pairings.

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
  convenience or for atomicity (one step that cannot be left half done).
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

**A project uses a few entries, not all of them.** It normally carries safety plus two or
three others.

## 4. Shapes of a checkable property

The menu says what to want. This section says which form a statement takes so that it can be
checked. The "Search for" column is a reading pointer, not something to cite as evidence.

| Shape | Serves | Search for | Tool |
| --- | --- | --- | --- |
| **Invariant with the attacker's moves written out.** An invariant is a property that holds after every step. The attacker's steps are in the model, and each has a witness run showing the attempt reaches the guard. | Safety | Dolev-Yao attacker | Alloy or TLA+; proof for kernel code |
| **Two-world property.** A statement that compares two worlds or two runs with each other, not about one alone. | Faithfulness, determinism, confidentiality (secrets do not show in outputs) | hyperproperties | A small static Alloy file (no steps); property tests that build both worlds |
| **One-way measure.** A quantity that every verb moves in one direction only, such as a ratchet that only tightens or a trust rank that only drops. | Safety | order theory | Alloy; proof for kernel code |
| **Enabled and decreasing.** In every non-clean state, apart from the refusals meant to be permanent, a recovery verb is enabled and strictly reduces a finite measure. | Controllability | termination arguments; control theory | Alloy |
| **Round trip.** Doing then undoing restores the stated aspects; reading back what was written returns it; a preview reports what the action then does. | Two candidate objectives, not yet on the menu: "exact undo" and "preview agrees with action" | bidirectional transformations, lens laws | Property tests on the shipped binary |
| **Order independence.** Two steps applied in either order give the same result. | Determinism | rewriting theory, confluence | Alloy for small structural cases; property tests |
| **Repeat changes nothing.** Running a verb a second time leaves the world as the first run left it. | Idempotence | idempotence | Property tests on the shipped binary |
| **Producer within consumer.** Everything one verb can emit lies within what the consuming verb accepts. | Closure | set inclusion | Tests that run the real pipeline |
| **Recognizer agreement.** Input is fully recognized (checked against its format) before it is acted on, and two readers of one format accept the same inputs. | Safety, where a tool parses | language-theoretic security | Differential tests (the same input to both readers) and fuzzing (many generated inputs), not Alloy |
| **Abstraction map.** A function from implementation states to model states under which every implementation step is a model step. | Conformance of code to model | refinement | Property tests against a small reference model; proof for kernel code |

Some of the referee's own defects were of the recognizer kind: its splitter disagreed with
Alloy's parser.

Three rules apply to this table:

- A shape appears in a project's charter only as a concrete statement about that project's
  entities and verbs. Naming the field it comes from is not evidence and adds nothing to a
  claim.
- A shape joins the table the way an objective joins the menu (section 6): it has a checkable
  form and it caught a real defect.
- The fields themselves are not formalized. No library of lattices or algebras is built in
  Alloy or elsewhere; only a project's own statements are checked.

## 5. When an objective belongs in a project

All five conditions must hold:

1. The project has the ingredient.
2. A concrete failure the objective would catch can be named: a past bug, an issue, a
   suspected gap or a proposed change.
3. Removing some verb or guard makes its check fail.
4. The owner has signed off its parameter.
5. Its counterexamples (the failing cases the tool finds) replay on the shipped
   implementation, where one exists.

An objective whose check has never failed under any removal is deleted.

Adding objectives has a cost. Each one is a model to keep in step with the verbs, and one
that nothing could violate passes trivially and then reads as evidence.

## 6. When a new kind of objective joins the menu

All four conditions must hold:

1. It is a property of the world and its verbs, with a stated parameter.
2. It has a checkable form.
3. It found a real defect in at least one project.
4. It is not an instance of an existing entry.

## 7. Strong statements

A statement such as "X is closed" or "X can draw any diagram" may be made about a project
only with three things attached: the **parameter** it is relative to, the **bound** (the
largest size or number of cases examined), and the **tier** of evidence.

| Tier | What it supports |
| --- | --- |
| Bounded model check | the property holds in the model for every case up to a size |
| Property test on the shipped binary | the real code agrees on the generated cases |
| Proof | the property holds for all cases; in tauten this exists for extracted kernel code only |

Extracted kernel code is the small decision-making part of tauten that is translated from
Rust to Lean, a proof checker, and proved there.

The words "shipped", "proved" and "verified" are not used about unbuilt or bounded work.

## 8. Which tool for which claim

| Claim | Tool |
| --- | --- |
| Relational structure, small what-if questions, and the section 3 objectives whose stated form is a model check | Alloy, in a small file separate from any large temporal model (one that describes sequences of steps) |
| Protocols with interleavings (steps of several processes in any order), crashes and retries beyond about ten steps | TLA+ or a similar tool |
| Arithmetic, geometry, timing | Property tests, benchmarks, or proof over extracted code; not Alloy, whose integers are a few bits wide |
| Whether code conforms to the model | Tests generated from the model's counterexamples, and property tests against a small reference model |
| Whether to build something | A decision record by the owner |

## 9. Who writes and who checks

- **The owner signs off the world:** entities, verbs, objectives and parameters.
- **The writer does not know the answer.** The agent that writes a check is given the
  signed-off world and the real tool's output formats. It is not told the expected result.
- **Every Alloy file is measured** with the referee, through `alloy-capped`. The referee's
  flags are reported as measured.
- **A different session reviews** the model against the prose and the code.

A counterexample is a result to report, not an obstacle to remove. If, after a failing run,
someone weakens an assert, adds a fact (a statement the model assumes to be true), restricts
the adversary or lowers a scope, that change is recorded as a finding with its reason.

An agent never does any of these on its own:

- mark an RFC accepted;
- close an issue as not planned;
- remove a feature or schedule its removal;
- write both a gate and its expected count.

## 10. Order of work

1. **Inventory:** entities, actors, verbs from code, refusing states and compositions, with
   citations.
2. **World charter:** the world, written down and signed off by the owner.
3. **Objective checks.**
4. **Replay:** each counterexample is replayed on the shipped implementation.
5. **Follow-up:** each confirmed gap becomes an issue or a correction to the model.
6. **RFCs** for new or changed verbs, with the model run attached as evidence.

## 11. Pointers

- [`tools/alloy-referee/README.md`](../../tools/alloy-referee/README.md): the referee, its
  limits, and running Alloy on a shared machine.
