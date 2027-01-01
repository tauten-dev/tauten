---
rfc: "2027-01-01-closed-models-and-decisions-in-the-proofs-gate"
title: "The proofs gate: a world may not refuse for the code, and a decision shows both outcomes"
status: draft
implementation: not-started
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/372"
milestone: "1 · Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
  - "https://github.com/tauten-dev/tauten/pull/351"
---

# RFC: The proofs gate: a world may not refuse for the code, and a decision shows both outcomes

## Summary

Two holes in `cargo tauten proofs` are closed, [#372](https://github.com/tauten-dev/tauten/issues/372)
and [#373](https://github.com/tauten-dev/tauten/issues/373). Words used below:

- A **kernel function** is a Rust function that a product translates to Lean. A **claim** is the
  entry of the product's audit that names one function and its theorems.
- A **machine** is the step of a product's Rust as `TautenMachine` runs it. A **world** is the Lean
  text, written by hand, that says what the disk, a crash and other programs may do with the
  machine's commands. A **model** is a machine with its world and its start. A **closed theorem**
  is one about every state that a model can reach.
- A **decision** is a kernel function whose answer is a `bool`, an `Option` or a `Result`.

The gate will fail in four new cases, and print one new fact:

1. A decision whose claim does not show, on fixed inputs, one case for each of its two outcomes.
   No function that always refuses, or always accepts, can then carry the claim.
2. A model whose world is not shown to take every command that the machine gives. A world can
   then no longer make a theorem true by refusing what a wrong function returns.
3. A function that a model's machine calls, when no closed theorem of that model breaks as the
   function is changed.
4. A calibration by a Lean library that made none of these checks.
5. Printed, never a failure: each closed theorem rests on a world written by hand.

Nothing is added to the Rust, to `ClaimSpec` or to any list. What the gate needs it reads from
the types and statements that Lean holds. No kernel function of tauten changes.

## Why

- **Serves:** no signed task or objective. tauten's charter is a draft
  ([#375](https://github.com/tauten-dev/tauten/pull/375)), so this is an ordinary RFC. It fixes
  the reproductions of #372 and #373, from an investigation of 1 January 2027.
- **Does not:** judge what a theorem says beyond these forms (#301); derive a world (#355); run
  Lean itself (#370); check that shipped code calls a function (#277).

## Motivation

Both were found on Gripsack at `bdd7cb3f` with tauten at `39c01bb`. "Run" was executed in the
investigation, "read" was read in the source; nothing was run for this RFC.

**#372.** Gripsack's model calls `publication::allocate`, which gives the next generation
number. Its world has no next state for a number that is not above the highest one
(`proofs/Model/World.lean:322`). The closed theorems therefore hold whatever `allocate`
returns. In a copy, that condition was removed and one lemma proved again from the kernel
theorem about `allocate`, in about 20 lines; the model built (run). So the world stood in for
the code.

**#373.** With the body of `allocate` replaced by "always `None`", the kernel theorem
`allocate_exceeds_floor` and a closed theorem over a small trial model were both proved (run).
"If a number is returned, it is above every earlier one" is true of a function that returns none.

**Why the present check cannot see either.** Calibration counts a theorem as broken when its
stored proof stops checking against a changed function. For #373 that gave a red result by
accident: Gripsack's proof script fails on the refusing function although the statement is
true of it (run). For #372 it would give a green one (read, not run): the proof of the closed
invariant cites the kernel theorem about `allocate` to learn that the call returns
(`proofs/Model/Deploy.lean:3493`), so any change to `allocate` breaks that proof, and the
invariant with it. #372 predicted this. The first test owed below checks it.

## Behaviour

The Lean library prints these lines. `cargo tauten proofs` repeats every `_FAIL` line as a
reason, and fails.

| Case | Verdict | Line |
|---|---|---|
| A decision with no case for one outcome | fails | ``DECISION_FAIL gripsack_kernel.publication.allocate: its answer is `Option`, and no theorem of its claim is a case that gives `some` `` |
| A decision with both | passes | `DECISION_OK gripsack_kernel.publication.allocate: some=Gripsack.Kernel.Publication.allocate_fresh none=Gripsack.Kernel.Publication.allocate_exhausted` |
| A world not shown to take every command | fails | `ACCEPTS_FAIL Gripsack.Model.deployWorld: no theorem shows that it takes every command of Gripsack.Model.deployMachine; until one does, its closed theorems do not answer for: publication.allocate, deploy.same, deploy.settle, converge.start, converge.step, retention.plan` |
| A world shown to | passes | `ACCEPTS_OK Gripsack.Model.deployWorld: Gripsack.Model.deploy_accepts` |
| A called function that no closed theorem uses | fails | ``CLOSED_FAIL gripsack_kernel.retention.plan: Gripsack.Model.deployMachine calls it, and no closed theorem breaks when it changes (9 changes tried, `panic` not counted)`` |
| A called function without a claim | fails | `CLOSED_FAIL gripsack_kernel.retention.plan: Gripsack.Model.deployMachine calls it, and it has no claim` |
| A called function that one uses | passes | `CLOSED_OK gripsack_kernel.retention.plan: Gripsack.Model.retained_across_power_loss breaks under ite-swap#0` |
| A library that made no such check | fails | `the Lean library did not check decisions and closed models: it is older than this command` |
| A closed theorem, always | passes, printed | `CLOSED_SUMMARY models=1 theorems=10 called=6 failures=0 worlds=hand-written` |
| A function with any other answer: an enum of the product, a pair, a number | passes, counted | `DECISION_SUMMARY decisions=43 failures=0 not_judged=52` |

The names after `some=`, `none=` and `ACCEPTS_OK` are examples; a product chooses them, and no
check reads them. Nothing here is a warning that a reader may pass over: what passes with a
reservation is a number in the result. The result of the command, which is what the owner reads, ends:

```text
tauten proofs: PASSED in 412.0s (proofs/gate.sh)
  decisions: 43, each with a case for both outcomes; 52 functions with other answers not judged
  closed theorems: 10, over 1 world written by hand, which is shown to take every command
  functions that a model calls: 6, each used by a closed theorem
```

With no model the last two lines read `closed theorems: none`. With `--json` the same numbers
are under `decisions` and `closed`. Every new failure is also counted in `failures=` of
`CALIBRATE_SUMMARY`, whose form does not change.

## Proof obligations

- **Kernel, theorems:** no kernel function changes. tauten's own kernels have eight decisions
  (`budget_clean`, `dep_allowed`, `ext_dep_permitted`, `id_in_list`, `ratchet_ok`, `is_live`,
  `valid_pair`, `stamp_verify`): sixteen case theorems are added to `proofs/V2Proofs/` and to
  their claims. tauten has no model.
- **In `TautenMachine.Machine`:** two definitions and no theorem. "The world takes every
  command": for every configuration in a given set, every delivered event and every step that
  succeeds, the world has a next state for the command. One definition for a plain machine and
  one for an extracted one.
- **Tested and unproved:** the recognition of forms and the discovery of models, in
  `TautenMachine.Calibrate`, and the reading of the new lines in `tauten-driver`.
  `proofs/TRUST.md` lists both.

## Design

**Nothing is recognised by a name that a project chooses.**

| What | Recognised by |
|---|---|
| A kernel function | the Rust item that the translation records above it, as in #351 |
| A decision | the type of its answer, with `Result` of the translation and reducible abbreviations removed: `Bool`, `Option`, or the translation of Rust's `Result` |
| A case theorem | its statement: no quantifier and no hypothesis; an equation whose left side is the function applied to arguments, and whose right side is built with the constructor of that outcome (`true`, `false`, `some`, `none`, `Ok`, `Err`) |
| A model | an application of one of the six reachability relations of `TautenMachine` to arguments without a variable, in the statement of a claimed theorem or in a definition that the statement reaches |
| A closed theorem | a claimed theorem whose statement reaches a model |
| A called function | a kernel function named in the machine's definition, or in a definition of the proof libraries that it reaches. Functions named only by the world are not called: there the world uses the Rust as its own description |
| The acceptance theorem | its statement: the new definition applied to the model's machine, world and reachability relation |

"Reaches" follows Lean's own record of which constant uses which, through definitions and
statements and never through proofs.

**Decisions (#373).** For each claim of a decision the gate looks among the claim's theorems
for one case theorem of each outcome. For each it found, Lean's kernel then checks a general
fact that the gate writes: no function of this type that never gives that outcome satisfies
the statement. That is the always-refusing, or always-accepting, mutant killed by the
statement and not by a broken proof; it also guards the recogniser. For a `bool` the gate does
not guess which value refuses, which is why both outcomes are asked of every decision.
There is no list of exceptions: a function that cannot give one of its outcomes has the wrong
type.

**Worlds (#372).** For each model with a world the gate looks for the acceptance theorem among
the claimed theorems. Gripsack can meet it in two ways, and both end the fault: remove the
condition from the world, after which the invariant needs the kernel theorem; or keep it and
prove that `allocate` never returns a number that the world refuses, which again needs the
kernel theorem. A world can refuse nothing without a proof about the code.

**Use (#372).** For each called function the gate generates the changes that calibration
generates, leaves out `panic`, and replays each against the closed theorems of the model until
one breaks. `panic` is left out because a step that fails is no step: a closed theorem is as
true as before. This shows *use*, not *need* (see Limits).

**How the gate tells "needs" from "mentions".** Three grades:

| Grade | Meaning | Who decides | Cost for each function |
|---|---|---|---|
| mentions | the statement or proof names the function | always true of a closed theorem: its statement names the machine, which calls the function. The present anchor check passes this way (`Calibrate.lean:580-583` at `0b02f66`, read) | none |
| uses | a change of value breaks a stored proof | the gate, by replay | up to the first proof that breaks: the definitions between the function and the theorems, then one kernel theorem. A failing function costs every change times the whole cone |
| needs | the statement is false of some function that the world would take | only a proved counterexample, or the acceptance theorem for what a world refuses | a proof by the product; one kernel check in the gate |

**Cost.** Nothing was run, so no figure is given. The method: `CLOSED_OK` and `DECISION_OK`
will carry `ms=` and the number of declarations checked again. The first rehearsal on Gripsack
gives both. Before that, an upper bound can be read from the last log of Gripsack's gate: the
time its audit module took to build contains one replay of the same cone, for its claim of
`converge.step` against nine closed theorems. The use check replays that cone once for each of
six called functions, as long as the first change breaks a proof, so it costs less than six
times that build. A decision costs two kernel checks of a term of fixed size. Both issues ask for less than a minute more; that is a test owed below, with a
stop rule.

**What a product writes.** Made again from the Rust in every run, through the translation
that the gate repeats and compares: which functions exist (#351), which are decisions, which a
machine calls, and the changes tried. Written by hand, and found by their statements: the case
theorems and the acceptance theorem, which are ordinary theorems in ordinary claims. Written
by hand and tied to nothing: the world, which the result says in so many words.

**Where it runs.** Inside `runCalibrationChunks`, so that no project has to ask for it. Each
check runs with the claim of its function, so shards divide them as they divide claims; the
acceptance check runs in every shard. Each calibration prints one `DECISION_SUMMARY` and one
`CLOSED_SUMMARY` before its `CALIBRATE_SUMMARY`, with the same shard. The command requires
both for every calibration summary.

## World delta

| Kind | Row | Change |
|---|---|---|
| verb | `cargo tauten proofs` | changed: four new failures, three result lines |
| entity | Statement (a claim's theorems) | changed: a decision's claim has two case theorems |
| entity | World description | changed: carries an acceptance theorem; printed as written by hand |
| actor | — | none |
| objective / parameter / assumption | — | none; the charter is unsigned |

## Effect on signed objectives

None is signed. If the draft charter is signed as proposed, this RFC is the second half of its
D2 (c), "an answered case per decision"; the first half, each function matched with the
source, is #351 with the drift check. It is also part of D4 (c): `worlds=hand-written` then
reads `worlds=not-tied`, and closed theorems leave the count of proved statements. Nothing
else here changes. If the charter is not signed, the line and the count stay as written here.

| Objective | Does its check name anything in the delta? | Run before | Run after |
|---|---|---|---|
| O1, O2 (draft, unsigned) | yes: `proofs` | none: no check exists | none: not built; see Tests |

## Compatibility and reversibility

- A new library under an older command fails rightly, through `failures=`. A new command over
  an older library fails with the reason in the table.
- Reverting needs nothing from adopters: the theorems they added stay true.

### Adopters

Counted by reading the signatures of the claimed definitions at each project's `main`; the gate
will count by Lean's types. "Theorems owed" is two for each decision.

| Project | Claims | Decisions (`bool`, `Option`, `Result`) | Theorems owed | Models |
|---|---|---|---|---|
| gripsack (`bdd7cb3f`) | 98 | 43 (20, 13, 10) | 86, and the acceptance theorem | 1: 10 closed theorems, 6 called functions |
| strop (`bf3d7a5`) | 230 computed, and 8 | 72 (48, 23, 1) | 144 | 0 |
| writfold (`be30d8a`) | 988 | 487 (396, 79, 12) | 974 | 0 |
| tympan (`40a0517`) | 53 | 31 (25, 4, 2) | 62 | 0 |
| frisket (`453b788`) | 38 | 32 (32, 0, 0) | 64 | 0 |
| collet (`c7d0876`) | 66 | 7 (2, 5, 0); 8 names not resolved | 14 to 30 | 0 |
| cadence (`c8064a7`) | 20 | 0; 3 names not resolved | 0 to 6 | 0 |

In all: 672 decisions and 1,344 theorems, each one line to state.

- **gripsack** is the only project with a model. Ten forms of command have a case with no next
  state in its world; for three of them (`rolledBack`, `recovered`, `pruned`) the condition
  repeats one of `deliver` (read). The size of the acceptance proof is not known. Its
  `modelCalibrationSpecs` may stay; the gate does not read it for these checks.
- **strop** computes its claims from statements, so a case theorem joins a claim by being in
  its `claims`.
- **collet, cadence, strop's `DrawAudit` and writfold's `cells`** claim Lean definitions that no
  run compares with the Rust. The rule applies to them by type. How such claims are labelled is
  [#308](https://github.com/tauten-dev/tauten/issues/308), not this RFC.
- No pull request is opened in an adopter. Each gets an issue labelled `tauten` with its list,
  printed by a rehearsal; gripsack-dev/gripsack#992 exists for #372.

## Alternatives

**For #372:**

- *Static dependence only.* Always satisfied, as the first row of the grades says.
- *Require an entry in the list of closed claims*, as the first box of #372 asks. It names
  `allocate` today and is met by adding a line, which the issue itself warns against. Derived
  here instead.
- *Replay only.* Green on Gripsack today (read, not run; see Motivation).
- *Drop the unused steps of a proof before the replay.* Sound and cheap, and it would not
  count `have _ := same_spec …` (`Deploy.lean:712`, read). But the citation at line 3493 is
  used, so no verdict on the one model that exists would change.
- *A proved counterexample for each called function:* a changed function, and a reachable
  state in which a closed theorem is false. It is the only test of need. Gate time is one
  kernel check each; the cost is the proof. The investigation found such a state, in five
  steps, only by search and only in a trial world of 75 lines; Gripsack's world has 24 fields
  and six called functions. It is the second open question.
- *Run the proof scripts again with the function's theorems weakened to "it returns".* It
  would separate the Gripsack case, but it rebuilds every module after the kernel theorem once
  for each function (`Deploy.lean` alone is 3,691 lines), it edits source text, and a script
  that fails for another reason counts as need.
- *Put acceptance into the reachability relation:* a refused command leads anywhere. The same
  obligations, but every existing closed proof changes at once.

**For #373:**

- *A marker in the Rust.* Kernel crates take no dependency (Gripsack's has none), and a marker
  that is left out passes. A type cannot be left out.
- *A field in the claim*, like `total`. One more thing kept by hand, and #301 asks to read
  from Lean what is now read from lists.
- *Only the answered case*, as #373 asks. For a `bool` the gate would have to guess which
  value refuses. It is the third open question.
- *Kill the refusing mutant by replay.* It counts a broken proof; see Motivation.
- *Let the gate find a case by running the translated function.* The evidence would be a run
  and not Lean's kernel, and every input type would need a generator.

## Evidence and tests

### Tests this RFC owes

| From | Test on the binary | Must fail before the change |
|---|---|---|
| #373 | Fixture in `proofs/AuditTest.lean`: a decision with a safety theorem only gives `DECISION_FAIL`; with both cases, `DECISION_OK` | yes |
| #373 | Copy of Gripsack `bdd7cb3f`: "a fresh home gets number 1" is proved for `allocate`, and the gate's general fact refutes it for every function that always refuses. A script that stops compiling is not the kill | yes |
| #372 | Gripsack `bdd7cb3f`, first: the use check alone gives `CLOSED_OK` for `publication.allocate` although the world refuses for it. This is the premise of the design. **Stop and report if it gives `CLOSED_FAIL`**: then replay names the function, and the acceptance theorem is to be decided again | — |
| #372 | Gripsack `bdd7cb3f`: red, with `ACCEPTS_FAIL` naming `publication.allocate`. **Stop and report if it is green** | yes |
| #372 | The same with `allocate` added to `modelCalibrationSpecs` and the world unchanged: still red | yes |
| #372 | The copy with the condition removed, `inv_stage` proved from `allocate_exceeds_floor`, and the acceptance theorem proved: green. **Stop and report** if removing the condition breaks more than `inv_stage`, or if acceptance cannot be proved for another command as the world stands: that command is a further case of #372 for Gripsack's tracker | — |
| #372 | Fixture: a machine that calls a function whose result no proof uses gives `CLOSED_FAIL` | yes |
| both | `proofs_fails_closed.rs`: output without `DECISION_SUMMARY` or `CLOSED_SUMMARY` is refused | yes |
| both | Removing one of tauten's sixteen case theorems turns its own gate red | yes |
| both | Gripsack's gate takes less than a minute longer. **Stop and report** otherwise | — |

### Limits

| Limit | The two situations, or the actor's move | What the gate reports | What would remove it, and why it is not chosen |
|---|---|---|---|
| Use is not need | A closed proof cites a theorem about a function only to learn that it returns; or it needs what the function returns | `CLOSED_OK` for both | A proved counterexample for each function; cost unknown (question 2) |
| A world that ignores an answer | The world takes the command and does nothing with it, or computes the value itself | `ACCEPTS_OK`, `CLOSED_OK` | The same |
| A world that withholds | `deliver` or the start leaves out the inputs on which the function is wrong | nothing; `worlds=hand-written` | A world replayed on the built program (#355); none exists |
| One case is little | A function that answers one input and refuses all others | `DECISION_OK` | "Every permitted input is answered": the product says what is permitted, and the gate cannot tell a narrow condition from a right one |
| Other answers | An enum of the product with a refusing variant; a `bool` inside a pair | `not_judged=N` | A case for each constructor (question 4) |
| A model outside the library | Closed theorems over a project's own reachability relation | `closed theorems: none` | Nothing: the gate knows only the library's relations |
| A break is not a refutation | The use check counts a stored proof that stops checking | `CLOSED_OK` | #301, which settles what a kill is |
| The lines can be printed | A script echoes them | passes | #370: tauten runs Lean itself |
| Not called when shipped | The model calls a function that the shipped driver does not | nothing | #277 |

## Rollout

1. After [#351](https://github.com/tauten-dev/tauten/pull/351): this uses its identity of
   functions, its rule that every theorem is in a claim and audited, and its reading of lines.
2. This RFC, in one change to `lean/tauten-machine`, `tauten-driver` and `proofs/`, with
   tauten's sixteen theorems. It does not wait for #301: the decision and acceptance checks
   do not use calibration's kill.
3. [#301](https://github.com/tauten-dev/tauten/issues/301) after it. What #301 decides about a
   kill then applies to the use check unchanged, and its "`panic` does not count" replaces the
   one here. Its file of accepted survivors must not be able to excuse a `DECISION_FAIL`,
   `ACCEPTS_FAIL` or `CLOSED_FAIL`. [#300](https://github.com/tauten-dev/tauten/issues/300) is
   independent: `propagate` is not a decision, and tauten has no model.
4. The rehearsal of #309 prints each adopter's list; the issues are filed; the release is the
   major version of [#349](https://github.com/tauten-dev/tauten/issues/349).

## Unresolved questions

1. **Owner question: must a model carry the acceptance theorem, or is a printed line enough?**
   Options: (a) the gate fails without it; (b) it prints `worlds=may-refuse` and passes.
   *Recommendation (not a decision; the owner decides):* (a). A line in a passing result is
   the state in which #372 was found, and only a failure makes the world's conditions into
   proofs about the code.
   *Strongest point against:* Gripsack is the only project it touches, its proof covers ten
   forms of command and was not sized, and its gate is red on upgrade until it exists.
2. **Owner question: is "use" with the acceptance theorem enough for #372, or must each called
   function have a proved counterexample?**
   *Recommendation (not a decision; the owner decides):* enough for now. Ask for one
   counterexample, for `allocate` on Gripsack, as a measurement, and decide with its size.
   *Strongest point against:* #372 is titled "depends on". A world that ignores an answer, or
   a proof that only needs the call to return, still passes, and the result line does not say
   so for each function.
3. **Owner question: a case for each outcome, or only the answered case that #373 asks for?**
   *Recommendation (not a decision; the owner decides):* each outcome. It is the one rule
   that needs no guess about a `bool`, and it kills both constant functions by the statement.
   *Strongest point against:* only the refusing function was shown to pass. It doubles what
   adopters owe, to 1,344 theorems, 974 of them in writfold, and each may use the most trivial
   input.
4. **Owner question: is a function that answers with an enum of the product a decision?**
   Gripsack's `deploy.decide`, `admission.decide`, `adopt.decide`, `view.decide` and
   `release.decide` are such (read).
   *Recommendation (not a decision; the owner decides):* not now; count them in `not_judged`.
   A type does not say which variant refuses, and a case for each constructor was not counted.
   *Strongest point against:* the functions that are most plainly decisions are the ones left
   out.
5. **Owner question: do these failures come without an option to turn them on?** The owner
   decided on 1 January 2027 that new errors wait behind an option until a major version
   (#310, decision 4); the next release is that version.
   *Recommendation (not a decision; the owner decides):* no option, as recommended for #351.
   *Strongest point against:* 1,344 theorems and one proof of unknown size stand between seven
   adopters and the upgrade, and none of it was rehearsed.

## Decision log

- **2027-01-01:** drafted. Nothing was built or run.
