# Step 5. Build under tauten

**Purpose.** Implement accepted verbs so that decisions are pure and, where the kernel is
extracted, proved; and so that every step 3 counterexample is a test on the real binary.

"It holds" at this step has two meanings that must never be merged: *proved for the kernel
function F under assumptions A* (all cases, for the decision), and *property-tested* or
*replayed* (some cases, on the binary). A proof about the decision says nothing about the code
that calls it.

## Entry condition

- The RFC is accepted by the owner (step 4), or the work is one that skips steps 1 to 4 (a bug
  fix, a refactor).
- The project's tauten gate passes on the base commit, or its ratchet is recorded.

## Inputs

- The accepted RFC with its "Tests owed" and its statement of where each decision goes; its probes,
  skeleton and models ([step 4](step-4-candidate.md)).
- The check reports and their counterexamples, with replay commands.
- The project's pinned tauten: `cargo tauten init --agent-guide` prints the capability and rule
  table for that exact version. Use it, not a copy in a skill.
- The [`rust-architecture`](../../rust-architecture/SKILL.md) skill (rings, Lean rules, translation pitfalls).

## The artifact

Code, tests and proofs, as the project's process defines them. The
skeleton of step 4 is the first commit, and it grows into the product. This step adds three things.

### 1. The counterexample ledger

Kept in the check report (`docs/checks/<O-id>-<name>.md`), one row per counterexample, updated
as a fact:

| CE | Control | Test on the binary | Seen to fail at | Passes at | Decision lives in | Evidence for the decision |
|----|---------|--------------------|-----------------|-----------|-------------------|---------------------------|
| CE1 | regression | `tests/objectives/o2_ce1_symlink.rs` | `a1b2c3d` (before the fix) | `d4e5f6a` | `theme_kernel::dest_decision` | proved for the kernel under A2: `Theme.lean:88` |
| CE2 | regression | `tests/objectives/o2_ce2_sigterm.rs` | `a1b2c3d` | `d4e5f6a` | adapter (`collet-tty`) | none; wiring only |

Rules:

- **"Seen to fail at" is a commit where someone ran the test and it failed.** A test written
  after the fix and never seen red is not evidence; stash the fix, run it, record the commit.
- **It failed for the intended reason:** the disputed behaviour occurred and the intended assertion failed. A
  fixture that does not load is red too, and shows nothing. The same case passes after the repair.
- **New behaviour has no failure behind it.** Its control is `planted`: a deliberately faulty implementation
  that the reviewer chooses, kept as a patch, on which the test is seen to fail. "Seen to fail at" names the patch
  and who chose it. The two kinds are never added up: a `regression` shows that a real fault is gone, a
  `planted` one only that the test can fail.
- The counterexamples of a reviewer get rows too, and stay as tests.
- The test runs the shipped binary (or the public entry point of a library), not the kernel
  function.
- "Decision lives in" is honest about adapters: if the decision is not in a kernel, say so.
- The last column uses the flow's words and no others.
- Each test has its [cheapest cheat](flow.md#the-cheapest-cheat): the laziest change to the code that would
  turn it green (refuse everything, return the expected bytes). If the test accepts it, change the test.

### 2. Evidence lines in the pull request

For each claim the RFC made, one line:

```
O2/CE1  decision proved for kernel fn theme_kernel::dest_decision under A2 (Theme.lean:88);
        wiring tested by o2_ce1_symlink (replayed); calibration: 14 generated mutations, 14 caught
O2/CE2  no kernel decision; replayed by o2_ce2_sigterm
```

A pull request that fixes an escaped fault adds its `Escaped:` line
([step 6](step-6-loop-back.md#sort-every-escaped-fault)).

### 3. The wired program compared with the reference decision

A proof or a model covers the decision, and a test covers the counterexample somebody found. An adapter
that drops one edge on the way to a correct decision passes both. So, for each decision behind a public
verdict (an answer that a user or a program acts on):

- **Generate cases and compare.** Write each case as the actual inputs the program reads (files, arguments),
  run the wired program, and compare its observable result with the reference decision on the same
  case: the kernel function, or a small executable form of the design's definition. The case does not pass
  through the program's own reader on its way to the reference, or a fault there shows on both sides.
  Record the generator and the number of cases.
- **Plant one wiring fault** chosen by someone other than the author (an edge dropped, two arguments
  swapped, an error read as empty), and see the comparison catch it. Record the patch and the failing run.

A tool for building other things also shows here, and not before, that it can be built with itself, and that
an adopter's project goes through it in a rehearsal on a disposable copy.

### What these must not contain

- "Proved", "verified" or "formally" without the function and the assumptions.
- A proof about a hand-written Lean model described as a proof about the Rust. That route is
  "proved for the model M, tied to the code by differential tests", with the number of cases.
- A ratchet or budget widened to make the gate pass.
- A theorem that says the function equals a copy of itself.
- Mutations chosen by the author as evidence that a theorem is not vacuous. Tauten's
  calibration generates them (`lean/tauten-machine/TautenMachine/Calibrate.lean`).

## The build rules, in twelve lines

The `rust-architecture` skill carries the detail. The invariants:

1. Every decision that an objective depends on is a pure function in a kernel crate: no I/O, no
   clock, no allocation the translator cannot follow.
2. Effects go through ports; adapters hold no decisions. Where an adapter must decide, the
   ledger says so.
3. A new project starts with no ratchet. An existing one uses the shrink-only ratchet of
   [`ADOPTING-2.0.md`](https://github.com/tauten-dev/tauten/blob/main/docs/ADOPTING-2.0.md) and never widens it without the owner.
4. Prove the checker, test the table: a proof covers the rule, a test covers the data.
5. Axioms: only the three Lean allows by default. Anything else is named in the claim.
6. A planted violation in a fixture shows the gate is live.
7. Internal code that is replaced is deleted in the same pull request. A user-visible removal
   needs the RFC's Removal section, accepted.
8. Tests on the binary use temporary directories and throwaway processes.
9. Orderings of real threads: loom or a fault-injecting fake.
10. Release notes and README use the flow's words for evidence.
11. The probes run with the gate. One that fails on a new version of a platform stops the gate: an
    assumption of the design is false there.
12. The skeleton's paths (help, wrong arguments, first run, second run, killed and started again) stay
    as tests. A design's model is run again when the code changes one of its definitions.

## Who writes, who checks, what the owner signs

| | |
|---|---|
| Writes | An implementing agent. The planning agent that designed it does not implement it. |
| Checks | The project's gates (`cargo tauten check`, the Lean gate, tests). A reviewing session checks the ledger: was each test seen to fail; does each evidence line name its object. It chooses the planted faults: the faulty implementation for new behaviour, and the wiring fault. |
| The owner signs | Nothing in the normal case. The owner is asked before: widening a ratchet or an effect budget; adding an axiom; weakening a theorem statement; removing or skipping an owed test; any wording change that strengthens a public claim. The question is an issue labelled for the owner, with a proposal ([questions to the owner](flow.md#questions-to-the-owner)); other work continues. |

## Before a merge

"Green", reported by the author, is a claim. This holds for every merge, at step 4 too. The one who merges is
not the author, and:

1. builds the **proposed merge** against the target as it is now, and regenerates the shared outputs from the
   combined sources. Generating a second time changes nothing;
2. runs the whole gate on that tree, not the part that the author names;
3. on that tree, plants a fault against **each materially different guard** that the change touches: a rule loosened,
   a theorem weakened under its old name, an example's code changed. The author does not choose them, and an easy
   one does not stand for a hard one;
4. sees the gate go red for that reason each time, restores the tree, and sees it green again;
5. keeps in the pull request each patch, and the run that went red;
6. for a mechanism with an oracle, sees that the second party's caller programs have run and are kept as tests.

Faults planted in the code show that the code matches its proof or its tests; they say nothing about whether the
statement covers what a caller can do ([that attack](../../second-opinion/SKILL.md#it-is-stated-over-what-a-caller-can-build)
comes first).

Trusted text that the change adds or edits has [its controls](step-4-candidate.md#trusted-text-carries-its-controls).

**If the target moves, the result is void** and is made again. What is accepted is the combined tree, because that
is what can fail. Suppose a run that fails is recorded as `FAIL`, and a reader refuses `FAIL` and a missing status.
One package stops writing the status of a failed run: the old reader still refuses. Another reads a missing
status as success, for old records: the old writer still writes `FAIL`. Each is green alone, and together they
accept a failed run.

**A change whose check stays green under the planted fault is not merged.** The check is repaired first, and as a
class: the other rules, theorems or examples that it reads are tried too, and
[each line of a list](flow.md#every-line-of-a-list). A change that guards nothing (prose, a refactor) owes items 1
and 2, and its pull request says in one line why no fault was planted.

## Exit condition (observable)

1. Every "Tests owed" row of the RFC is in the ledger with both commits filled, or, for `planted`, with the
   patch and who chose it.
2. For each decision behind a public verdict, the wired program agreed with the reference decision on the
   generated cases, and a wiring fault chosen by someone other than the author was seen caught. For a tool
   that builds other things: it was built with itself, and the adopter's rehearsal ran.
3. `cargo tauten check` and the project's proof gate pass in CI on the merge commit, and the pull request
   names the faults planted [before the merge](#before-a-merge), or says why none was.
4. The charter's objective status is updated as a fact: `holding` when every reproduced
   counterexample has a passing test and the check, re-run on the new design, finds none; else
   `failing (#issues)`.
5. The probes and the skeleton's paths pass in the same CI run.
6. The README and release notes make no claim stronger than the ledger's last column.
7. For each mechanism with an oracle, the second party's [caller programs](../../second-opinion/SKILL.md#it-is-stated-over-what-a-caller-can-build)
   have run, and are kept as tests that pass in the same CI run.

## What good looks like

**Good, the decision and the wiring kept apart** (Collet charter, line 171): "Proof of the
decision only ... Example tests with scripted kernel answers ... real pid reuse is not
exercised."

**Good, mutations the author cannot choose** (`tauten lean/tauten-machine/TautenMachine/Calibrate.lean`,
header): perturbations are generated mechanically from the function (a panic, constant returns,
swapped branches), and a theorem that survives them all is reported.

**Good, a gate shown to be live** (Gripsack, `tests/tauten-planted/`): a fixture with a planted
violation that the check must reject.

**Good, a limit stated in the claim** (`tauten AGENTS.md:57`): "such claims are 'proved under
assumptions', never 'proved'".

**Bad, a public claim with nothing behind it** (Collet charter section 7): "crash-safe SQLite
WAL" (`README.md:17`): "WAL with `synchronous=NORMAL`; no crash test". And "Formally Verified
Core" on the project site, backed by "theorems about pure functions".

**Bad, "verified" for a bounded run** (`tauten README.md:63`): "(Alloy 6.2.0, `13/13`
verified)", in the section that lists the Lean theorems.

**Bad, a claim for a product with no code** (a project README): "a formally verified ...
harness".

**Bad, an instruction that contradicts the shipped path** (the earlier
skills): every ratchet was forbidden, against `docs/ADOPTING-2.0.md:62` and the accepted ratchet
RFC.

## Failure modes already seen

| Failure | Evidence |
|---|---|
| A proof of a pure function is reported as a property of the tool | Collet site: "Formally Verified Core"; charter section 7 grades it "none; proof for those functions" |
| A hand-written table of what the gate should find, compared with a count | `tauten docs/basis/check_basis.py:191` |
| Instructions name code that no longer exists | `tauten AGENTS.md:43-48`: `crates/tauten-check-kernel`, `proofs/mutants.py` |
| A copied rule table falls behind the binary | the earlier skill's trigger table lacked rows that `cargo tauten init --agent-guide` printed |
| An example test stands where a claim says "never" | Collet charter section 7: "login is never broken", backed by "a unit test, fallback tests ...; no real full-disk test" |
| The translation toolchain is sensitive to code shape | the pitfalls table in [lean-and-aeneas.md](../../rust-architecture/references/lean-and-aeneas.md) |

## The three kinds of project

### No code yet

1. Commit the skeleton first, as it was accepted. Then lay out the rings before the first real function
   (`rust-architecture`): kernel crates with no effects, ports, adapters, one binary. The skeleton's
   paths keep running while its code moves into them.
2. `cargo tauten init --write`, then edit `allowed_deps` to the intended order. No ratchet.
3. Paste `cargo tauten init --agent-guide` into the project's `AGENTS.md`.
4. The first pull request after the skeleton contains the planted fixture and one verb end to end for one brief
   task, with the tests the first RFC owes.

### Shipped code, kernel extracted to Lean

The normal case above. A counterexample whose decision is in the kernel gets a theorem as well
as a test; the ledger shows both.

### Shipped code, no extracted kernel

- The owed tests are written exactly as above. This is the part that never depends on Lean.
- The ledger's last column reads "property-tested" or "none; wiring only".
- The strongest public wording available is "tested".
- Do not start an extraction inside a fix. If a counterexample shows a decision that deserves a
  proof, write the RFC that moves it into a kernel (step 4).
- Collet's route (a Lean model with differential tests) is allowed and is named as such.

## When this step is skipped

Never. Every change is built under the project's gate. What varies is how much of the ledger
applies: a refactor has no rows; a bug fix has one (the failing case as a test, seen to fail). The comparison with the reference decision is run again when
a decision behind a public verdict, or the code that feeds it, changes.
