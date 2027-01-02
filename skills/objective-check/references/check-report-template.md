# Check: O2 Safety (charter v1, signed 2027-01-09)

Checked:   sketch: nothing checked | candidate: <run; refereed; replayed; reviewed by>; argued N, unprobed N, unchecked N, open N
Evidence for:     <one line: this objective, asked of what, up to which bound>
Not evidence for: <one line: for example the shipped binary, real timing, anything the model leaves out>
Objective: <O-id>, charter <signed vN> at <commit>
Model of:  the design's definitions, <path> at <commit> | no design yet: <each mechanism guessed> | a test
Order:     model first (first meaningful model <commit, time>; binaries received <time>) | probes first
Rests on:  <each decision with the answer in force, e.g. D2=c (provisional), F1; each assumption id>
Names:     <the verbs and entities of charter section 1 that the check mentions>
Inputs:    <model or test path, with its SHA-256>; <binary, version, commit>; <packet date>

Written by:  <agent, model>. Packet: <date; commits of the project and of the method>. Had no access to: 2b, G, I, J.
<Tool and Bound: one line each per outcome, when the packet assigns more than one tool>
Tool:        Alloy 6.2.0 via alloy-capped | property test on <binary> <version>
Bound:       scope 5, 8 steps | generator <G>, 10,000 cases, seed <s>

## What the check says            (at most 5 lines, plain words)

## Referee                        (models only; numbers, then the flags verbatim)
clauses 41; dead 0; inert 2 (lines 88, 103); asserts 3; core sizes 7, 9, 4
flags: <as printed>
waivers left: <each flag, with its loosened and its narrowed mutant and the check each turns red>; none for a restatement
Raw report: ./O2-safety/referee.json

## Oracles                        (tests only; per family, compared with what)

## Counterexamples
Against: tool, document, writer's reading, or objective <id>. First seen: `model trace` with the commit of the model, or `probe`.
Only a trace of the first commit counts as found by the model.
| CE | What happens, in one line | Replay on the binary | First seen | Against | Issue |
|----|---------------------------|----------------------|------------|---------|-------|
| CE1 | actor A3 replaces the destination between the check and the rename | reproduced: <command>, <version> | model trace, `a1b2c3d` (first) | tool | #81 |
| CE2 | ... | not reproduced: the model allows a move the kernel does not | model trace, `b2c3d4e` (later) | — | — |
| CE3 | ... | not yet run | probe | document | #82 |

## Moves each counterexample needs (models only)
| CE | Restriction under which the assert has no counterexample | Bound |
|----|----------------------------------------------------------|-------|

## Limits (what the design allows)
| Limit | Run, with its command | Bears on (decision row, RFC) |
|-------|-----------------------|------------------------------|

## Nothing found for              (what was searched and to what bound; never "holds")

## Changes to the check after the first run (model or test, including the test's own errors)
| Change | Why | Seen by the owner? |
|---|---|---|

## Compared with the held-back failures      (filled by the reviewer)
Known open failures for this objective: 4. Found by this check: 2 (CE1 = G.Safety.1, ...).
Not found: 2, because <reason>. (A miss with no reason keeps the objective below `holding`.)
The failure that motivated the objective (2b), replayed against this check: caught | missed, because <reason>.
Challenges the reviewer chose: <cheats, stand-ins>; run by: <the reviewer, or an implementing agent>.

## What each pass rests on, and its cheapest cheat      (not counted in the 60 lines)
Class of a restriction: `design` (a definition), `environment` (a signed assumption), `bound`. The citation
justifies the restriction itself; otherwise it is an unlisted premise.

| Assert or family | Rests on: each restriction, its class, what justifies it | Unlisted premises |
|------------------|----------------------------------------------------------|-------------------|
| NoLostWrite | rename is atomic: environment, A1; `dest_decision`: design, 3.4; scope 5: bound | a path never changes its directory |

Each assumption of a model has one fate: `granted` (cite the design), `control` (what runs), or `limit`.

| Assumption | Fate, with its citation, run or limit | What failed when it alone was dropped |
|------------|---------------------------------------|---------------------------------------|
| A1 rename is atomic | control: `probes/A1-rename-atomic` | NoLostWrite |

| Assert or family | Tested with | Cheat | Outcome, with its witness | Mechanism passes and cheat fails on |
|------------------|-------------|-------|---------------------------|-------------------------------------|
| NoLostWrite | O3 | does nothing | rejected by O3: ./O2-safety/nothing.xml | an ordinary file |
| | | always refuses | rejected by O3: ... | |
| | | always accepts | rejected: ... | |
| | | always fails | rejected by O3: ... | |
| | | returns its input | cannot be expressed: <why> | |
| | | answers the published examples only | got through: `cheats/table.als`; statement rewritten | |
| | | <the reviewer's> | ... | |

## Witness runs, and the second question                (models only; not counted in the 60 lines)
| Law, actor or set of laws | Case | Run | Found |
|---------------------------|------|-----|-------|
| NoLostWrite | none; one; two with equal values; the largest the scope allows | | |
| actor A3 | replaces the destination | | |
| NoLostWrite, O3 | a second mechanism or input with the same result | | |

## Conditions, faults and scope                         (models only; not counted in the 60 lines; model-rules.md)
| Check (every one) | Variant | Witness run, if it has a condition: condition met, protected thing present, an outside actor has moved | Breach run: the mechanism switched off; the conclusion fails | Turned red by which mutant | Scope of all |
|-------------------|---------|------|------|------|------|
| NoLostWrite | repaired | `NoLostWrite_case`: found | `NoLostWrite_breach`, without `dest_decision`: found | `dest_decision` always true | 5, 9 steps |

Mutants generated by: <the referee; a script; how the narrowing conjunct is picked>. All of them: <file>.

| Mutant: of a step, predicate, function or field | Turned which check red |
|-------------------------------------------------|------------------------|
| `write` impossible | WriteHappens |

Turned only runs red, or nothing ("no statement depends on this"): <each with its issue, or the question to the owner>

| Function a statement reads the state through, or field both sides read | What it does not look at |
|------------------------------------------------------------------------|--------------------------|

| Variant | Longest scenario: file, scope | Scope of the checks | Time | Over budget: the time measured, and the scope that did fit; also in Limits |
|---------|-------------------------------|---------------------|------|----------------------------------------------------------------------------|

Ten minutes by someone who did not write the model: <who, when, path of the output>; found: <...>

## What this check cannot say                            (not counted in the 60 lines)
| Item | Goes to: probe, skeleton, replay, or `unchecked` |
|------|--------------------------------------------------|

## Status proposed for the charter: measured | replayed | failing (#81, #82); the writer writes `failing (CE1, CE2; not filed)`

## Counterexample ledger      (added at step 5; not counted in the 60 lines)
| CE | Control: `regression` or `planted` | Test on the binary | Seen to fail at | Passes at | Decision lives in | Evidence for the decision |
|----|------------------------------------|--------------------|-----------------|-----------|-------------------|---------------------------|
