# Check: O2 Safety (charter v1, signed 2027-01-09)

Checked:   sketch: nothing checked | candidate: <run; refereed; replayed; reviewed by>; argued N, unprobed N, open N
Objective: <O-id>, charter <signed vN> at <commit>
Model of:  the design's definitions, <path> at <commit> | no design yet: <each mechanism guessed> | a test
Order:     model first (first run <time>; binaries received <time>) | probes first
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
Raw report: ./O2-safety/referee.json

## Oracles                        (tests only; per family, compared with what)

## Counterexamples
Against: tool, document, writer's reading, or objective <id>. First seen: `model trace` or `probe`.
| CE | What happens, in one line | Replay on the binary | First seen | Against | Issue |
|----|---------------------------|----------------------|------------|---------|-------|
| CE1 | actor A3 replaces the destination between the check and the rename | reproduced: <command>, <version> | model trace | tool | #81 |
| CE2 | ... | not reproduced: the model allows a move the kernel does not | model trace | — | — |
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
Not found: 2, because <reason>.

## What each pass rests on, and its cheapest cheat      (not counted in the 60 lines)
| Assert or family | Rests on: charter rows, definitions, scope | Unlisted premises | Cheapest cheat | Run that rejects it |
|------------------|--------------------------------------------|-------------------|----------------|---------------------|
| NoLostWrite | A1, A3; `dest_decision` (design, 3.4); scope 5 | a path never changes its directory | refuses every write | `check NoLostWrite_cheat`: CE, ./O2-safety/cheat.xml |

## What this check cannot say                            (not counted in the 60 lines)
| Item | Goes to: probe, skeleton, replay, or `unchecked` |
|------|--------------------------------------------------|

## Status proposed for the charter: measured | replayed | failing (#81, #82); the writer writes `failing (CE1, CE2; not filed)`

## Counterexample ledger      (added at step 5; not counted in the 60 lines)
| CE | Test on the binary | Seen to fail at | Passes at | Decision lives in | Evidence for the decision |
|----|--------------------|-----------------|-----------|-------------------|---------------------------|
