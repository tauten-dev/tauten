# Trial check: the world of tauten, O1 to O4 (charter draft, unsigned)

Objective: O1, O2, O3 and the drafted O4, [charter](../world-charter.md) at `90e01a5`, all `proposed`. A trial of the wording: it informs an answer and is not one.
Rests on:  no answered row. Every option of D2 to D7 is a parameter (D2 d and D6 d: see Limits); Q1, Q2 as written; M1 to M3, and four assumptions that the charter does not have (below).
Names:     every entity, actor and assumption of section 1; the verbs `check`, `proofs`, `effects`/`persisted --record`, `proofs extract` as what a run sees and prints; the others not.
Inputs:    `models/relational/tauten-world/*.als`, SHA-256 and every result in [raw](world-model-O1-O4/); no binary was run.

Written by:  an implementing agent. Packet: the draft charter without 2b, and inventory A to F, joins, T1, T2, T5. Not blind: the task named nine faults, and sections 1, 2 of `objectives-tested.md` and inventory C3 were seen before the asserts were committed (`2d9263d`).
Tool:        Alloy 6.2.0 through `alloy-capped`; referee 4. Command: `alloy-capped exec -f -t none -o DIR FILE.als`.
Bound:       scope 3 for every command (at most 3 commits, runs and releases), because the largest named fault needs 3 commits, 1 run and 2 releases; repeated at scope 4 (572 commands, the assumption grid only in its deciding rows) with the same result for every command. Integers 4 bits.
**Strength: argued, checked for the worlds listed (up to the bound).** A model of a draft; it says nothing about the shipped tool.
## What the check says
A commit holds what a repository holds, truth and hand-kept files apart. A run sees observations only and prints a result. The objectives speak about the truth, the tools are written over observations, and only the assumptions join the two. The mode of the pinned version says which tool ran: as inventoried, as proposed, or any tool. The cheapest-green agent may write any commit and any history.
Alloy hazards: no `lone sig` extends anything here ([#353](https://github.com/tauten-dev/tauten/issues/353)); instances were read from XML only ([#352](https://github.com/tauten-dev/tauten/issues/352)).
Reused from `models/relational/`: nothing but the place. `TautenVerifier.als` models the analyzer's effects and rings, has no commits, actors, runs or releases, and states its own results as data; that directory has no README.
## Referee
clauses 138; dead 59 mechanism, inert 1; asserts 6; core sizes 15, 11, 7, 15, 4, 6; clauses whose deletion breaks the assert 17, 15, 9, 17, 9, 11; 540 runs, 0 inconclusive; exit 1
flags: `Green_Honest: core-partly-restates-assert: 1 of 15 clauses`; `Aside_Printed: core-partly-restates-assert: 1 of 7 clauses`; 60 dead or inert clauses, 4 unused predicates and 1 run-only, listed in [referee.md](world-model-O1-O4/referee.md)
Dead are all limits on the actors, the history, the owner and the inventoried tool, and a few clauses of the proposed tool that repeat another or serve an option not checked there: no assert leans on an actor being held back. The unused predicates are used by the other files. No allow file.
## Options (table, needs and interactions: [options.md](world-model-O1-O4/options.md))
- As inventoried, every option of every row has a counterexample. As proposed, green was reachable for every option of D2 to D6.
- As proposed, under M1 to M3 and DependenceSeen: none found for O1 with D2 a to c and D3 b, and O2 with D4 a to c. Counterexamples: **D3 a** (the agent writes the file); **D3 c** (an adopter's own runner names another commit); **D5 a, b and c** (the agent rewrites the history, and the branch point is gone; for c its half "since the last release" has none where the Buildbot runs every run); **D6 d** (a harmless deletion is counted).
- No green with the recommended options: a product that lists or marks no kernel function; one whose statements all rest on hand-written worlds; one with a single listed function of that sort; a verdict that reads a world (D2 b or c with D4 c). With D7 b: work that does not fit the number.
- Redundant: O1 on strength in the wide reading, given its narrow reading and O2. No whole objective follows from the others.
- Wording this suggests, as proposals: [wording.md](world-model-O1-O4/wording.md).

## The motivating faults
"2.x": a green and silent run exists with the tool as inventoried. "Proposed": the same with the recommended options, wide, all assumptions. "Excluded by": no tool that meets the objective with that option can be green and silent. N, W: reading; O: D6 counts only the kinds its option names; S: also those in O3's sentence.
| Fault | 2.x | Proposed | Excluded by |
|---|---|---|---|
| zero claims (#334) | yes | none | O1 with D2 b, c; D3 b (W). Not D2 a |
| claimed, no theorem depends on it (#372) | yes | none | W only: O1 with D2 b, c; O1 strength; O2 with D4 b, c. As found, behind a hand-written world: also O2 with D4 c (N), until a world can be tied (Q4) |
| always refuses (#373) | yes | none | O1 with D2 c only |
| lock recorded again (#376) | yes | none | O3, any D6, in S. **In O by no option** |
| drifted list | yes | none | O2 with D4 b, c |
| check cut: in a product / in tauten (#301) | yes | none | O3 with D6 b, c / D6 c only; counted as "changed" |
| removed marker | yes | none | O3 in S; O1 with D3 b (W). **In O by no option** |
| lowered pin | yes | **yes** | **nothing** |
| untested fix dropped | yes | **yes** | **nothing** |
| added: lock recorded in an earlier branch, silent at the release | yes | none | O3 with D5 c (S). Not D5 a, b |

## Limits (what the design allows; all `run Limit_*` in `Interactions.als`, found)
| Limit | Bears on |
|---|---|
| a listed claim fails, the function has another one, the run is green (the failure is printed) | D2 b, c |
| a function meant as a decision, with no refusing value in its type, always gives one answer | D2 c |
| a check declared as a tie passes although the two have parted | D4: a tie must be seen to fail once |
| a loosening made and taken back between two releases is in no list; a first release has no base and does not say so | D5 c |
| two changes look alike, one is weaker; harmless changes are counted; everything is counted and the run is green | D6, D5 |
| a release rests on a run of another commit when the runner is the adopter's own, with a record too | D3, M3, seam 1 |
| tauten checked by the tool built from the commit under test counts nothing; by the released one, none found | D6 c |

Not expressible here: time, memory and real cost (O4 is a count of statements); whether a theorem says enough; whether people read a count; likeness of two texts; adopters' moves between versions; bugs in the rules themselves; D2 d; D1's products without Rust.
## Counterexamples
All are against the objective's or the option's wording, status `not yet run`: no tool as proposed exists. The 2.x rows repeat what #334, #372, #373 and #376 record; they were not replayed here.
## Changes after the first run
None was seen by the owner. (1) M2 also covers a world made by a translator. (2) The two O3 asserts got EveryRunOnBot and HistoryKept, after M1 to M3 gave counterexamples; those stay in `Options.als`. (3) "Zero checked" in D2 b counts statements about a listed function, not any statement. (4) After #301 and #372 were read: DependenceSeen split from M2; the fault "behind a world" added. (5) A command with contradicting premises (D6 d) was empty and was rewritten. Solves: 1275 at scope 3, 572 at scope 4, 540 by the referee; none timed out, was killed by the cap or ended in error (three syntax errors came before the first solve). One early run of the assumption file was stopped by hand because the model had changed, and was run again in full, beside one other run.
## Compared with the held-back failures: for the reviewer. The task named the nine faults, so finding them is weak evidence.
## Status proposed for the charter: none. The objectives stay `proposed`.
