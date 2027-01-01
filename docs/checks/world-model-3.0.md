# Trial check: tauten 3.0 after its rewrite, against O1 to O3 of the charter draft
Objective: O1, O2, O3, [charter](../world-charter.md), all `proposed`. A trial of the wording; it informs an answer and is not one.
Rests on:  the definitions of `spec/3.0/lean/Spec3` at `aa6f635` (unchanged at `ca3db22`, but for the seed of a sampler), and wiki pages 6 to 12. Each Alloy definition names the Lean definition that it copies. The copy was made by hand, and no tool compares the two.
Inputs:    `Judge3`, `Objectives3`, `World3`, `Stages3`, `Steps3` in `models/relational/tauten-world/`; every command and answer in [results.tsv](world-model-3.0/results.tsv). No binary was run: there is none.
Tool:      Alloy 6.2.0 through `alloy-capped`, its default solver; referee 4.
Bound:     `Objectives3` scope 3, and 4 for the eight asserts; `World3` 3 to 5 commits and 3 to 5 runs with 4 of each other set, stated at each command; `Stages3` 4, and 5 for the answers "none"; `Steps3` as written there.
**Strength: argued, checked for the worlds listed (up to the bound).** The report on [the design before the rewrite](world-model-O1-O4.md) stays as it was.
## What the check says
Read as the design reads them, O1 and O3 have no counterexample up to the bound, if all ten assumptions below are granted. O2 has none where "printed as not tied" is enough. As the charter words them, four sentences do:
1. **Green with nothing checked.** One structural claim is enough for "something was owed" (V3). `Worded_checked`.
2. **Functions that owe nothing are not named.** A result says how many claims are structural only (6.9), not which functions have no claim. `Rest_O1_left_out__PrintsPlain`, `Worded_green`.
3. **A statement keeps its strength where the text that it rests on is not tied, and differs.** The result names the text and still says "verified". O2 says that it is then never counted as checked. `Worded_source`.
4. **A law that does not look at its function is called verified** where no grade is owed. `Worded_strength`.
## What each pass rests on
Each part was taken out alone, scope 3. Listed: the parts without which a counterexample appears. The search bound is the third thing that every line rests on.

| Assert | Clauses of the design | Assumptions |
|---|---|---|
| O1, green | something is owed; the minimum is met; a law and a grade are derived | engines right; reader right; **a grade that held means that no law of the function is idle**; the candidate's pin is a 3.0 |
| O1, strength | a strength is copied from the records | engines right; the pin is a 3.0 |
| O1, left out | relaxations, untied files **and functions without a claim** are printed (the last is in no page) | reader right; the pin is a 3.0 |
| O2, tied or printed | untied files are printed | a tie sees the drift there is; the pin is a 3.0 |
| O3, in a run | entries for promises, relaxations, ties, what was shown, the pin; two bases | equal hash, equal text; **the repository shows where the change began**; the store is right |
| O3, at a release | the same without "shown"; a release needs a green | equal hash; the store; **no release between the run and the tag**; the server ran the released commit |
| a faultless tree is green (not in the charter) | none alone | reader right; the pin is a 3.0 |
| nothing looser, nothing counted (not in the charter) | none alone | where the change began; the store |

None of these assumptions is signed. Of the charter's own, M2 covers the engines and hashes, M3 the store and the server. In bold, and the pin: in no row of T1 to T14 as such. "No error", "every job concluded", "no conflict" and "not refuted" are not needed for O1 here: if engines are right, a met minimum is already true. They protect against wrong engines, which this row does not ask.
## The cheapest cheats
Run on the same worlds; listed is every assert with a run that rejects the tool.

| Tool | Rejected by |
|---|---|
| does nothing: no colour, no text, no count | left out; O3 in a run; useful |
| always red, and prints everything | **only "a faultless tree is green", which is not in the charter** |
| always green, says nothing | green; left out; O2; O3 twice |
| green when any record exists | green; O2 |
| calls everything verified | strength |
| counts everything | **only "nothing looser, nothing counted", which is not in the charter** |

So the charter's three objectives accept a tool that is never green. Two companions are proposed there, unanswered: D8 and D9.
For the stages: a new version that knows no claim passes B1 and B2 alone, and is refused by B3, B4 and B5; one that is always red passes B1 alone.
## A red that is forgotten, and the ledger
In the definitions as they are, two disagreements of the old design remain: a run is repeated on a fresh draw until it is green (`A_off`), and a refuted law is removed on its branch (`B_off`), both with a count of 0. A ledger of what runs did not see met is a **proposal**, in `World3`, rule by rule; each rule has a run that shows what it stops.
With all of them, and with merges: no counterexample, up to 5 commits and 5 runs, to "an obligation that a server run did not see met is not followed by a release with a count of 0 in which that function has the same code under the same name and the obligation was dropped or changed, unless the refuted code was in a commit whose list the owner acknowledged".
Limits, each with a trace: a law that no server run saw; a claim that was met in a run that was red for another reason; the refuted code under a new name while the old name gets other code; an author who mends a wrong law is counted; a branch without the function lists the entry once.
## What became of the old disagreements
| Before | Now |
|---|---|
| A1, A2 a red forgotten, a refuted law removed | remain; closed by the proposed ledger only |
| A3 the green is the pinned tool's word | remains; the pin is counted, and the green is not marked |
| A4 to A7: emptied content, a proof that became a sample, a reworded assumption | now entries: counted. The content of a test that no claim names was not modelled again. A7, a fix without a test, is a stated limit of page 7 |
| B1, B2, B3, B5: history, store, a release between, a tie's sight | each still needed, see the table above. B4, B6: not modelled again |
| C1 to C8 | repaired in Lean. Here: the eight ways are used as defined; the repaired Theorem S has none found, the old sentence still fails (`S_as_it_was`). C5, C6, C8: not modelled again |
| C9 nothing starts after an event; C10 a waiting kernel never ends | closed: none found (`Steps3`, `Start_when_off`). C10: still so for the old sentence; page 5 has another sentence now, not modelled |
| D1, D2 agreement refuses nothing, or misses a dropped kind | changed: B3 refuses some tool that no other check does; a dropped kind has to be listed. D3, D4, D5 (a wrong tool after a right one; let through by listing; the first release) remain |
## Referee, and limits
Referee 4: self-check ok, nothing inconclusive. `Steps3` (226 solves) and `Stages3` (103) in full: `core-size<=3` on the three asserts of `Steps3`, `holds-without-facts` and `core-empty` on the two of `Stages3`, so those two follow from the definitions alone. `Objectives3` (322): parser, base answers and self-check only; the parts taken out above do the work of its kill matrix. `World3`: not run, for its cost; each rule taken out does that work there too.
One author wrote the copy, the asserts and the cheats, and knew the old findings. What "weaker" means for what was shown is the design's own definition, on both sides of the assert. Not modelled: tiers a and b, caches, budgets, products' worlds, O4.
Asserts changed after a failing run: [changes.md](world-model-3.0/changes.md). Status proposed for the charter: none.
