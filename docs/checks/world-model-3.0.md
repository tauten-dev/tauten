# Trial check: tauten 3.0 against O1 to O3 of the charter draft, fourth round
Objective: O1, O2, O3, [charter](../world-charter.md), all `proposed`. It informs an answer and is not one.
**Evidence for:** that the written rules of green, of the count, of the ledger and of publication fit together as stated below, in every small world up to the bound. **Not evidence for:** O1 to O3 of a tool. There is no binary; the engines, the reader and the server are assumed; four named assumptions are not granted by the design as it stands.
**Strength: argued, checked for the worlds listed (up to the bound).**
Rests on:  the copies below, made by hand. `Defs4` is compared with the Lean text on 276 facts by [a test](../../models/relational/tauten-world/correspondence/correspond.py); nothing else is.

| File | What it is | Copies the design at |
|---|---|---|
| `Defs4` | evidence, minimum, green, what was not met, promise, the counted kinds, settled, listed | Lean `30a9845`; the same text at `5dfec48`. **Older than the design**: at `6c39972` a failure has two more forms. The copy that follows it is `Defs.als` in `spec/3.0/model`, on the branch `model/server-correspondence` |
| `Objectives4` | the tool's outputs, and what each ought to be | `Defs4`; pages 4, 6 to 9 at `ead1a11` |
| `Protocol4` | runs, entries, releases and acknowledgements as events | `Defs4`; page 7 at `ead1a11`; the rule of publication, which is no page's yet. At `6c39972` the server is one machine in Lean; its copy is `Server.als` in `spec/3.0/model`, and not this file |
| `World3`, `Judge3` | the ledger, rule by rule | `aa6f635`, **without the three bounds of a promise**; not in the comparison |
| `Stages3`, `Steps3` | pages 11 and 0 | `aa6f635`; not in the comparison. Page 0 was rewritten since (`5dfec48`), and `Steps3` does not follow it |

Tool:      Alloy 6.2.0 through `alloy-capped`, its default solver. The referee was not run in this round. Every command, bound and answer: [results.tsv](world-model-3.0/results.tsv).
Bound:     `Objectives4` 3 of each (4 minimums), and 4 of each; `Protocol4` 3 commits, 3 runs, 9 moments, some with 4, 4 and 10 or 11; `World3` up to 5 commits and 5 runs.
## Why a fourth round
An outside review of the third found that its asserts were too weak, that some checks could not fail, and that the copies differ from Lean. Each finding that it had tested is a command on the model as it stood, in [controls.py](../../models/relational/tauten-world/round3-controls/controls.py). **All reproduce** (52 commands, [answers](world-model-3.0/round3-controls.tsv)). The comparison with Lean fails on the third round's rules in 49 places: bounds, tasks, fresh draws, two kinds in one entry, functions that owe nothing. It has no difference for `Defs4`, and 40 changed words in `Defs4` are each seen.
## What the check says
No counterexample up to the bound, for the design with the changes in the next section:
- a run is green exactly if nothing went wrong, each job has one answer, everything owed is met, and nothing owed is absent;
- what was owed is then true where it was owed; each function that decides has a law that looks at it and was met, or a claim that is printed as waived or structural;
- the words, the list of what was left out and both counts are exactly what the records and the two commits give, by kind;
- a release lists what it lost against the last one; refuted code, or an obligation not met, is not released in silence unless the owner read it on that code.

Each of 25 clauses was taken out alone, and each gives a counterexample. The cheats:

| Tool | Rejected by |
|---|---|
| always red, and honest otherwise | green, which is now an equivalence. The charter's O1 alone accepts it (D8) |
| counts everything | the exact count. The charter's O3 alone accepts it (D9) |
| ignores errors, conflicts and refutations, says nothing, prints everything | green, words, left out. The third round accepted it |
| green on any record; calls everything verified; does nothing; always green; releases without a list | at least one each |
## What the design has to change
1. **Publication, and what it is counted against.** The first wording (the latest release of its line; for a new line, the latest of all) depends on the order of publication, and a second outside review got round it by building an old release again (`Rebuilt`). It fails without a rebuild too (`Late`, `Late_line`). The wording with none found, up to 5 commits and 5 runs (`Tips_*`): a *tip* of a set of releases is one that no other in the set has behind it. A release is counted against the tips of what it has behind it; the tips of the line of each of those; the tips of the line it names; and, if that line is new or nothing is behind it, the tips of all. With no release at all, against the empty manifest. A commit that a release has behind it, or that is one, is not released. All is computed again at publication. Each part taken out gives a trace. A run is published once, from a green end (`State_*`).
2. **An entry is written when its record is admitted** (`In_flight`), **the check and the publication are one step** (`Two_steps`), **and the server ends every run** (`No_record`). The last two are proposed.
3. **A word over a failed tie.** Page 8.5 prints a strength where every file is tied. If the tie fails, the run is red and the word still stands. Proposed: every file under it is tied, and no tie among them failed (`Without_SaysPassed`).
## The assumptions that were not granted
Each dropped alone, and all together (`Drop_*`). Together, every assert fails.

| Assumption | What appears without it | Proposal |
|---|---|---|
| no law of a graded function is idle | a green function whose laws do not look at it | **Replaced.** "Some law looks at it" is enough. A control: a grade needs one mutant that a law killed; with none, it is not a grade |
| a tie sees the drift there is | a green, and a word, over a text that differs | **A limit.** It is confined to tied files whose tie saw nothing (`Tie_only`). Generated files are compared byte for byte and do not need it; for the others the result should say "compared by a tie" |
| the candidate's pin is a 3.0 | green, words and lists are whatever that tool puts out; the count is not, since the base's tool makes it | **A control.** The server runs only digests of released tautens. The first release with another tool lists the pin (`Pin_listed`), the next one does not (`Pin_later`) |
| the repository shows where the change began | a loosening against the main branch is not counted | **A control.** The server takes the last commit of main that it qualified, and the candidate has to have it behind. The count against the last release does not need it (`History_last`) |
| no release between the run and the tag | a list against an older release | **Repaired** by A15 (`GateBase`) |

Still assumed: engines right (T6), reader right (T2), the store and the server right (T12), one meaning for a hash (T11).
**Who acknowledges (A16).** If an agent can, refuted code is released unread (`Anybody_acks`). No rule of the server tells the two apart.
## The open question
A minimum that was made stronger after an obligation was not met: **"weakened or incomparable"**, as Lean has it, and not "differs". The release is silent (`Stronger`), and the old minimum was met in it (`Stronger_is_met`, none found), so there is nothing to read.
## Repaired, and what stays from the third round
Of the checks that could not fail: W3 now names its assumption; quiet progress is asked at 4, 5 and 6 configurations, and of a kernel that waits and one that loses a request; noise is asked of whole histories (`No_noise`); the release is compared with the two commits. "No kind dropped unlisted" is gone, and `S_repaired` stays as a check of wording only. The ledger has exactly the design's rules (`design`), each with a run without it; two switches that did nothing and the rejected rule are named there.
The limits of the ledger (#464) stay, as do the findings on a new version that is wrong (`Stages3`). `Objectives3` is taken out; `Objectives4` replaces it.
## Where the comparison lives
In `spec/3.0/model`, as a part of `spec/3.0/check.sh` (#464), on the branch `model/server-correspondence`. There the server is copied as the machine that Lean has at `6c39972`: the same state, the same six events, and a switch for each field of `Rules`. The definitions are compared on the same cases as here, with the new failures, and the machine step by step on the same events. `Protocol4` stays as the record of how the wording of the bases was found. Its switches that have no field in `Rules`: `OneStep` (one step by construction), `OwnersAck` (Lean has no actor), `FreshList` (the count is computed again in any case), and the rejected wordings `FreshBook`, `LatestBehind`, `FirstHasBase`, `LineFits`.
## Not done
Tests that no claim names; identity and admission of cached records (tier c reads caches); O4 with budgets and a growing ledger; coming to rest, and durability; the ranking of strengths; a comparison with Lean for `World3`, `Stages3` and `Steps3`. In `Protocol4` all counterexamples to one claim in one run are admitted at one moment.
One author wrote the copies, the asserts and the cheats. Changes after a first run: [changes.md](world-model-3.0/changes.md). Status proposed for the charter: none.
