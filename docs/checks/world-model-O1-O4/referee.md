# What the referee measured

Part of the [trial check](../world-model-O1-O4.md). Referee 4, from an empty cache, default solver. Findings and dead clauses are in `referee.json`, as printed.
The referee changes clauses of the root file only. It never changed a clause of a file that the root opens.

| Model | Phases | Solves | Clauses | Dead | Asserts that pass / of these without the root's own facts | Inconclusive |
|---|---|---|---|---|---|---|
| `TautenWorld` | all phases | 1982 | 154 | 68 | 6 / 0 | 0 |
| `Architecture, A3_Aside_Owed` | one assert; semantic and conjuncts skipped | 203 | 115 | 59 | 1 / 0 | 0 |
| `Architecture, A3_Green_Owed` | one assert; semantic and conjuncts skipped | 216 | 115 | 56 | 1 / 0 | 0 |
| `VerdictLaws` | all phases | 128 | 10 | 1 | 11 / 7 | 0 |
| `Stages` | all phases | 74 | 30 | 1 | 2 / 2 | 0 |
| `Steps` | all phases | 165 | 52 | 1 | 2 / 0 | 0 |
| `Options` | parser, base, no-facts, self-check only | 168 | 8 | - | 40 / 40 | 0 |
| `Assumptions` | parser, base, no-facts, self-check only | 138 | 9 | - | 29 / 29 | 0 |
| `Interactions` | parser, base, no-facts, self-check only | 58 | 30 | - | 3 / 3 | 0 |
| `Faults` | parser, base, no-facts, self-check only | 434 | 132 | - | 45 / 45 | 0 |
| `Regressions` | parser, base, no-facts, self-check only | 41 | 22 | - | 10 / 10 | 0 |

## How to read it
- `TautenWorld`: each of the six asserts fails when the facts are taken away, each has clauses without which it fails (8 to 18), and no clause of a core implies its assert. Two cores have one clause that restates a part of the assert: `seenAnswered#1`, the definition of "answered", in `Green_Honest` and `Aside_Printed`. 68 of 154 clauses are dead for these six asserts. They describe the shape of the world, the tool of 2.x, the actors' moves and fixed options, which the other files use; no measurement shows here that each of them is needed there.
- `Architecture`: only two of its asserts were measured with changed clauses, one run each. 54 clauses are dead for both; those of the ratchet and of Theorem N are needed by asserts that were **not** measured. A third run (`A3_Counted_Seen`) was stopped by hand before it gave a result.
- `VerdictLaws`, `Stages`: these files define functions and have next to no facts, so "holds without facts" is what one expects: the law follows from the definition. For the two forms of Theorem S in `Stages` that pass it also says that they come close to restating the definition of agreement.
- `Steps`: `W3` holds by the definition of a run alone. That is the page's point, and a weak check.
- `Options`, `Assumptions`, `Interactions`, `Faults`, `Regressions`: the facts they rest on are in the files they open. "Holds without the root's own facts" says nothing about them, and the kill matrix was not run.
- Every finding "check has a counterexample" and "run is UNSAT" is one that is meant.
