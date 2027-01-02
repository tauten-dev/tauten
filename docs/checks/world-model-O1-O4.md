# Trial check: the world of tauten, O1 to O4 (charter draft, unsigned), and 3.0 as drawn
**The 3.0 of this report is the design before its rewrite (`7f12dd5`).** The design after it has its own report: [world-model-3.0.md](world-model-3.0.md).

Objective: O1, O2, O3 and the drafted O4, [charter](../world-charter.md) at `90e01a5`, all `proposed`. A trial of the wording: it informs an answer and is not one.
Rests on:  no answered row. D2 to D7 are parameters; M1 to M3; and the assumptions named with each result. For 3.0: draft pull request #406 at `7f12dd5`, wiki pages 0, 4 to 12, as they are written, not as they may be repaired.
Names:     of the charter's section 1, the actors and what they write; one run of a check, its result, the build server, releases, products. Not: Join; Construct beyond markers; the single verbs; real prose, people reading, time.
Inputs:    `models/relational/tauten-world/*.als`; SHA-256, and the answer of every command, in [raw](world-model-O1-O4/). No binary was run.

Written by:  an implementing agent; second version, after an independent critique of the first. Packet: charter, inventory, the architecture, the critique. Not blind.
Tool:        Alloy 6.2.0 through `alloy-capped`, its default solver; referee 4. Command: `alloy-capped exec -f -t none -o DIR FILE.als`.
Bound:       scope 3 (4 for `VerdictLaws`, `Stages`), exact counts where a file says so. Every "none found" was run again at one more, and those of `TautenWorld`, `Architecture`, `VerdictLaws`, `Stages`, `Steps`, `Regressions` at two more; column by column in `results.tsv`. Not settled at two more: `A3_Listed_Seen`, stopped by hand after 20 minutes.
**Strength: argued, checked for the worlds listed (up to the bound).** A model of two drafts; it says nothing about the shipped tool.

## What the check says
Under the charter's own M1 to M3, **no** objective O1 to O3 is free of a counterexample, for any option, and the recommended options are no exception. With the assumptions named in [options.md](world-model-O1-O4/options.md) none was found for the recommended options; each assumption named there is needed.
3.0 settles most of the open rows, and a lowered pin is counted. As it is written it also has greens that say less than they seem to. The next section is the finding.

## Where the architecture and the model disagree
Each told as a story, with its run, in [disagreements.md](world-model-O1-O4/disagreements.md). By weight:
1. **A red result is forgotten.** At tier d the sampler draws fresh inputs and nothing keeps a refutation: qualify the same commit again until it is green. Count 0.
2. **A refuted law can be taken out on the branch**; neither base of the count ever had it. Count 0.
3. **The verdict comes from the tool the candidate pins.** Another tool's green is a green with one line about the pin.
4. **Both bases lean on what no page lists**: that the repository shows where the branch began, that that commit was qualified, and that no release came between the run and the tag.
5. **A check emptied of its content, and a proof that became a sample, are not entries.** Count 0. The first holds for tauten's own entry tests too.
6. **Sentences false as worded**: V2 and V3 contradict each other where nothing is owed; the six laws do not say which function the verdict is; Theorem N misses seven ways; Theorem S, Q2, Principle N and R1's sentence on assumptions.
7. **The stages**: agreement on tauten's own source refuses nothing that the two greens do not, and no agreement sees a kind of claim that was dropped.
8. **#372** is closed for decisions only.

## 3.0 against each objective and fault
"M": under M1 to M3 only. "All": under every assumption except that no world can be tied. "silent": a green that does not say so exists.

| Asked of the server's results | M | All |
|---|---|---|
| O1 green, as worded / for what is owed | fails | fails (functions that owe no law) / none found |
| O1 strength, wide / the statement is true, on texts that agree | fails | fails (an empty law) / none found |
| O1 left out is printed, as worded / for what is owed | fails | fails (functions that owe no law) / none found |
| O2 verdict, as worded / tied or printed | fails | fails (untied, counted) / none found |
| O3 in a run and at a release | fails | fails for a check's content, a reached strength, a dropped fix / none found for the other six kinds |
| every release on a green tier-d run of its commit | none found | none found |
| V1, V3 to V6 (no assumption) | | none found; V2, Q1 fail |
| Theorem N / R1 without its words on assumptions | | fails / none found |
| a wrong tauten is released, all stage checks on | | yes, also after a right one |

The nine faults and the new ones, for 2.x, the charter's tool and 3.0 in the same two columns: [faults.md](world-model-O1-O4/faults.md). Under all assumptions 3.0 still has a silent green for: a dropped fix without a test; a check cut, in a product or in tauten; a product whose functions owe no law (#334), and a plain function beside a proved law (#301); #372 where the called function is no decision; a lowered pin is counted, and its green is the other tool's word.

## Referee
Version 4, empty cache, 3,607 solves; self-check ok, nothing inconclusive ([referee.md](world-model-O1-O4/referee.md)). In full on `TautenWorld`, `VerdictLaws`, `Stages`, `Steps`. On two asserts of `Architecture`, `--only-assert NAME --skip-semantic --skip-conjuncts`. On the other five `--skip-kill --skip-core --skip-conjuncts --skip-semantic`: parser, base answers and self-check, and no measure of strength.
Each main assert fails without the facts; 68 of 154 clauses of `TautenWorld` are dead for the six. `assert Green_Honest: core-partly-restates-assert: 1 of 16 clauses`; `assert Aside_Printed: core-partly-restates-assert: 1 of 8 clauses`.

## Limits (`run Limit_*`, `Limit3_*` in `Interactions.als`, all found)
The charter: met by a tool that is never green; a listed claim may fail in a green run; a meant decision no type shows; a tie that is only declared; a loosening taken back between releases; drifted lists no longer read; more is counted than is loosened. 3.0: a law that restates nothing is proved; a function that owes nothing is not named; local runs count nothing; the first release is listed once.
Not expressible here: time and cost (O4 is a number of statements); whether a law is a good one; whether people read a count; mutants that are all equivalent, and observations coarser than identity; the coverage of a sample; durability and power loss; the compiler, catalog and effects (T1, T3 to T5, T7, T9, T10, T13, T14); D2 d, D6 d as a tool; products without Rust. #407 is said in `Steps.als`: under the six rules a move falls between a decision and its effect, in one step it cannot.
Identity is a model's: a renamed function or statement is another one.
## Counterexamples
All are against a wording or a page; status `not yet run`: no such tool exists. The 2.x rows repeat what the issues record; not replayed here.
## Changes after the first run
Listed in [changes.md](world-model-O1-O4/changes.md): four asserts, four parts of the model, one vacuity found and closed.
## Compared with the held-back failures: for the reviewer. The tasks named the faults and many of the critique's findings.
## Status proposed for the charter: none. The objectives stay `proposed`.
