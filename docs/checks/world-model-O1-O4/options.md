# Every option, and the options against each other

Part of the [trial check](../world-model-O1-O4.md): a model of a draft charter, argued, checked for the
worlds listed. Commands: `Options.als`, `Assumptions.als`, `Interactions.als`.

## Options (tool as proposed, each option with its own tool)
"None" is "no counterexample found up to the bound". Green was reachable for every option of D2 to D6, in both readings (30 runs). As inventoried, every option of every row has a counterexample.

| Row | Under M1 to M3 and DependenceSeen | Needs at least |
|---|---|---|
| O1 with D2 a, b, c | none | M1, M2; and DependenceSeen in the wide reading |
| O1 with D3 a | **counterexample**: the agent leaves the exemption out of the repository file | no assumption helps |
| O1 with D3 b / c | none / **counterexample**: an adopter's own runner prints the record of another commit | b: M2 (wide: M1, M2, DependenceSeen). c: also M3 and EveryRunOnBot |
| O2 with D4 a, b, c | none | M1, M2; wide: DependenceSeen |
| O3 with D5 a, b | **counterexample**: the agent rewrites the history; the branch has no visible start; nothing is counted | HistoryKept |
| O3 with D5 c | **counterexample**: the same, for its half "where the branch left main" | M3, EveryRunOnBot, HistoryKept; the half "since the last release" needs no HistoryKept |
| O3 with D6 a, b, c | as D5 c; with all assumptions none. D6 d: **counterexample**, a check that killed nothing is deleted and counted | as D5 c |
| O4 (D7) | a and c: no number, so no assert. b: the tool as proposed has no limit, so it passes any number | — |

Not in the charter: **DependenceSeen** (what a run reports as "this theorem depends on this function" is so; #301 says a broken proof is not that), **EveryRunOnBot**, **HistoryKept** (the repository shows the history as it was), **WorldsNotTied** (Q4 as of today).

## Options against each other
1. **D2 b or c: no green for a product that marks or lists no kernel function** (`NoKernel_*`), though it uses only the rules.
2. **D2 b or c with D4 c: no green for a product whose statements rest on hand-written worlds** (`OnlyWorlds_*`), nor when one listed function has only such statements (`OneWorldFn_*`), nor when a verdict reads a world (`ReadsWorld_*`). With D4 b all are reachable. 136 rows of seven products rest on Lean models written by hand (brief, section 4).
3. **D7 b with D2 b or c**: two listed functions with separate statements and room for one: no green (`Cost_1_*`). Under D2 a green stays, with nothing said.
4. **Redundant**: O1 on strength in the wide reading follows from its narrow reading with O2 (`Implied_O1strengthN_O2_gives_W`); "matched with the source" in D2 b gives O2's demand that listed functions exist. No whole objective follows from the others. D2 b does not contain D2 a.
