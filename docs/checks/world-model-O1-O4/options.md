# Every option, against the charter's tool and against 3.0

Part of the [trial check](../world-model-O1-O4.md): a model of drafts, argued, checked for the worlds listed.
Commands: `Options.als`, `Assumptions.als`, `Interactions.als`, `Architecture.als`. "None" is "no counterexample found up to the bound".

Under the charter's own M1 to M3 **every** option of every row has a counterexample. The column "needs" is a set that is enough, and from which none can be left out.
As inventoried, 2.x has a counterexample for every option of every row, with every assumption on. Green was reachable with every option of D2 to D6, in both readings (30 runs).

| Row | The charter's tool, every assumption on | Needs | What 3.0 takes |
|---|---|---|---|
| O1 with D2 a, b, c | none | `PrintedByTool`, M1, M2, `CaseSeen`; wide: `DependenceSeen` | **more than c**: every function with a branch, a loop or a call, marked or not; every outcome of a decision, not only "yes" |
| O1, the word for a strength | none | `PrintedByTool`, M1, M2, `DependenceSeen`, `RestsSeen`, `PartSeen`, `TieCatches` | its own scale: an evidence with coverage and assumptions |
| O1 with D3 a | none for green runs, if the run compares the file with what it found; **counterexample** for a red one, which the file need not describe | as b | |
| O1 with D3 b, c | none | `PrintedByTool`, M1, M2, `DependenceSeen` | **c**: the tree's hash in the result; the server stores it under the commit |
| O2 with D4 a, b, c | none | as the word for a strength | **c for a statement** (not tied, so "stated"); **none of them for the verdict**: an untied file is counted and green stands |
| O3 with D5 a, b | none for the option's own base; **counterexample** against the last release | as c | |
| O3 with D5 c, in a run | none | `PrintedByTool`, M2, `StoreKept`, `HistoryKept`, `HashesDiffer` | **c**, with the base's manifest on the server and the base's tool comparing |
| O3 with D5 c, at a release | none | M2, M3, `ReleaseOnBot`, `StoreKept`, `NoReleaseBetween`, `HistoryKept`, `HashesDiffer` | the same; the second and third are in part rules of its server |
| O3 with D6 a, b, c | none for the kinds the option names; **counterexample** against O3's own sentence for a and b, and for c as it is worded (no locks, no markers) | as D5 c | **wider than c**: statements, subjects, files, the pin, the gate, the charter's sentences; **narrower in two kinds**: a check that is emptied, a strength that falls above its minimum |
| O3 with D6 d | **counterexample**: a harmless deletion counts as a harmful one does | nothing helps | "incomparable", shown and not judged |
| O4 (D7) | a, c: no number, so no assert. b: the tool as modelled has no limit, so it passes any number (`P_O4_two__all`) | | **b**: four budgets, proposed; over budget is red. Seconds cannot be said here |

Wherever `PrintedByTool` stands, M3 with "every result that is read comes from the build server" does as well (`C_*__server`).

## 3.0: the part of each objective that has no counterexample
For what its server makes. The parts that fail are in [disagreements.md](disagreements.md).

| Assert | Needs, and no more |
|---|---|
| green: every function that owes a law is answered for or waived; every decision has its "yes"; every law that is there was established | M1 (T2), M2 (T6), M3 (T12), `DependenceSeen`, `CaseSeen`, `OneProgram` (join 1), `PolicyFloor` |
| a strong word is for a true statement, on texts that agree | M1, M2, M3, `OneProgram`, `RestsSeen`, `PartSeen`, `TieCatches` |
| what was left out is in the result | M1, M2, M3, `DependenceSeen`, `OneProgram` |
| a file is tied, or printed | M1, M2, M3, `PartSeen`, `TieCatches` |
| the count: relaxations, persisted shape, statements, the pin, ties, subjects | M1, M3, `StoreKept` (T12), `HistoryKept`, `ForkStored`, `KindsKnown`, `HashesDiffer` (T11) |
| the list at a release, for the same kinds | the same and `NoReleaseBetween` |
| every release rests on a green run of tier d on its commit | M3 |
| Theorem N, with its gaps taken out | M1, `HashesDiffer`, `Stable` |
| R1, without its sentence on assumptions | M1, M2, M3, `HashesDiffer`, `KindsKnown`, `PolicyFloor` |

M1, M2 and M3 stand for T2, T6 (with the adapters of T8) and T12. T1, T3, T4, T5, T7, T9, T10, T13 and T14 have no counterpart here: the model has no compiler, catalog, unsafe code, rule engine, allocation or file system.

## Options against each other
1. **D2 b or c: no green for a product that marks or lists no kernel function** (`NoKernel_*`). In 3.0 there is a green for it.
2. **D2 b or c with D4 c, while no world can be tied (#357): no green** for a product whose statements all rest on hand-written worlds (`OnlyWorlds_*`), for a verdict that reads one (`ReadsWorld_*`), or for one listed function of that sort unless it is waived (`OneWorldFn_*`). Once a world can be tied the first has a green.
3. **D2 c, wide: no green with any function, kernel or not, whose type can refuse and that never says yes**, unless it is waived (`PlainRefuser_*`).
4. **D7 b with D2 b or c**: two listed functions with separate statements and room for one: no green (`Cost_1_*`).
5. **Redundant.** O1 on strength, wide, follows from its narrow reading with O2's half on strength, with D4 (c) and not with (b) (`Implied_strengthN_*`). "Green", wide, follows from its narrow reading with O2's half on the verdict, with D2 (b) and not with (c) (`Implied_greenN_*`). No whole objective follows from the others. D2 (b) does not contain (a).
