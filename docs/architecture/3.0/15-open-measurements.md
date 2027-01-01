# 15 What waits for a measurement, and where this differs from the model

Map: [3.0](../3.0.md).

## What waits for which measurement

The design takes a position on each of these. The measurement can overturn the position; the column "if it fails" says what the design does then. In no case is the answer to drop an obligation.

| Open point | The position | The measurement | If it fails |
|---|---|---|---|
| the engines for all inputs | Verus gives `verified` and is the default; the Lean route gives `proved` and is owed for tauten's own kernels | four measurements (wiki 4.2): two more kernels, one by another builder with no existing proof; twenty runs under load and on two versions of the verifier; witnesses compared with the compiled answers; V1 to V6 of the verdict kernel in both engines | stated per measurement: back to the Lean route as default; `verified` kept as a search aid only; the toolchain dropped; Verus dropped |
| how far the explorer reaches on the full default world | far enough for the required shape. Measured on a reduced world (one link, no kept files): depth 8, 1.48 million states, 7.4 s | the same trial on the derived world of the directory capability, with and without one assumption: depth reached in 10 min | an abstract world with a tie (wiki 5.6); the claim stays, its cost moves to the author |
| what Rule I costs an adopter | the sequencing in a shell is about as many lines as kernel states as it was as shell code (268 lines for one protocol, as a copy) | run the query of Rule I4 over the 2.x facts of each adopter: count effectful call sites reachable from another | none: the rule stays; the count is the size of each adopter's move |
| determination outside the trial's route | most decisions are determined by a short characterisation, provable automatically | repeat the trial's count (480 of 649) with the engine chosen in decision 1, on two adopters | the grade falls to `mutants` for those functions; witnesses are replayed |
| mutants per function and witness replay time | one instrumented build, microseconds per mutant | count mutants under the operator list on one adopter's kernel; run the build | the fallback of wiki 12.4: branch coverage by cases, printed as `outcomes` |
| the reader with instances | within tier a's budget | time the reader on the three largest adopters, from nothing and after an edit to one crate | per-crate summaries of instance effects, computed once per dependency |
| Rule B on real code | the number of `plain` marks an adopter needs is small enough to read | run Rule B over the three largest adopters' public signatures; count boundary types that are bare | the rule stays; the count tells the owner what the first manifest of each adopter will look like |
| closed-world resolution of indirect calls | few calls outside kernel-shape functions end as `unknown` | count indirect call sites and their target sets on the same three | more catalog entries for callback-taking functions |
| the entry tests' running time | under 2 min | run them once they exist | they move from tier c to d for the slow ones; B4 stays before every merge of tauten |
| replay | 0.2 to 0.6 s per sequence, measured on one adopter's protocol | replay the staged write's 2.x failure-point tests through a sandbox | fewer traces at tier c; all at d |

Two of these are not formalities. Nothing measured says that exhaustive exploration of the **full** hostile file-system model reaches the required shape, and nothing measured says an agent can live with Rule B. The design commits to both and names the first measurement that could refute each.

## Where this differs from tauten's own world model

tauten's charter has a relational model ([#404](https://github.com/tauten-dev/tauten/pull/404)). Parts 6 to 8 do not agree with it in these places. The model is not wrong in them; it was written before this design and models 2.x's shape.

| In the model | In this design | Consequence for the model |
|---|---|---|
| three strengths: proved, checked, not tied | evidence is a coverage with assumptions, partially ordered, with four labels for laws and world claims that held, and `analysed` for rule claims; "not tied" is a state of a file or of a claim, not a strength | the model's order is a coarsening; an assertion that holds for three values should be checked to hold for a partial order |
| the known functions are those marked or claimed | every function of a crate with the empty budget is a subject | the model's amendment about a listed function named in the result becomes unnecessary |
| a lock in the repository, compared with a seen shape | a derived manifest; the base on the server; the comparison by the base's tool | the model's assumption that history is kept is replaced by T12 |
| a change is what the tool sees, and that excludes a lowered pin and a dropped fix | the pin is an entry, so the first is seen; the second is seen only where an entry test pins the fix | the model's amendment that counts the pin is adopted; its finding about the dropped fix stands and is listed in [the fault map](14-fault-map.md) |
| the base is the fork point and the last release | the same, with two counts | none |
| an assumption that dependence is seen | replaced by rule NV and the adequacy grade | the assumption can be dropped if the model gains determination |
| no assertion that the verdict is monotone | V1 to V6 | the model should gain the corresponding assertions; then its counterexamples, replayed on the tool, are the tie of part 8 |
| the fourth objective counts statements | it is the four tier budgets in seconds | the objective's draft text needs the numbers |
| every run is on the build server | tiers a to c run anywhere and say so; only d qualifies | the assumption becomes "every **release** is qualified on the server" |
