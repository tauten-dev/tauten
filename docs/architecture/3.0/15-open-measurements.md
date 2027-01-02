<!-- converted -->
# 15 What waits for a measurement, and where this differs from the model

Map: [3.0](../3.0.md).

## What waits for which measurement

The design takes a position on each of these, and a measurement can overturn it. The last column says what the design does then. In no case is the answer to drop an obligation.

| Open point | The position | The measurement | If it fails |
|---|---|---|---|
| the engines for all inputs ([#378](https://github.com/tauten-dev/tauten/issues/378)) | Verus gives `verified` and is the default; the Lean route gives `proved` and is owed for tauten's own kernels | the four of [part 4](04-laws.md): two more kernels, one by another builder with no existing proof; twenty runs under load and on two versions of the verifier; witnesses compared with the compiled answers; the laws of the verdict kernel in both engines | stated for each there: back to the Lean route as default; `verified` kept as a help in searching only; the toolchain dropped; the second engine dropped |
| how far the explorer reaches on the full default world ([#458](https://github.com/tauten-dev/tauten/issues/458)) | far enough for the required shape. Measured on a reduced world with one link and no kept files: depth 8, 1.48 million states, 7.4 s | the same trial on the default world of the directory capability, with one assumption and without: the depth reached in 10 min | an abstract world with a tie ([wiki 5.6](../../wiki/3.0/3.0-05-World.md)); the claim stays, its cost moves to the author |
| what each tier takes ([#458](https://github.com/tauten-dev/tauten/issues/458)) | the four budgets of [part 12](12-tiers-and-cost.md). The last tier reads no record of an earlier run | every row of the table in wiki 12.8 that says "estimate", on the first product | a run past its time has no verdict, so the owner sets that one number again |
| the ledger of obligations that were not met ([row 13](16-decisions.md)) | each mended entry is one more job at the last two tiers, and there are few | count the entries and their time over the first months of a product | entries are acknowledged more often, or the budget of the tier grows by an entry |
| what the order of effects in the kernel costs an adopter | about as many lines as it was in the shell. Measured on the smallest example, written twice: 190 lines with a kernel against 78 without | over the facts of 2.x of each adopter, count the call sites with an effect that another one leads to | none: the rule stays, and the count is the size of each adopter's move |
| determination outside the trial | most decisions are determined by a short law, and a tool can show it | repeat the trial's count, 480 of 649, with the engine of the first row, on two adopters | the grade falls to `mutants` for those functions, and witnesses are run again |
| changed copies of a function, and the time to run witnesses on them | one build, then microseconds for each copy | count the copies under the operator list on one adopter's kernel, and run the build | branches covered by cases, printed as `outcomes` |
| the reader with instances | within the budget of the first tier | time the reader on the three largest adopters, from nothing and after an edit to one crate | a summary of effects for each crate, computed once for each dependency |
| **answers that hide a decision** ([#451](https://github.com/tauten-dev/tauten/issues/451)) | none is taken | count, in the kernels of the adopters, answers that are a number, a collection or a type inside itself | see [the decisions](16-decisions.md): refuse them if they are few |
| **values with nothing to state** ([#447](https://github.com/tauten-dev/tauten/issues/447)) | a type of the library for raw values, and their number printed. In the three example products 1 of 8 positions where values come in | the same count on the three largest adopters | a bare value is allowed at such a position, and counted |
| the kernels inside the fragment ([#445](https://github.com/tauten-dev/tauten/issues/445)) | a kernel can be written with listed functions only. Measured, in `spec/3.0/fragment/reached.txt`: about a third of the functions that the three example kernels call are not listed, and all of those are in the kernel of the tool | `attacks/reached.sh` on a kernel of each adopter | the list grows by review, one line at a time, each with a program that tries it. **Step 0** ([#532](https://github.com/tauten-dev/tauten/issues/532)) decides for each function that is not listed today whether it can be, or whether the kernel does without it. One that can be neither opens the fragment again, before step 2 |
| **honest programs that a rule refuses** ([row 20](16-decisions.md)) | few. What does not resolve, what is past a limit, and a law that branches on the answer are refused | over the kernels of the first products: each refusal with its reason, and how many of them are of code that is right | the dependence through a branch is computed, and that refusal goes |
| calls through values | few end as `unknown` outside kernels | count them and their possible targets on the three largest adopters | more lines for functions that take a callback |
| the entry tests' running time | under 2 min | run them once they exist | the slow ones move from tier c to d. The run before every merge into tauten stays |
| replay on the built program ([#454](https://github.com/tauten-dev/tauten/issues/454)) | 0.2 to 0.6 s for a sequence, measured on one adopter's protocol | replay the failure points of the staged write of 2.x through a sandbox | fewer runs at tier c, all at d |
| the definitions in Lean shown equal to the Rust ([#438](https://github.com/tauten-dev/tauten/issues/438)) | the three functions that decide can be translated, and the proof is small. A first try says: not as the sketch writes the judge. The translator stops at closures over borrowed records, and sets and the comparison of text come out as axioms | **step 0** of [the build order](13-frame.md), [#532](https://github.com/tauten-dev/tauten/issues/532): the judge in a form that the translator reads, with no axiom for a library function, and the lines written by hand for the equality | if that proof takes more than about 1,000 lines, or no such form is found, the law in Rust becomes the source ([part 6](06-verdict.md)), before step 1 starts |

## What step 0 covers

Step 0 of [the build order](13-frame.md) comes before everything else, and no further round of repairs to the design is started until it has reported ([#532](https://github.com/tauten-dev/tauten/issues/532)). Its results are kept under `spec/3.0/measure/`. It covers these rows of the table, some only in part:

| Row | What step 0 measures | What is left |
|---|---|---|
| the definitions in Lean shown equal to the Rust | the judge: whole | the spread of effects in step 2, the comparison in step 6 |
| the engines for all inputs | one of the four: the verdict kernel in both engines | two more kernels, twenty runs under load and on two versions, and the witnesses |
| the kernels inside the fragment | the three example kernels, and the kernel of one adopter | the other adopters |
| honest programs that a rule refuses | those of the same adopter's kernel | the first products |
| the reader with instances | the prototype on one real crate | the three largest adopters, with the real reader |
| what each tier takes | the first tier, on the same crate | the other three tiers |

The rest waits for the step that builds what it measures.

Two rows of the table are no formalities. Nothing measured says that searching the **full** hostile file system reaches the required shape. And nothing measured says that real kernels can be written with the listed functions. The design commits to both, and the table names the first measurement that could refute each.

## Where this differs from tauten's own world model

tauten's charter has a relational model ([#404](https://github.com/tauten-dev/tauten/pull/404)). It was written before this design, for the shape of 2.x, and was then asked about these pages. It found that a red result was forgotten, and the ledger of [row 13](16-decisions.md) is the answer. The differences that are left:

| In the first model | In this design | Consequence for the model |
|---|---|---|
| three strengths, on one line, with "not tied" as the lowest | evidence is a coverage with an engine and assumptions, and the order on it is partial; "not tied" is a state of a file or of a claim, and not a strength | its order is coarser. An assertion that holds for three values should be checked on a partial order |
| the known functions are those marked or claimed | every function that decides and can be reached is a subject | the amendment about a listed function named in the result is not needed |
| a lock in the repository, compared with a shape that was seen | a derived manifest; the base and the ledger on the server; the comparison by the base's tool | the assumption that history is kept is replaced by trust in the server, T12 |
| a change is what the tool sees, and that leaves out a lowered pin and a dropped fix | the pin is an entry, so the first is seen; the second is seen only where an entry test holds the fix | the amendment that counts the pin is adopted. The finding about the dropped fix stands, in [the fault map](14-fault-map.md) |
| an assumption that dependence is seen | replaced by cases and by the grade of the laws | the assumption can go if the model gains determination |
| no assertion that the verdict is monotone | the properties of [wiki 6.7](../../wiki/3.0/3.0-06-Verdict.md), each in the sense that page gives | the model should gain them. Then its counterexamples, run on the tool, are the tie of part 8 |
| the fourth objective counts statements | it is the four budgets in time | the objective's draft text needs the numbers |
| every run is on the build server | tiers a to c run anywhere and say so; only d qualifies | the assumption becomes "every **release** is qualified on the server" |
