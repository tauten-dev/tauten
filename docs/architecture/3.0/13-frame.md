<!-- converted -->
# 13 The engineering frame

Map: [3.0](../3.0.md).

## What tauten 3.0 is, technically

| Building block | What it is | Borrowed, not written |
|---|---|---|
| **reader** | a driver that runs as the Rust compiler for workspace crates and writes facts from the compiler's resolved mid-level form (MIR) and its type tables | the compiler's own resolution, monomorphisation and stable hashes |
| **rules** | Datalog queries over the facts, evaluated in the same process | an existing Datalog engine for Rust |
| **library and macros** | the constructs a product writes with: refined values, capabilities with their models, obligations, brands, pools, staged writes, the `Kernel` trait, the request vocabulary, the interpreter and the loop | the standard derives; the Rust type checker for brands |
| **law engines** | adapters that hand each enumerated claim to a sampler, a verifier and a proof kernel, and turn each answer into a record with the claim's id | proptest or bolero; Verus; Lean over the Charon and Aeneas translation |
| **explorer and replay** | runs the kernel against the capability models under the fixed composition; replays explored runs on the built artifact in a sandbox, in the same run | a sandbox; the sampler's shrinking |
| **kernels** | the verdict function, effect propagation, manifest comparison, derivation of what is owed: small pure crates, each under its own laws | |
| **command-line program** | `cargo tauten …`: a `main`, and the run plan, a kernel that asks for each engine to be started, takes the records and calls the verdict function | Cargo's metadata and build messages |
| **build-server job** | runs the base's tool for the comparison and the candidate's for tier d; stores manifests | the owner's build server |

What it is not: a translation of Rust to another language that a person then proves things in by hand. An engine may translate internally; its input is the law in Rust and its output is a record. No file in a second language is a source of truth.

On the question which engine is open: the rule engine is decided (Datalog over facts). Adequacy is not an engine; it is a claim, shown by the same engines as any law. The engines for claims about all inputs have a position since the bake-off: Verus gives `verified` and is the default; the Lean route gives `proved` and is owed only for tauten's own kernels. That is row 1 of [the decisions taken for the owner](16-decisions.md), and provisional.

## Where the design itself is checked

Until the crates below exist, the definitions live in `spec/3.0/`, each once: the finite mathematics in `lean/`, the statements about Rust as programs that test the rules in `attacks/`, the lists of what is allowed in `fragment/`, the interfaces and a skeleton of the tool in `sketch/`. A program fills the pages from them, and `spec/3.0/check.sh` runs everything. How to review it is in `spec/3.0/REVIEW.md`. What each status means, what is planted to try the checks, and what they do not see is on [wiki page 13](../../wiki/3.0/3.0-13-The-design-under-its-own-rules.md). When a crate below is built, its Rust function becomes the source, and the Lean definition stays as a copy that is shown equal to the translated function.

Five things there are new since 2 January 2027, and each has one home:

| What | Where, below `spec/3.0/` | What tries it |
|---|---|---|
| the server as one machine: a state, its events, one step. The ledger is computed from the runs. What a commit is counted against is one baseline for each repository, a manifest that the server stores, and only a merge that it accepts into the main line moves it ([#529](https://github.com/tauten-dev/tauten/issues/529)) | `lean/Spec3/P07Server.lean`; what holds in every state that it can reach in `P07Invariant.lean` | a search of the same step in a small world, `P07Search.lean`, and servers with one thing wrong |
| inputs that say who computed them: the server, the tool of the base, or the tool of the candidate. The count takes the first two | `By` in `P07Server.lean`, and in `sketch/cargo-tauten/src/server.rs` | two examples that must not compile, and the runs in `trace/count-inputs.tsv` |
| the one step by which every rule about Rust asks the compiler. What does not resolve is refused, and every walk has a limit | `attacks/probe/src/step.rs`; a line for each rule in `attacks/steps.tsv` | `attacks/steps.sh` turns each line round, and looks for a rule that asks by itself |
| the table of refusals: each place where a missing answer is refused | `attacks/refusals.tsv` | the same script takes each refusal out, and notices one without a line |
| the audit of witnesses: what shows that a statement speaks of something | `witness/`, by the rule in `pages/README.md` | faults planted in Lean, `pages/tests/lean.sh` |

What the sweeps of these found, and what an outside review of 3 January 2027 challenged, is at the end of [the decisions](16-decisions.md).

## Crates, in dependency order

```text
tauten-verdict        kernel, no dependencies: claims, evidence, obligations, records, verdict, the order on evidence
tauten-facts          kernel: schema, identities, decoding            (depends on: verdict, for ids)
tauten-effects        kernel: kinds, propagate, budgets               (facts)
tauten-ratchet        kernel: manifest, compare, count; the server's step; inputs say who computed them   (verdict)
tauten-derive         kernel: generators, ties, the operators that make partings, the word of a result   (verdict, facts)
tauten-rules          kernel: rule definitions, derivation of what is owed, the diagnostics table   (facts, effects, verdict)
tauten-macros         procedural macros                               (none of the above at run time)
tauten                the library: constructs, capabilities (real, model, read, write), vocabulary, interpreter, run   (macros)
tauten-testing        fakes; test units only                          (tauten)
tauten-reader         the compiler driver, with the one step that asks the compiler;
                      the only crate on compiler internals           (facts)
tauten-engines        the Engine trait and the three adapters         (verdict, facts)
tauten-world          explorer, replay                                (tauten, verdict, engines)
cargo-tauten          `main`, the run plan as a kernel, and the adapters that read files   (all)
```

The first eight lines contain every function whose error could make a result wrong without an engine noticing. All but the macro crate are kernel crates with the empty budget. The macro crate is not one: procedural macros run at build time and are not analysed; what they generate is.

The server's step is a kernel function in `tauten-ratchet`: the state, the events and the one step of `Spec3.P07Server`, with the baseline and the condition on which it moves. It is built and shown there ([#512](https://github.com/tauten-dev/tauten/issues/512)). Starting the runs, the store and the clock are an adapter in `cargo-tauten` ([#513](https://github.com/tauten-dev/tauten/issues/513)), which decides nothing: it hands the step an event and does what the answer says.

The issue that builds each crate: `tauten-verdict` [#500](https://github.com/tauten-dev/tauten/issues/500), `tauten-facts` [#501](https://github.com/tauten-dev/tauten/issues/501), `tauten-reader` [#502](https://github.com/tauten-dev/tauten/issues/502), `tauten-effects` [#503](https://github.com/tauten-dev/tauten/issues/503), `tauten-rules` [#504](https://github.com/tauten-dev/tauten/issues/504), `tauten-macros` [#505](https://github.com/tauten-dev/tauten/issues/505), `tauten` [#506](https://github.com/tauten-dev/tauten/issues/506), `tauten-testing` [#507](https://github.com/tauten-dev/tauten/issues/507), `tauten-engines` [#508](https://github.com/tauten-dev/tauten/issues/508), [#509](https://github.com/tauten-dev/tauten/issues/509) and [#510](https://github.com/tauten-dev/tauten/issues/510), `tauten-world` [#511](https://github.com/tauten-dev/tauten/issues/511), `tauten-ratchet` [#512](https://github.com/tauten-dev/tauten/issues/512), `tauten-derive` [#514](https://github.com/tauten-dev/tauten/issues/514), `cargo-tauten` [#515](https://github.com/tauten-dev/tauten/issues/515).

## Carried over from 2.x

| Carried | From |
|---|---|
| identity types (`CrateId`, `DefKey`) and the driver skeleton | `tauten-facts`, `tauten-driver` |
| `propagate` with the work on its exactness; the budget and dependency checks | `tauten-analyzer-kernel`, and the branch that proves exactness |
| the pool and stamp kernels with their proofs | `tauten-pool-kernel` |
| the capability types (directory by descriptor, staged write, subprocess, clock, entropy, environment) | `crates/tauten` |
| the closed form of `#[refined]`, the pool without `Clone`, the proofs-gate tests, and the tests of the other open fix branches | pull requests #342, #351, #360, #381, #386 |
| every reproduction in the 2.x fault issues, as an entry test | [#403](https://github.com/tauten-dev/tauten/issues/403) |
| the catalog's entries, re-keyed by identity | the 2.x effect catalog |

| Not carried | Why |
|---|---|
| components and budgets declared in a configuration file | opt-in (part 10) |
| hand-written lists of kernel functions and claims | what is owed is derived (part 6) |
| the second translator to Lean and its labelled models | a second source (part 4) |
| lock and ratchet files in the repository and their "record" flags | the manifest is derived, the base is on the server (part 7) |
| parsing of proof summaries from text; scripts that state a verdict | records (part 6) |
| the hand-written machine library in Lean and product worlds written in it | the composition and the default world are tauten's, in Rust (part 5). Kept only as proof text for the kernels that are carried over |
| the advisory radar and ratcheted advice | replaced by obligations and the count |
| shells that hold the order of effects; the `WorldDriver` trait | the order of effects is kernel (part 5) |

## File formats

| File | Written by | Form |
|---|---|---|
| `target/tauten/facts/<unit>.facts` | reader | header, then sorted relations; schema-driven binary |
| `target/tauten/run/<nonce>/records/*.rec` | engine adapters | one record each; binary; named by its key; valid in this run, or later from a cache that the tier may use ([wiki 6.5](../../wiki/3.0/3.0-06-Verdict.md), [wiki 12.6](../../wiki/3.0/3.0-12-Tiers-and-cost.md)) |
| `target/tauten/result.json` | `cargo-tauten` | the result of [wiki 6.9](../../wiki/3.0/3.0-06-Verdict.md); schema generated from the types |
| `target/tauten/manifest.json` | `cargo-tauten` | canonical JSON, sorted |
| `tauten.toml` | author | relaxations, minimums with the engines that each admits, bounds, file registrations, tier budgets |
| `charter.toml` | owner | objectives |
| witnesses | `cargo tauten find` | Rust constants beside the laws, keyed by the hash of the function's body |

Nothing under `target/` is tracked. Nothing tracked is written by a gate.

## Build order

Step 0 ends with a decision that is written down. Each later step ends when its entry tests of [#403](https://github.com/tauten-dev/tauten/issues/403) are green and the rules of the table [below](#what-stands-outside-the-circle) that exist by then hold of every crate that exists. The steps follow the milestones `3.0 · 0` to `3.0 · 7`.

**Step 0 measures, and it comes first** ([#532](https://github.com/tauten-dev/tauten/issues/532)). The design was repaired on paper three times, and each round found new faults in what the last one had added. It has not met real code yet, and it owes itself the measurements that could overturn it. So step 0 comes before anything else, and **no further round of repairs to `spec/3.0` is started until it has reported**, nor after it: then the small core is built. The repairs that answer the review of 3 January 2027 are finished first, and they are the last ones before it ([#526](https://github.com/tauten-dev/tauten/issues/526), [#529](https://github.com/tauten-dev/tauten/issues/529), [#530](https://github.com/tauten-dev/tauten/issues/530), [#531](https://github.com/tauten-dev/tauten/issues/531), and this page).

| Measured | On what | What the number decides |
|---|---|---|
| the translation of the judge to Lean, and the lines of the proof that it equals `Spec3.Judge.judge` | the sketch's verdict function, in a form that the pinned translator reads | at most about 1,000 lines, with no axiom for a library function: [row 12](16-decisions.md) stands, and step 1 builds that form. Otherwise the law in Rust becomes the source, and pages 6, 11 and 16 and [#438](https://github.com/tauten-dev/tauten/issues/438) change before step 1 |
| the same function under the verifier | the same form, with the judge's conditions as its law | whether the verifier can hold the judge at all, and how its text compares with that of the Lean route. If the translation fails, this is what the judge rests on. If both fail, there is no step 1 yet |
| the functions and constructs that a kernel uses and no list has | the three example kernels, and the kernel of a real adopter | each can be listed, or the kernel can do without it. One that can be neither opens the lists, or the shape of a kernel, before step 2 |
| the time of the first tier | the prototype of the reader on a real crate | within 10 s after an edit and 90 s from nothing, [row 3](16-decisions.md) stands. Otherwise facts are summed up once for each crate, or the owner sets the number again |

Step 0 also shows whether the tool's own kernel needs several requests open at once ([#533](https://github.com/tauten-dev/tauten/issues/533)). Its programs and results are kept under `spec/3.0/measure/`, as evidence for the design. Nothing of it becomes the tool. It ends when the figures are in [page 15](15-open-measurements.md) and each decision is written down, with the command that gave its number.

**Step 0 has reported once, and is not finished.** [The decisions](16-decisions.md#decided-on-the-measurements-of-step-0) say what follows. The judge missed a limit in both engines: 13 functions of the library came out without a meaning in Lean, and the verifier needed 24 trusted lines. So the same function is measured a second time, in another form and with the limits of [#532](https://github.com/tauten-dev/tauten/issues/532) unchanged. How many requests the tool's own kernel needs open at once was not looked at, and is still owed. Two conditions of entry:

- **Step 1 starts when two measurements have reported: the second form of the judge ([#532](https://github.com/tauten-dev/tauten/issues/532)), and the walk through the bodies of library functions ([#555](https://github.com/tauten-dev/tauten/issues/555)).** There is no further round on paper between them and the build. If the Lean route misses the limits again, the verifier is the default engine. 3.0 is cut to what step 0 shows to work. What is built first is a small core of three parts: the verdict crate ([#500](https://github.com/tauten-dev/tauten/issues/500)); the check of the fragment, with the engine that wins the measurement; and the ratchet, with one baseline on one line ([#529](https://github.com/tauten-dev/tauten/issues/529)). Its purpose is that the next product, tally, is started on the new foundation first. This is [the owner's answer](16-decisions.md#the-owners-answers-of-3-january-2027) of 3 January 2027, and what it leaves open stands beside it: the case in which the verifier misses as well, and the order of the steps below, which is not redrawn yet.
- **Step 2 does not start before the tool's own kernel passes the generated lists.** So the lists are made with the prototype, before the step that builds the real rules: functions named by definition ([#554](https://github.com/tauten-dev/tauten/issues/554)), a line only from a run ([#555](https://github.com/tauten-dev/tauten/issues/555)), and the compiler's own checks with them ([#556](https://github.com/tauten-dev/tauten/issues/556)). Today 76 of the 98 functions of that kernel are refused. Lists alone do not mend all of them: 10 are refused only for a type parameter that is open in their signature ([#551](https://github.com/tauten-dev/tauten/issues/551)).

**Step 1 goes through every stage once.** It builds `tauten-verdict` whole, and the thinnest real version of each other crate on the path of the two claims in `spec/3.0/trace/`: `tauten-facts`, `tauten-ratchet`, `tauten-rules`, `tauten-macros`, `tauten`, `tauten-reader`, `tauten-engines` and `cargo-tauten` ([#498](https://github.com/tauten-dev/tauten/issues/498)). The later steps fill each of these in, and add `tauten-effects`, `tauten-derive`, `tauten-testing` and `tauten-world`.

**A kernel function is shown equal to its Lean definition in the step that builds its crate** ([#438](https://github.com/tauten-dev/tauten/issues/438)). For the three functions that decide, the script of stage 0 does it, which needs no part of tauten: the judge in step 1, the spread of effects in step 2, the comparison of manifests in step 6. Until then the spread and the comparison are thin in the skeleton, and the recorded runs of `spec/3.0/trace/` are all that holds them. For every other kernel function it waits for the adapter of the proof kernel, in step 4.

**Two questions stand before the first crate**, and each has a recommendation that step 1 follows until it is answered: where the crates of 3.0 are on the branch `v3`, and which command checks them ([#534](https://github.com/tauten-dev/tauten/issues/534)): a workspace of its own in `v3/`, with the crates in `v3/crates/<name>/`, and `v3/check.sh`; and the written form of a record ([#536](https://github.com/tauten-dev/tauten/issues/536)). A third, how a kernel crate below the library writes its laws ([#535](https://github.com/tauten-dev/tauten/issues/535)), has time until step 4.

**An issue is in the milestone of its last row.** Some rows settle after the step that builds the thing, such as obligation.finished, tier d of budgets-hold and the three price rows of the ledger. Rule B is built in step 2, where `cargo check` begins to fail, and its open rows settle in step 3 with the constructs ([#446](https://github.com/tauten-dev/tauten/issues/446), [#447](https://github.com/tauten-dev/tauten/issues/447)). The earlier part is then a checkbox in the issue, and a step ends on its entry tests and not on those rows.

**The label "verified" exists from step 4, and the check of ties from step 6.** Until step 6 a claim that rests on a text outside the Rust gets no label and is printed as "held, against" with the text named ([row 16](16-decisions.md)), or as "refuted" when there is a counterexample; a claim that rests on the Rust alone is not affected.

No product moves to 3.0 before the entry tests exist and pass ([row 5](16-decisions.md)). So the last column says what a product could write after a step, and what tauten can measure on it. Until then a product writes its kernel crates in the form that 3.0 asks for, and qualifies on nothing that 3.0 says.

| Step | Built | Tiers that exist after it | What the step makes possible for three products |
|---|---|---|---|
| 0 Measurements | nothing of the tool: four measurements, and the decision that each gives | none | nothing yet. One adopter's kernel is measured, and not changed |
| 1 Verdict and the walking skeleton | `tauten-verdict` whole; the thinnest real version of the other crates on the path of the two trace claims; record and result formats; the stage 0 script; the entry-test harness with every line of #403 as a failing test | none that a product may rely on; the two trace claims run through every stage | nothing yet |
| 2 Reader | facts; rules; effects; Rule B; the wrapper, so `cargo check` fails | a | **tally** and **kerf**, which have no code, can write their kernel crates for the empty budget, with domain types, from the first line. **collet**, which has 86 thousand lines on 2.11.1, is the measurement target for cross-crate resolution (it is where 3,080 of 3,125 calls went unmatched) and is read but not yet moved |
| 3 Constructs | the library; the closure rule; capabilities with real implementation and model side by side | a | **kerf** gets the staged write for its edits and refined types for positions and ranges. **tally** gets refined identifiers, pools for its records, obligations for open gates |
| 4 Laws | sampler adapter; cases, witnesses, `find`; adequacy grades; then the verifier adapter; the proof-kernel adapter for tauten's own kernels | a, b, part of c | **tally** and **kerf** write laws for their decisions; kerf's "same input, same output" holds by kernel shape without a law. **collet**'s existing proofs in Lean are the test of what cases and determination ask of an adopter |
| 5 World | capability models complete; explorer; replay | a, b, c | **kerf**: a crash leaves the old or the new file, and only what was asked changes, under a hostile directory. **tally**: a stored record is never rewritten, under crash and other writers |
| 6 Ratchet | manifest; comparison; `tauten-derive`, with generators and ties; the server's job, its store and its ledger of obligations that were not met | a to d | a first release of each on 3.0, if the entry tests pass; all three have no base the first time |
| 7 Kits and first products | what products share above tauten | | **collet** moves. Its promises about layout, colour and what the screen shows are outside parts 1 to 12: they are laws of a drawing kernel that a kit states, and this document does not design that kit |

## What stands outside the circle

tauten keeps its own rules, and a rule can be kept only when the part that checks it exists. So no issue asks a crate for a rule whose checker is built later. Until then the rule is held by something outside 3.0, or it is not held, and the table says which.

| | Rule of tauten, for its own crates | Checked by | Before that it is held by |
|---|---|---|---|
| A | units, options and dependencies are those that the build names | step 2, [#502](https://github.com/tauten-dev/tauten/issues/502) and [#504](https://github.com/tauten-dev/tauten/issues/504) | the lock file and the dependency lists of the 2.11.1 checker |
| B | a kernel crate has no effect | step 2, [#503](https://github.com/tauten-dev/tauten/issues/503) and [#504](https://github.com/tauten-dev/tauten/issues/504) | the 2.11.1 checker with an empty budget. It has the known faults of [#403](https://github.com/tauten-dev/tauten/issues/403), so its green is a help and no evidence |
| C | a kernel uses listed functions and constructs only | step 2, [#504](https://github.com/tauten-dev/tauten/issues/504) | the prototype of the reader, `attacks/reached.sh` in `spec/3.0`, pointed at the crate |
| D | every function that decides has a law | step 2, [#504](https://github.com/tauten-dev/tauten/issues/504) and [#440](https://github.com/tauten-dev/tauten/issues/440) | a reader of the pull request |
| E | a value from outside has a type that says something | step 2, [#504](https://github.com/tauten-dev/tauten/issues/504); the rest in step 3, [#446](https://github.com/tauten-dev/tauten/issues/446) and [#447](https://github.com/tauten-dev/tauten/issues/447) | a reader |
| F | constructs are closed, and obligations end | step 3, [#506](https://github.com/tauten-dev/tauten/issues/506) | no crate of steps 1 and 2 uses a construct |
| G | each law is sampled, and each outcome has a case that runs | step 4, [#508](https://github.com/tauten-dev/tauten/issues/508) | unit tests that call the law on its cases |
| H | each law of tauten's own kernels is shown by the proof kernel | step 4, [#510](https://github.com/tauten-dev/tauten/issues/510) | the script of stage 0, for the three functions that decide. For the others nothing |
| I | the laws of a function are adequate | step 4, [#465](https://github.com/tauten-dev/tauten/issues/465) | the wrong versions that the pages list, for the three functions that decide. For the others nothing |
| J | a kernel with effects is explored in its world, and the runs are replayed | step 5, [#511](https://github.com/tauten-dev/tauten/issues/511) and [#454](https://github.com/tauten-dev/tauten/issues/454) | the recorded runs of `spec/3.0/trace/`, in memory |
| K | what loosens is counted against the baseline on the server | step 6, [#512](https://github.com/tauten-dev/tauten/issues/512) and [#513](https://github.com/tauten-dev/tauten/issues/513) | a reader |
| L | every document is generated, tied or counted | step 6, [#514](https://github.com/tauten-dev/tauten/issues/514) | the check of these pages, for these pages only |

Two things wait for nothing: the entry tests of a step, and stage 0. Both run without tauten.

| Crates of step | Rules that hold when the crate is finished | Rules that wait |
|---|---|---|
| 1 | none | A to L, 12 |
| 2 | A to E, applied by [#504](https://github.com/tauten-dev/tauten/issues/504), which ends the step | F to L, 7 |
| 3 | A to F | G to L, 6 |
| 4 | A to I | J to L, 3 |
| 5 | A to J | K and L, 2 |
| 6 | A to L | none |

**Who goes back.** The issue that builds a checker applies it to every crate that exists by then, and what it finds there is repaired in that issue: [#504](https://github.com/tauten-dev/tauten/issues/504) for A to E, [#506](https://github.com/tauten-dev/tauten/issues/506) for F, [#508](https://github.com/tauten-dev/tauten/issues/508) for G, [#510](https://github.com/tauten-dev/tauten/issues/510) for H, [#465](https://github.com/tauten-dev/tauten/issues/465) for I, [#511](https://github.com/tauten-dev/tauten/issues/511) for J, [#513](https://github.com/tauten-dev/tauten/issues/513) for K and [#514](https://github.com/tauten-dev/tauten/issues/514) for L. A step does not end before that.

Two crates never come inside. The reader is not analysed, and is one counted relaxation. The macro crate is part of no artifact, and what it writes is checked where it is used ([part 11](11-tauten-under-itself.md)).

## The first tests of each step

The skeleton and the prototype of the reader are evidence for the design and are not the tool. The faults that are known in them, and what they leave out, become the first tests of the step that builds the real part, beside the entry tests:

| Step | Its first tests |
|---|---|
| 1 Verdict and the walking skeleton | That the judge in Rust equals its Lean definition ([#438](https://github.com/tauten-dev/tauten/issues/438)), where the sketch's judge is only compared run by run. The other two functions that decide follow in steps 2 and 6; and a green run in which no engine started ([#461](https://github.com/tauten-dev/tauten/issues/461)). |
| 2 Reader | The map whose hasher derives its equality, which the prototype lets through ([#495](https://github.com/tauten-dev/tauten/issues/495)); the lines of the lists that no program tries ([#445](https://github.com/tauten-dev/tauten/issues/445)) and the five that nothing decides ([#444](https://github.com/tauten-dev/tauten/issues/444)); and what one crate alone cannot show ([#440](https://github.com/tauten-dev/tauten/issues/440), [#441](https://github.com/tauten-dev/tauten/issues/441), [#442](https://github.com/tauten-dev/tauten/issues/442), [#443](https://github.com/tauten-dev/tauten/issues/443)). |
| 3 Constructs | What the prototype is told and has to find out: which crates nobody checks ([#446](https://github.com/tauten-dev/tauten/issues/446)) and which functions are a construct's own ([#448](https://github.com/tauten-dev/tauten/issues/448)); the raw value of which nothing is to be said ([#447](https://github.com/tauten-dev/tauten/issues/447)); and the four gaps of obligations ([#449](https://github.com/tauten-dev/tauten/issues/449)). |
| 4 Laws | The three programs whose answer hides a decision, which pass today ([#451](https://github.com/tauten-dev/tauten/issues/451)); the two lists that a person still writes ([#493](https://github.com/tauten-dev/tauten/issues/493)); the claim of adequacy that the skeleton does not derive ([#465](https://github.com/tauten-dev/tauten/issues/465)); an engine that reads more than its input ([#439](https://github.com/tauten-dev/tauten/issues/439)); and the missing case that `find` has to propose ([#450](https://github.com/tauten-dev/tauten/issues/450)). |
| 5 World | A product whose equality takes two states for one, which hides a fault from the explorer ([#474](https://github.com/tauten-dev/tauten/issues/474)); then replay, the missing models and the leftover file ([#453](https://github.com/tauten-dev/tauten/issues/453), [#454](https://github.com/tauten-dev/tauten/issues/454), [#455](https://github.com/tauten-dev/tauten/issues/455), [#456](https://github.com/tauten-dev/tauten/issues/456), [#457](https://github.com/tauten-dev/tauten/issues/457), [#459](https://github.com/tauten-dev/tauten/issues/459)), and how far the explorer reaches ([#458](https://github.com/tauten-dev/tauten/issues/458)). |
| 6 Ratchet | A run of the candidate that changes an engine's record on its way to the server ([#496](https://github.com/tauten-dev/tauten/issues/496)); the counterexample that is run under its old law, which the skeleton only lists ([#463](https://github.com/tauten-dev/tauten/issues/463)); the limits of the ledger ([#464](https://github.com/tauten-dev/tauten/issues/464)); and the lists of page 8 that the tool hands in ([#452](https://github.com/tauten-dev/tauten/issues/452), [#489](https://github.com/tauten-dev/tauten/issues/489)). |
| 7 Kits and first products | What a green result says of the built artifact, shown on one product ([#460](https://github.com/tauten-dev/tauten/issues/460)). |

**Which step owns which entry tests.** [The fault map](14-fault-map.md) names the part that answers each line of #403. A line with more than one part belongs to the latest of their steps.

| Part | Step |
|---|---|
| 1 Facts, 2 Effects, 10 Nothing is opt-in | 2 |
| 3 Constructs | 3 |
| 4 Laws | 4 |
| 5 World | 5 |
| 6 Verdict | 1 |
| 7 Ratchet, 8 Derive and compare | 6 |
| 9 Trusted base, 11 tauten under itself | every step, for the rules that [the table](#what-stands-outside-the-circle) gives it |
| 12 Tiers and cost | the step in which the tier first exists: a in 2, b in 4, c in 5, d in 6 |

Three statements about order that a reviewer should press. First: the measurements come before the first crate and before any more work on the design, because each can turn what step 1 builds. Second: the verdict kernel is built whole before the reader is, so that from the first day there is exactly one place that says green. Until step 2 it is held by stage 0 and the tests, and by no rule of tauten. Third: the ratchet is last, which means that for steps 2 to 5 a loosening of tauten's own gate is visible only in review; the entry tests are the guard in that period.
