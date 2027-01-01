# The reach: 46 kinds of guarantee and the hand-written machinery, against the charter

Not signed. An agent's analysis that sizes the work behind the [world charter](../world-charter.md)
and task T4 of the brief: "account for all of our existing different products and their guarantees
/ needs". Every verdict is a **Recommendation (not a decision; the owner decides)**. An RFC decides
each piece; nothing here is scheduled.

The rows come from [the products' inventory](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory/products.md)
at `6f0488c`: its section 3 (kinds, `K01` to `K46`), section 5 (machinery written by hand in more
than one repository) and section 6.1 (needs with nothing behind them). That inventory ran nothing
and compared sizes, not contents. Its row counts show where a kind occurs; they do not rank
products.

## How a verdict was reached

| Verdict | Meaning |
|---|---|
| **take in** | tauten would hold the construct, the check or the runner, and the products delete their own |
| **in part** | tauten holds the part that is the same everywhere; the rest stays |
| **stays** | it belongs to the product, or to the build server; tauten at most runs it |
| **out of reach** | nothing known to this draft decides it; see [needed, no known means](objectives-tested.md#5-needed-with-no-known-means) (`NM1` to `NM8`) |
| **retire** | the method no longer counts it as evidence |

Three tests, in this order:

1. *Is it about the product's Rust?* If not (a release file, a licence, a wiki), it stays.
2. *Do two products write the same thing by hand?* If so, it is a candidate, under the deletion
   test: it enters only when two products delete their own copy in the same change
   ([two layers](two-layers.md), L5). In 0.11.0 no adopter depended on the library, and in 2.x four
   constructs are used in production by none of the four adopters read.
3. *Can a tool decide it at all?* If not, it is out of reach, and is recorded as needed.

"Strongest point against" the whole page: the verdicts rest on names and sizes. Nobody has read two
copies side by side, so "the same thing" is a reading of file names and line counts (products,
section 11). The first step of any RFC is to read both.

## A. The 46 kinds

| Kind (rows) | Verdict | tauten's part | The product's part, and the reason |
|---|---|---|---|
| K01 Correct decision or calculation (119) | in part | the way from a Rust function to a proof, its audit and its calibration, as one runner; the statement written once in Rust | the statements and the proofs. Seven products keep a harness that compares Lean answers with Rust answers (5.3). Which tool: awaiting the bake-off |
| K02 Returns on every input (46) | in part | rules for panics, indexing and overflow (#340, #341 open); totality by proof | hostile inputs and fuzz targets, which are the product's own files |
| K03 Sound and complete verdict (19) | stays | the same objective for itself (O1) | three products, each about its own verdict. The fault "checker and checked share one blind spot" needs a second reader inside the product |
| K04 Honest report (60) | stays | O1, for tauten's own result | what "unknown" or "stale" means is the product's; ten products hold it by their own tests |
| K05 Input accepted or refused exactly (35) | in part | which types cross a boundary, and their `serde` attributes (#362); refined values at the boundary | agreement of two readers, by differential tests |
| K06 Protocol safe in every order (67) | in part | a step machine with its world, explored; one runner for model checkers (eight own runners today) | the protocol's statements; orders of real threads. Waits for charter Q3 and Q4 |
| K07 Crash leaves old or new (39) | in part | one fake file system with crash points, and one suite that the fake and the real host both pass (four own copies) | stopping the real program and cutting power: needed, not tried here |
| K08 Right subject, no stale result (29) | in part | stamps, handles and brands exist, with proofs; a rule is missing (J13) | identities in the product's world. No production use today, so the deletion test applies |
| K09 Started things are ended (22) | in part | obligations that must be met (exists); unwinding is not seen | tests in a pseudo-terminal (table B) |
| K10 No loss of a person's work (37) | stays | K07 and K08 underneath | what counts as a person's work is each product's own charter |
| K11 Undo, rollback, repeat (25) | stays | a runner for the sampled strength | a property of the built program |
| K12 Only what was asked changes (22) | in part | the fake file system compares every other file after a step | the statement |
| K13 Preview equals action (4) | stays | nothing | two products hold it by their own tests, and no common checking code was identified (products K13) |
| K14 A way out of every stop (15) | stays | the same objective for itself, at the next sign-off | each product's own objective; the method gives the form |
| K15 Consent and authority (34) | out of reach, in part | a consent value that only a marked place can make ([two layers](two-layers.md), 6) | 25 rows are in products with no code. A tool cannot tell a person's key from injected input (NM8) |
| K16 Effects only where allowed, in code (38) | take in | exists; gaps #276, #304, #318 | nothing. Five products keep their own source readers beside tauten; what those check that tauten does not was not read |
| K17 Confined to a place, at run time (26) | in part | directory capabilities exist | of four adopters read, two use them (Gripsack by descriptor, Tympan by path); a third says why not: they "are confined to one root" (inventory T3). The HTTP construct sends nothing (inventory C3, X5) |
| K18 Secrets and private data stay in place (18) | in part | a secret type that no output accepts | following a secret through a program: not in tauten, not tried |
| K19 Untrusted text made safe (5) | take in | one cleaning function, with a proof over the Rust | two copies, 219 and 76 lines. One has a Lean model written by hand, compared with the code |
| K20 Records are exact and never rewritten (32) | stays | shape locks (K21) | digests and stores are product design; nine products, own tests |
| K21 Old data stays readable (23) | take in | the shape lock exists; `serde` attributes (#362); what happens to old bytes when a shape changes, which 2.0 dropped | stored old files as tests |
| K22 Machine-readable output contract (28) | in part | a shape lock for what is emitted, on both sides of a seam | golden outputs |
| K23 Diagnostic contract (9) | stays | one source for tauten's own rule list (#302) | a closed list of codes is the product's |
| K24 Same input, same output (36) | in part | a part with no effects gives the same answer | tests of the whole program; iteration order is not covered |
| K25 Agrees with an outside reference (25) | stays | nothing | it needs the real peer |
| K26 Two of its own parts agree (24) | stays | a runner for sampled comparison | the two parts are the product's |
| K27 Layout fits and stays still (52) | in part | for terminals: the layout laws once, as Rust with its proofs; rules over a drawn frame | three Lean copies, three auditors. For a window: three rows of the GUI product, held by its own tests; clipped labels have nothing yet and were not examined |
| K28 Colour, contrast and legibility (40) | take in | one contrast function with one proof | six or more copies; the palette stays |
| K29 Screen shows the true state (45) | in part | for terminals: one comparer of stored frames; a borrowed terminal library in place of two own simulators | 22 rows are the GUI product's and stay there: random tests, planted faults, compared answers, types, replay |
| K30 Keys and input (21) | in part | the rules of a key table, as a kernel with a proof | five copies; the table stays |
| K31 Looks as designed (18) | in part | the comparer of stored frames (K29) | three terminal programs keep stored frames and Tympan compares pictures; the GUI product has nothing yet for its four rows. "Reads well" is out of reach: a person's judgement (NM7) |
| K32 Access, language, motion (5) | in part, not examined | nothing named yet | linters and tests in the GUI product, tests in Frisket; no common checking code was identified. Screen reader and translation: nothing yet |
| K33 Time and work budget (22) | in part | counted work | clock time on a loaded machine: no known means (NM6) |
| K34 Size and resource bounds (24) | stays | bounded reads exist; allocation is a named assumption in proofs | queues and memory are product design |
| K35 Architecture and code form (52) | take in | exists: dependencies, size limits, ratchets | six products keep their own scripts beside it; what those check that tauten lacks was not read |
| K36 Proof is real and about the shipped code (27) | take in | the audit and the gate script, once; the claims list derived; a caller for each proved function (#277, #372, #373) | nothing: 12 audits and 11 gate scripts exist |
| K37 A check can fail (32) | take in | one runner for planted faults and mutants, within the cost limit | nothing: 8 own runners, and 5 `calibrate.py` to retire. Cost not measured |
| K38 Evidence belongs to what it judged (25) | stays | the inputs of one run; charter D3 | with the build server, which keeps receipts. Three products forbid stores of receipts |
| K39 Model and code agree (12) | take in | O2, if D4 is (c): a model is tied to the Rust, or its statements are printed "not tied" and counted apart | the model. Means: replay, differential tests; charter Q4 |
| K40 Documents and generated files agree with the code (42) | in part | generated files equal what their generator writes (2.0 dropped this); ids in documents lead to a check | sentences: out of reach (NM5) |
| K41 Supply chain, pins, licences (28) | stays | closed dependency lists exist; the image can carry a borrowed tool | pins and notices are not about the source |
| K42 The release is the tested build (34) | stays | nothing | with the product and the build server |
| K43 The installed system works (12) | stays | nothing | one product |
| K44 A declared list is covered (18) | retire | nothing | the method: a count of tasks covered is not evidence (step 1). Six checkers, tauten's own among them |
| K45 Working rules (29) | in part | makes a broken rule visible (O1, O3); the release rule | who checked a change is an act of a person or a second session |
| K46 Assumptions about the outside (5) | in part | every claim prints its named assumptions; tauten's own proofs do not yet (inventory N19) | whether the host keeps them: replay, or out of reach |

**Count.** take in: 8. in part: 21. stays: 15. out of reach: 1 (K15, in part). retire: 1.

## B. Machinery written by hand in more than one repository

Lines are whole files, added up from products, section 5.

| Job | Copies (lines) | Verdict | Reason |
|---|---|---|---|
| Rules over a drawn frame | 3 (2,897), one more planned | take in | the same job three times |
| Stored frames with colour names | 3 (17,590, mostly frames) | in part | one comparer; the frames are the product's data |
| Simulator of a terminal line | 2 (641) | borrow | one product already uses a terminal library; tauten's referee made the same move to Alloy's own parser |
| Running the program in a pseudo-terminal | 5 (25,301) | in part | one harness; what the five share was not read |
| Contrast of colours | 6 or more (2,205 counted) | take in | one formula |
| Rules of a key table | 5 (1,981 counted) | take in | one copy has a Lean model written by hand |
| Laws of terminal layout, in Lean | 3 (4,931) | take in | as Rust translated to Lean: under O2 a hand-written model is a second source |
| Cleaning of control characters | 2 (295) | take in | one copy has a Lean model written by hand |
| Running a model checker and its planted faults | 8 (4,020) | take in, if models stay | two copies differ in 30 of 718 lines. Waits for charter Q3 |
| Planted faults for an Alloy model | 5 (1,358) | retire | the referee does this job; no gate calls it yet |
| Lean answers compared with Rust answers | 7 (4,641) | in part | not needed where the Lean is the translation; one harness where a hand model stays |
| A program's log judged by a model | 2 (368) | in part | the replay half of the world as code; charter Q4 |
| Audit of axioms and claims | 12 (6,779) | take in | two are equal copies |
| Gate script for proofs | 11 (719) | take in | tauten trusts the script today (#370) |
| Translation script | 6 (387) | take in | the command exists; six products still keep a script |
| Runner of planted faults in proofs or code | 5 (6,469) | take in | K37 |
| Planted faults that show a gate sees them | 3 (657) | take in | a corpus by rule, shipped with tauten (#302) |
| Crash exploration on a fake file system | 4 (7,778 counted) | take in | K07 |
| Layers, dependencies and effects by reading the source | 6 products (12,559) | take in what tauten lacks | these read text; tauten reads what the compiler saw. Not read |
| Call of tauten in a container | 5 (267) | take in | one entry point (#307) |
| Claims in documents against tests and theorems | 5 (2,417) | in part | ids lead to checks; sentences are out of reach (NM5) |
| Table of tasks and tools | 6 (1,919) | retire | K44 |
| Front matter of RFCs | 4 | stays | not about the source |
| Receipts and records of a run | 3, and the build server | stays | with the build server; charter D3 |
| Release | 8 | stays | K42 |
| Watching pinned versions | 2 | stays | K41 |
| Licence notices | 3 | stays | borrow a tool; K41 |
| Wiki made from the repository | 2 | stays | not a check |

**Count.** take in: 14. in part: 5. borrow: 1. retire: 2. stays: 6.

## C. Needs with nothing behind them

The 27 recurring needs of products, section 6.1, in its order.

| What is wanted (rows there) | Verdict | Means |
|---|---|---|
| Every documented chain of commands runs on the built programs (7) | stays | the method's closure check; shared examples across a seam help |
| Each refusal has a way out (7) | stays | each product's objective |
| Two states that differ give different output (5) | stays | each product's objective |
| Twice equals once, on the built program (4) | in part | a runner for the sampled strength |
| The real program is stopped at many points, or the power is cut (6) | out of reach here | means are known elsewhere; none tried in this workspace |
| A write of several files is all or nothing, or says what it did (4) | in part | "says what it did" can be built; all-or-nothing over several files needs more than a rename, and was not examined |
| A theorem counts only if shipped code calls the function (7) | take in | the facts meet the claims (#277) |
| Everything in the source is on the picture (5) | stays | the product's coverage objective |
| A finished page, slide or window is measured (5) | in part, not examined | for pictures the product audits its own output; for a window, nothing yet |
| Time from key to screen, frame time, start, memory (9) | out of reach, in part | NM6; counted work for part |
| Behaviour in each terminal, with few colours (5) | out of reach here | a set of real terminals; not tried |
| Keyboard for every task, screen reader, translation (3) | in part, not examined | linters and tests exist in the GUI product (K32); screen reader and translation: nothing yet |
| One source of colours, keys or marks for several programs (6) | in part | generated files equal their generator's output; the data is a product's |
| Two parts that do one job agree (5) | in part | a runner for sampled comparison |
| Comparison with the real tool over its versions (5) | stays | needs the real tool |
| Sentences in documents agree with the program (7) | out of reach | NM5; names, counts and tables can be generated |
| Tests and timing give one verdict on a loaded machine (3) | out of reach | NM6 |
| Known security advisories for dependencies (3) | stays | borrow a tool in the image |
| Who made a release can be checked (4) | stays | with the release |
| Evidence made on one machine holds on another (2) | in part | one image pinned by digest (#306) |
| Example files shared across repositories (3) | in part | examples shared across a seam; not tried |
| What a command line will change, before it runs (3) | stays | the product's preview |
| What is known after a reply was lost (4) | out of reach, in part | only the part that did the effect can say so (#358, question 3) |
| A limit that the design cannot pass is shown before code exists (1) | done in the method | the "limit" shape, accepted on 2027-01-01 |
| The same commit builds the same bytes (3) | stays | with the build |
| Acceptance by use: an owner's walk, a trial (5) | out of reach | it is the owner's judgement |
| One command, or one image, that runs all formal checks (2) | take in | #307; one image |

## D. What this sizes

The packages below are where the tables cluster. Each would be one or more RFCs. The order is by
what rests on what, not a schedule, and no effort is estimated: nothing was measured.

| # | Package | Serves | Replaces, by the inventory's counts | Waits for |
|---|---|---|---|---|
| 0 | Bedrock: the open issues | O1 | — | nothing |
| 1 | One entry point and a result that says what it left out | O1; K36, K45 | 5 wrapper scripts | charter D2, D3 |
| 2 | One source for tauten's own lists: rules, claims, audited theorems, wiring, the table of joins, the agent guide | O2 | six lists kept by hand (inventory H2) | charter D4 |
| 3 | The proof gate, once: audit, gate script, derived claims, a caller for each claim, paired claims | O1, O2; K36 | 12 audits (6,779 lines), 11 gate scripts, 6 translation scripts | #301, #372, #373; charter Q3 |
| 4 | A loosening is counted | O3; K45 | four ratchet files and two locks as the only memory | charter D5, D6; an identity for a check across commits |
| 5 | Checks are seen to fail, within the cost limit | K37 | 8 runners (7,126 lines); the 5 `calibrate.py` are retired, not replaced | a measured run (#301); charter D7 |
| 6 | The world as code: a fake host, exploration, replay | O2; K06, K07, K12, K39 | 4 fake file systems (7,778 lines), 8 model runners (4,020), 7 differential harnesses (4,641) | charter Q3, Q4 |
| 7 | A kit for terminal programs: layout laws, contrast, key rules, frame rules, cleaning | K19, K27 to K30 | about 12,300 lines in 19 copies | the deletion test: two products agree to delete theirs |
| 8 | One statement at several strengths | K01, K02, K05 | — | the bake-off; charter Q3 |

Out of this sizing, by verdict: everything marked "stays" (15 kinds, 6 jobs), and everything out of
reach (1 kind).
