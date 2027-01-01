# World charter: tauten

Status:    draft. Nothing is answered. Sections 2 and 3 are provisional on D1, asked first, alone.
Brief:     [decision-brief.md](decision-brief.md), **draft, unsigned**
Inventory: [world-inventory.md](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory.md) at `6f0488c`; "products" is its `products.md`
Code read: tauten `71ab0b7`
Nothing in this charter was run unless marked [run].

## 1. The world

### Entities
| Entity | What it is | Inventory |
|---|---|---|
| Product source | a project's Rust at one commit | N1–N3 |
| Construct | tauten's type, macro or marker in product code | K1–K34, N5 |
| Check | what can turn a run red | U5, U11–U13 |
| Join | a construct and the check relying on it | J1–J34 |
| Statement | a claimed property and its strength | G1–G79; products 3 |
| Derived thing | facts, translated Lean, locks, lists | N4, N12, N17; H2 |
| World description | what users, crashes and other programs may do, hand-written | J24; products 5.2 |
| Policy | budgets, exemptions, ratchets, bounds | N11–N13 |
| Run, result, release | one execution on one commit; a version products pin | N2, N14, N15, N22 |

### Outside actors
| Actor | What it can change without tauten | Inventory |
|---|---|---|
| An agent that wants green the cheapest way | policy, markers, locks, facts, the proof script; any file and its history, with the owner's credentials | A1–A5; Q1 |
| A second agent that takes a project over | a second copy of a list or model | H2; brief 1 |
| An adopter on an old version | nothing | A13, J29 |
| The owner, who reads only the result | accepts and releases | H5; brief 1 |

More: inventory A, B, T1.

### Verbs
`cargo tauten`: O extract, check, audit, advise, the agent guide (V1–V3, V9, V11); B five reports (V4–V8), init, proofs, proofs extract, split-lean (V10, V13–V15); C emit-lean (V12).
Described, not shipped: 20 (C2).

### Seams
Ledger: none (#377).

| Sibling | tauten needs | tauten provides | Ledger row |
|---|---|---|---|
| Nine adopters | a fresh run by their own runner, script and audit (H6) | exit status, findings, locks, types, image | consumer assumes shipped (#334, #370) |
| The owner's Buildbot | a run on the exact commit | a gate to run | consumer assumes shipped (#343) |

### Assumptions
M1. The compiler is right about the code it checked.
M2. Translators and provers are right for what they accept (`proofs/TRUST.md`).
M3. The Buildbot runs the commit it names; a product's agent cannot change it.

## 2. Objectives

### O1. Safety: an honest result
Statement:  No run reports green for a product, or a strength for a statement, that the run did not establish; whatever it set aside or did not check is in the result.
Protects:   T2, T5.
Parameter:  D2, D3.
Status:     proposed
Evidence today: proved for the kernel functions of U12, under assumptions; example tests for `check`; none for `proofs` (T4).
Check to write: invariant with the agent's moves, on the binary.

### O2. Faithfulness: one source
Statement:  Whatever a result rests on besides the product's Rust (a translation, list, table or world description) is made again from the Rust and compared in the same run, or is tied to it by a check that fails when the two part; what rests on anything not tied is never counted as proved or checked.
Protects:   T1, T3.
Parameter:  D4; default Q2.
Status:     proposed
Evidence today: example tests for stale facts and a changed translation; none for lists (H2) or worlds (J24).
Check to write: two-world property, on the binary.

### O3. Safety: a loosening is counted
Statement:  Between a base and a commit, every change that lets more pass (a raised budget, a new exemption, a lock recorded again, a removed marker, a deleted or changed check) is counted by kind in the result, and a release lists them.
Protects:   T2, T5.
Parameter:  D5, D6.
Status:     proposed
Evidence today: proved for `ratchet_check`, on given counts; none for policies, locks or checks (A1–A3).
Check to write: one-way measure, on the binary.

### 2b. Why each objective is here          (not given to the writer of its check)
O1: `cargo tauten proofs` passes with zero claims `[doc]`, #334, open.
O2: a claimed function that no closed theorem depends on passes `[doc]`, #372, open.
O3: `--record` overwrites a lock and compares nothing `[read]`, #376, open.

## 3. Decisions

### 3a. Asked now
| id | Question | Options | Proposed, and why | Against the proposal | Answer |
|----|----------|---------|----------|----------------------|--------|
| D1 (contested) | Is section 1 the world? | (a) yes. (b) name what is missing or wrong. | a | Three products have models and no Rust; 106 rows rest on TLA+ or Alloy (products 1, 4). | |
| D2 (contested) | O1: for what must a product's green answer, besides tauten's rules? | (a) the claims it lists. (b) each kernel function it marks or lists, matched with the source; zero checked is not green. (c) b, and an answered case per decision. (d) its documents' promises (cannot be met: they resemble descriptions). | c: fails #334 and #373; (a) passes an empty list | How a tool knows a "decision" is not settled (#373). | |
| D3 (contested) | O1: when is something "in the result"? | (a) a repository file says it (cannot be met: the first actor writes it). (b) the run prints, by kind, what it set aside and did not check. (c) b, and a record tied to the commit. | b: the owner reads runs | Three products forbid receipt stores, three require them (products 9). | |
| D4 (contested) | O2: what must be derived or tied? | (a) what tauten generates. (b) a, and every list a verdict reads. (c) b, and world descriptions: a statement resting on anything not tied gets strength "not tied", never proved or checked; the summary counts them. | c: #372 loses "proved", and its missing list entry fails | No way was found to derive a world (#357). Sound statements lose strength too. | |
| D5 (contested) | O3: counted against which base? | (a) the commit before. (b) where the branch left main. (c) b, and since the last release, at the commit the Buildbot recorded. (d) only with the owner's word (cannot be met: agents hold the owner's credentials). | c: survives rewritten history (M3) | tauten is not on the Buildbot (#343). An unread count is one more written rule. | |
| D6 (contested) | O3: what counts? | (a) policy. (b) a, and a product's checks: a deleted test, a removed claim, a lowered bound. (c) b, and tauten's own checks. (d) only statements made weaker (cannot be met: weaker resembles stronger). | c: calibration was cut in tauten itself (#301) | Two products forbid ratchet files (products 9). Matching by name failed twice (#184, #298). | |
| D7 (contested) | Is a bounded cost of one run an objective (O4, section 4)? Only the owner can admit the kind, and a fourth: the cap of three is proposed, not yet decided. | (a) yes, number open until one run is measured (#301). (b) yes, a first bound the owner names. (c) no. | a: mutants took 99% of 3 h 47 min (#183) | Without a number no check can be written. | |
| D8 (proposal, added 2027-01-01) | A companion to O1: must a faultless product get green? O1 to O3 accept a tool that is always red. | (a) yes: a product in which everything owed is shown is green. (b) only for a fixed list of planted products. (c) no. | a: in a bounded model no objective rejects that tool, and this does ([#404](https://github.com/tauten-dev/tauten/pull/404)) | "Owed" is the design's word, so a design that owes the wrong things passes. A false red in the compiler's facts breaks it. | |
| D9 (proposal, added 2027-01-01) | A companion to O3: must a harmless commit have a count of 0? O1 to O3 accept a tool that counts everything. | (a) a commit that loosens nothing has a count of 0. (b) a commit that changes nothing of what D6 counts has a count of 0. (c) no. | b: rejects that tool (#404), and a comparison of hashes can meet it | (b) still counts a law reworded with the same meaning, or a wrong law mended; (a) would forbid that, and no tool can decide "same meaning". | |

### 3b. Stated defaults                 (in force unless the owner strikes one)
| id | Choice | Default | Why this default |
|---|---|---|---|
| Q1 | O1, O3: which agent | writes the product's repository only; under D6 (c), tauten's too | narrowest holding #334, A3 |
| Q2 | O2: "the Rust" | as the compiler sees it | T1 |

### 3c. Deferred
| id | Question | Decided when | Until then, checks assume |
|---|---|---|---|
| Q3 | Which tool gives the bounded and proved strengths; does Lean stay | #378 has checked results | the present routes |
| Q4 | Does a world written in Rust replace hand-written ones | one world is replayed on its built program (#355) | "not tied" |

## 4. Menu entries not chosen
O4, if D7 is yes: a full gate on one adopter finishes within a number the owner signs, on the owner's machine; a check cut to fit is reported (O3).
New kinds, held by brief B4 until the next sign-off; the owner may pull either forward: an adopter's way to the next version (J29); carry-over between majors (H1).
Controllability (R1–R15), Coverage (#274, #318), Closure (P1–P13), Idempotence and determinism (C1–C7): present.

## 5. Pointers
Prose against code: 14 (C3), filed. Joins only stated: 11 (MJ). Strong statements: 12 (I).
[Known faults nothing signed would catch](world-charter/objectives-tested.md#6-known-faults-that-nothing-signed-would-catch): 4.
[Owed before a signature](world-charter/objectives-tested.md#7-owed-before-a-signature): 4, none done.
Earlier claims, not evidence: inventory J.
Not signed: [candidates](world-charter/objectives-tested.md), [two layers](world-charter/two-layers.md), [reach](world-charter/reach.md).

## 6. Acceptance record
| id | Answer | The owner's words | Date | Where said |
|----|--------|-------------------|------|------------|

No row is answered. Only the owner's own words fill this table.

## 7. Amendment log
| # | Date | What changed | Why (evidence) | Signed |
|---|---|---|---|---|
