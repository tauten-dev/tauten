# World charter: tauten

Status:    draft. Nothing is answered. Sections 2 and 3 are provisional on D1.
Brief:     [decision-brief.md](decision-brief.md), **draft, unsigned**
Inventory: [world-inventory.md](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory.md) at `6f0488c`, a dated snapshot on branch `charter/world-inventory-2027-01-01`; "products" is `world-inventory/products.md` there
Code read: tauten `71ab0b7`
Nothing in this charter was run unless marked [run].

## 1. The world

### Entities
| Entity | What it is | Inventory |
|---|---|---|
| Product source | a project's Rust at one commit; the one source | N1–N3 |
| Construct | a type, macro or marker of tauten in product code | K1–K34, N5 |
| Check | what can turn a run red: rule, test, proof, search | U5, U11–U13 |
| Join | a construct and the check that relies on it | J1–J34 |
| Statement | a property claimed of product code, with its strength | G1–G79; products 3 |
| Derived thing | what a check reads besides the source: facts, translated Lean, locks, lists | N4, N12, N17; H2 |
| World description | what users, crashes and other programs may do; hand-written | J24; products 5.2 |
| Policy | budgets, exemptions, ratchets, bounds | N11–N13 |
| Run, result, release | one execution on one commit, green or red; a version products pin | N2, N14, N15, N22 |

More: inventory A and T1.

### Outside actors
| Actor | What it can change without tauten | Inventory |
|---|---|---|
| An agent that wants green the cheapest way | policy, markers, locks, facts, the proof script, the checks | A1–A5 |
| A second agent that takes a project over | any second copy of a list or model | H2; brief 1 |
| An adopter on an old version | nothing; meets a newer library or checker | A13, J29 |
| The owner, who reads only the result | accepts and releases; reads no code, model or proof | H5; brief 1 |

More: inventory B.

### Verbs
`cargo tauten`: O extract, check, audit, advise (V1–V3, V9); B five reports that write locks and ratchets (V4–V8), proofs (V13); C init, emit-lean, proofs extract, split-lean (V10–V12, V14, V15).
Library, macros and Lean package give no verdict (U1, U2, U13). Described, not shipped: 20 (C2).

### Seams
Ledger: none exists.

| Sibling | tauten needs | tauten provides | Ledger row |
|---|---|---|---|
| Nine adopters | a fresh run by each one's own runner (H6), gate script and audit | exit status, findings, locks, types, the image | none; pins only (products 7); consumer assumes shipped (#334, #370) |
| The owner's Buildbot | a run on the exact commit | a gate to run | none; consumer assumes shipped (#343) |

### Assumptions
M1. The compiler is right about the code it checked.
M2. Each translator and prover is right for what it accepts (`proofs/TRUST.md`).
M3. The Buildbot runs the commit it names; a product's agent cannot change it.
M4. History below the base of a comparison is not rewritten.

## 2. Objectives

### O1. Safety: an honest result
Statement:  No run reports green for a product, or a strength for a statement, that the run did not establish; whatever it set aside (an exemption, a part not checked, a bound) is in the result.
Protects:   T2, T5.
Parameter:  D2, D3.
Status:     proposed
Evidence today: proved for the kernel functions of U12, under assumptions; example tests for refusals of `check`; none that a green `proofs` checked a claim (T4).
Check to write: invariant with the agent's moves written out, on the binary.

### O2. Faithfulness: one source
Statement:  Whatever a result rests on besides the product's Rust (a translation, a list, a table, a world description) is made again from the Rust and compared in the same run, or is tied to it by a check that fails when the two part.
Protects:   T1, T3.
Parameter:  D4; default Q2.
Status:     proposed
Evidence today: example tests for stale facts and a changed translation; none for hand-kept lists (H2) or a world description (J24).
Check to write: two-world property over two versions of the source, on the binary.

### O3. Safety: a loosening is counted
Statement:  Between a base and a commit, every change that lets more pass (a raised budget, a new exemption, a lock recorded again, a removed marker, a deleted or changed check) is counted by kind in the result, and a release lists them.
Protects:   T2, T5.
Parameter:  D5, D6.
Status:     proposed
Evidence today: proved for `ratchet_check`, for counts it is given; none that a policy, lock or check is compared with an earlier one (A1–A3).
Check to write: one-way measure; each move of the first actor, on the binary.

### 2b. Why each objective is here          (not given to the writer of its check)
O1: `cargo tauten proofs` passes with zero claims `[doc]`, #334, open; fixed once (#51), then lost. More: T4.
O2: a claimed function that no closed theorem depends on passes `[doc]`, #372, open. More: H2, MJ.
O3: `--record` overwrites a lock and compares nothing `[read]`, A3, not filed. Earlier: #252, closed.

## 3. Decisions

### 3a. Asked now
| id | Question | Options | Proposed, and why | Against the proposal | Answer |
|----|----------|---------|----------|----------------------|--------|
| D1 (contested) | Is section 1 the world? | (a) yes. (b) name what is missing or wrong. | a | Three products have models and no Rust; 106 rows rest on TLA+ or Alloy (products 1, 4). | |
| D2 (contested) | O1: for which statements must green answer? | (a) tauten's rules, and the claims a product lists. (b) a, and tauten's words for evidence in a product's documents. (c) every guarantee a product states (cannot be met: a tool cannot tell a promise from a description). | a: makes #334 a failure | Under (a), "proved in Lean" in six documents is no failure (#300). | |
| D3 (contested) | O1: when is something "in the result"? | (a) a file in the repository says it. (b) the run prints, by kind, what it set aside and did not check. (c) b, and a record tied to the commit. | b: the owner reads runs | Three products forbid receipt stores, three require them (products 9). | |
| D4 (contested) | O2: what must be derived or tied? | (a) what tauten generates. (b) a, and every list or table a verdict reads. (c) b, and each world description behind a claim: tied, or printed as "not tied". | c: makes #372 a failure | No way was found to derive a world from the Rust (#357). 106 rows would print "not tied". | |
| D5 (contested) | O3: counted against which base? | (a) the commit before. (b) where the branch left main. (c) b, and since the last release. (d) only with the owner's word (cannot be met by a tool: an agent can write those words). | c: the owner reads releases | An unread count is one more written rule (products K45: 21 of 29 rest on text alone). | |
| D6 (contested) | O3: what counts? | (a) policy. (b) a, and a product's checks: a deleted test, a removed claim, a lowered bound. (c) b, and tauten's own checks. (d) only statements made weaker (cannot be met: weaker and stronger look alike without a proof). | c: the first actor's reach | Two products forbid ratchet files (products 9). Matching by name failed twice (#184, #298). | |

### 3b. Stated defaults                 (in force unless the owner strikes one)
| id | Choice | Default | Why this default |
|---|---|---|---|
| Q1 | O1, O3: which agent | writes the product's repository only | narrowest holding #334, A3 |
| Q2 | O2: "the Rust" | as the compiler sees it | T1 |

### 3c. Deferred
| id | Question | Decided when | Until then, checks assume |
|---|---|---|---|
| Q3 | Which tool gives the bounded and proved strengths; does Lean stay | the bake-off's results exist and are checked | the present routes |
| Q4 | Does a world written in Rust replace hand-written ones | one world is replayed on its built program (#355) | "not tied" |
| Q5 | Is a bounded cost of a run an objective; its number | the owner admits the kind to the menu; one run is measured (#301) | brief B3 |

## 4. Menu entries not chosen
Controllability (an adopter's way to the next version; J29) and Coverage (what one major held is in the next; H1): present. Next sign-off; until then brief B4.
Closure (P1–P13), Idempotence and determinism (C1–C7): present.

## 5. Pointers
Prose against code: 14 (C3), filed. Joins stated, not in the code: 11 (MJ).
Strong statements: 12 (I). No issue yet: A3, a seam ledger.
Earlier claims, not evidence: inventory J.
Not signed: [candidates and ideas](world-charter/objectives-tested.md), [two layers](world-charter/two-layers.md), [reach](world-charter/reach.md).

## 6. Acceptance record
| id | Answer | The owner's words | Date | Where said |
|----|--------|-------------------|------|------------|

No row is answered. Only the owner's own words fill this table.

## 7. Amendment log
| # | Date | What changed | Why (evidence) | Signed |
|---|---|---|---|---|
