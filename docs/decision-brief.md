# Decision brief: tauten, the next foundation

Status: **draft, unsigned.** Sections 1, 2, 3 and 6 quote the owner; section 5 is empty. Reasons: [options](decision-brief/options.md), an agent's analysis, not signed.

## 1. The problem

- "if we have two sources of truth things fall apart" (in session, 2027-01-01)
- "another agent can take over the project and drift them apart, the only reason tauten worked for us is because you see it on runs, CI, ...etc. it is on your face and you can't easily work around it" (same)
- "we had hours of running mutants, straign on the PC and slowness for all projects" (same)

## 2. Tasks to be served

| T | Task | Source |
|---|---|---|
| T1 | "one source of truth {the rust code}, everything else is derived or at least linked to it in some way (as a CI gate, or something)" | in session, 2027-01-01 |
| T2 | "the umbrella unifying all of these machinaries, think of it as the agent ganlet" | same |
| T3 | "expose user space constructs that just helps the runtime checks, like the two layers worked in tandum" | same |
| T4 | "account for all of our existing different products and their guarantees / needs" | same |
| T5 | "make our flow as smooth as we can reach ... the iron cast bedrock" | same |

## 3. Non-goals

- "I really don't want us to hand write the model" (same)
- "please don't turn 3.0 into another slop" (same)

## 4. What exists already

tauten 2.x: 19 surfaces, 34 constructs, 22 rules; 23 pairings of a construct with a check, and 11 more that documents state and the code lacks ([inventory](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory.md), T1 and joins) `[doc]`. It lists 20 things a green result does not cover (T4) `[doc]`.

The products: 16, with 1,380 guarantees of 46 kinds. 28 jobs are written by hand in more than one repository (products, sections 3 and 5) `[doc]`. Nine adopters use five versions (section 2) `[doc]`.

Against T1: the decisions are already translated from the Rust. What is written by hand beside it is each product's world, and no tool tried removes that (#357) `[doc]`.

Tools that start from the Rust (Kani, proptest and bolero, Verus, Creusot) are being measured against the present Lean route. **Awaiting the bake-off.** Nothing is said about them here.

Cheapest step, as a heuristic: borrow the compiler, translators, provers, test libraries and parsers as shipped; generate what is kept by hand; build only the pairings of constructs with checks.

## 5. What would cancel this

Not stated. See B3.

## 6. Effort before looking again

"I'm willing to invest in tauten say for weeks" (same). See B3.

## Open questions

| id | Question | Options | Recommendation (not a decision; the owner decides) | Against |
|---|---|---|---|---|
| B1 | Which path? | (a) keep 2.x, finish Bedrock. (b) rewrite. (c) keep the core, finish Bedrock, then change part by part, against signed objectives | c | Two lines of work at once |
| B2 | One major or two? | (a) Bedrock and foundation together. (b) Bedrock first | b | Adopters move twice |
| B3 | What stops it, and when to look again? | cost; no use; a failed candidate; a better tool. Look after Bedrock and three checks | all | Numbers unmeasured; no date |
| B4 | Four guards as conditions? | (a) yes. (b) advice | a | Slower merges |
| B5 | Where do checks live? | Lean; a Rust-first tool; both | none: awaiting the bake-off | none proposed |
| B6 | Who is it for? | (a) the owner and agents building under it. (b) also adopters and a reader of a claim | b | No task names a reader |

Signed: not signed.

## Log
