# Decision brief: tauten

Status: **draft.** Quotations: in session, 2027-01-01; spelling tidied with the owner's leave, wording otherwise as said. [Reasons](decision-brief/options.md).

## 1. Problem

- "if we have two sources of truth things fall apart"
- "another agent can take over the project and drift them apart, the only reason tauten worked for us is because you see it on runs, CI, ... etc. it is on your face and you can't easily work around it"
- "we had hours of running mutants, strain on the PC and slowness for all projects"

## 2. Tasks

| | Task |
|---|---|
| T1 | "one source of truth {the rust code}, everything else is derived or at least linked to it in some way (as a CI gate, or something)" |
| T2 | "a rewrite is a totally acceptable outcome, we need to aim for tauten to be the umbrella unifying all of these machineries, think of it as the agent gauntlet" |
| T3 | "expose user space constructs that just helps the runtime checks, like the two layers worked in tandem" |
| T4 | "account for all of our existing different products and their guarantees / needs"; "we have a good mix here of CLI, TUIs, gui apps, ... etc. and we have lean laws / TLA ... etc. laws on the drawing, implementation correctness" |
| T5 | "make our flow as smooth as we can reach ... the iron cast bedrock" |

## 3. Non-goals

- "I really don't want us to hand write the model"
- "please don't turn 3.0 into another slop"
- Fixing 2.x (B1: rewrite, as 3.0; so B2): "I'm leaning towards rewrite, no need to waste time on fixing 2.0 ..."; then "yes stop 2.0 and save the tokens and compute for 3.0" ([in full](OWNER-DECISIONS.md#settled))

Not a constraint: "don't constrain yourself, lean doesn't need to stay, veil doesn't either, even rust (although this one is bigger, but you get the point)"

## 4. What exists already

tauten 2.x: 19 surfaces, 34 constructs, 22 rules; 23 pairings of a construct with a check, and 11 more that documents state and the code lacks ([inventory](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory.md), T1 and joins) `[doc]`. It lists 20 things a green result does not cover (T4) `[doc]`.

The products: 16, with 1,380 guarantees of 46 kinds. 28 jobs are written by hand in more than one repository (products, sections 3 and 5) `[doc]`. Nine adopters use five versions (section 2) `[doc]`.

Against T1: on the translated route, decisions come from the Rust. In seven products 136 rows rest on Lean models written by hand (products, M02) `[doc]`. Each product's world is hand-written; the one tool tried did not remove that (#357) `[doc]`.

Tools that start from the Rust (Kani, proptest, bolero, Verus, Creusot) are being measured against the present Lean route (#378). **Awaiting the bake-off.** The owner dropped Verus on 2026-12-18; a review declined Verus and Creusot (#358) `[doc]`. The owner's words in section 3 are later.

Cheapest step, as a heuristic: borrow the compiler, translators, provers, test libraries and parsers as shipped; generate what is kept by hand; build only the pairings of constructs with checks.

## 5. Cancel conditions

Not stated.

## 6. Effort

"I'm willing to invest in tauten say for weeks"

## Open questions

| | Question | Options | Recommended, not decided | Against |
|---|---|---|---|---|
| B3 | Stop or look again when? | cost; no use; failed candidate; better tool. Look after three checks | all | No numbers, dates |
| B4 | Four guards? | (a) conditions. (b) advice | a | Slower merges |
| B5 | Checks live where? | Lean; Rust-first; both | none (#378) | — |
| B6 | For whom? | (a) owner, agents. (b) also adopters, claim readers | b | No task names readers |

B3, B4: the owner's words on pace, not an answer to either row: [quoted here](decision-brief/options.md#12-after-the-owners-answer-2027-01-01).

Signed: no.

## Log
2027-01-01 B1, B2 answered (owner, in session).
