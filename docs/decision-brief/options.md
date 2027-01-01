# Options behind the decision brief

An agent's analysis for the open questions B1 to B6 of the [decision brief](../decision-brief.md).
**B1 and B2 were answered on 2027-01-01; [section 12](#12-after-the-owners-answer-2027-01-01) says what no longer applies.**
Nobody signs this page. It is evidence and proposals; the owner's answers go into the brief, in the
owner's words. Nothing here is accepted, scheduled or built.

Marks: `[run]` I ran the command named and saw this; `[doc]` an issue, a document or the inventory
says so and I did not check the code; `[inferred]` my conclusion from what is cited. "The inventory"
is [tauten's own](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory.md)
and ["products"](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory/products.md),
both at `6f0488c`.

Every recommendation below is a **Recommendation (not a decision; the owner decides)**, and each
has the strongest point against it beside it.

## 1. Words used

| Word | Meaning here |
|---|---|
| Green | a run that ends with "no failure" |
| Gate | the set of checks that must be green before a merge or a release |
| Adopter | a project that uses tauten |
| Kernel | the small part of a program that takes its decisions, written as plain functions with no input or output |
| Claim | one property of one kernel function, with a proof |
| Mutant, planted fault | a copy of the code broken on purpose, to see whether a check notices |
| Calibration | running the checks against such broken copies |
| Derived | made by a program from the Rust, and made again and compared on every run |
| Bedrock | the open milestone "a green result means something", with its issues |

## 2. Who is served (B6)

| Reader | What they need | Where it shows |
|---|---|---|
| The owner, who reads the result and not the code | A result short enough to read, that says what was checked, what was not, and what was loosened | brief, section 1; the flow's rule that no model, proof or solver output is put to the owner as the thing to accept |
| An agent that builds under tauten | The cheapest way to a green result is the correct one. One entry point. Messages that name the fix | inventory B, A1 to A5; H3 (false findings led to wider policies); H6 (each adopter writes its own runner) `[doc]` |
| An adopter | A version that stays sound, a written way to the next one, a run that is fast | inventory T3; products, section 2: nine adopters on five versions `[doc]` |
| A reader of a claim, who meets the word "proved" in a product's text | Each claim names what was checked, how strongly and under which assumptions | inventory H5 and I (12 strong statements); products K36 `[doc]` |

No task in the brief names the fourth reader. That is why B6 is asked.

**Recommendation:** (b), all four. *Against:* a reader outside the owner's projects is served by
documents, and documents are where claims ran ahead of evidence before (section 3, row 5).

## 3. What the two earlier lines cost

There was no 1.x line: the tags go from 0.12.0 to 2.0.0 `[run: git tag]`.

| # | What happened | Source |
|---|---|---|
| 1 | Running mutants was 99% of one full proofs run of 3 h 47 min | #183 `[doc]` |
| 2 | The replacement runs in 9.2 s. It is a different test: each claim is now tried against one change, "replace the body by a panic", and the run stops there | `CHANGELOG.md`, 0.12.0; #301 `[doc]` |
| 3 | From the first commit of the 2.0 checker to the cutover: 63 minutes. No pull request was opened between 27 December and 1 January | `git show -s --format=%ci c358682 049f6f9`; `gh pr list --state all` `[run]` |
| 4 | The rewrite lost five fixes and two regression tests. Test functions went from 740 to 32. No list of what to carry over was found | #273, #333, #334, #335, #336; #337, #338 `[doc]`; `git grep -c '#\[test\]' v0.12.0 -- '*.rs'` and the same for `v2.0.0` `[run]` |
| 5 | A statement stood in six places that the theorem does not say | #300 `[doc]` |
| 6 | "Green, and nothing was checked" happened five times. One was fixed in November and came back in the rewrite. A release was also published while its proof job was cancelled (#53) | #51, #143, #228, #299, #334 `[doc]` |
| 7 | Matching things by their printed name failed in both lines | #184, #298, #96 and #273, #339 `[doc]` |
| 8 | Twelve issues came from the adopters' first day on 2.0. Later faults were found by adopters and by a second session, not by tauten's gate | #226 to #237; #248, #256 `[doc]` |
| 9 | Nine adopters use five versions; one is still on 0.6.0 | products, section 2 `[doc]` |

Read together `[inferred]`: the faults were not where the proofs were. They were in the code around
the kernels, in statements stronger than their evidence, and in steps nobody checked a second time.
A rewrite does not fix those by itself; it did not in December.

## 4. The paths (B1)

**(a) Keep 2.x and finish Bedrock.** The next major is the Bedrock work and nothing more (#349).

- *Gives:* the known wrong green results end (inventory T4). Cheapest for adopters. Every item is a
  concrete issue.
- *Strongest point against:* Bedrock mends faults one by one and leaves their causes. Four of the
  five ways a check recognises a construct are text or names (inventory, joins). The same list is
  kept by hand in six places (H2). Nothing compares a policy with an earlier one (A1 to A3). T2 and
  T4 of the brief stay unserved: none of the 28 hand-written jobs moves.

**(b) Rewrite.** A new line written to the charter, then a cutover; or built beside 2.x, with each
adopter moving when its own gate passes.

- *Gives:* identity, one source, an honest result and counted loosening can be built in from the
  first line. Nothing old constrains the design.
- *Strongest point against:* both earlier replacements lost work that was paid for (section 3, rows
  3 and 4), and their faults were found afterwards by adopters. A new reader of the compiler's
  output meets every form of the code again (pull request #332 counted 12 of 38 cases of indexing reported). And
  no measurement yet says the core of 2.x is the wrong base: the one investigation that ran kept
  the machine library (#357). Built beside 2.x, every Bedrock fix is made twice.

**(c) Keep the core, finish Bedrock, then change one part at a time.** The core is the reader of
the compiler's output, the two proved kernels and the machine library. Each later change is an RFC
that names the signed objective it serves and the counterexample that shows the need (steps 3 and 4
of the flow). A part is replaced only when a check or a measurement says so.

- *Gives:* adopters get sound results first. The charter's objectives are tried on the shipped
  tool, so the first evidence for any rebuilding is a failing case and not an argument.
- *Strongest point against:* it can cost both ways: the Bedrock debt and new machinery, with no
  clean cut. Scope grows one reasonable step at a time; that is how 0.x reached 45 rules. Steps 4
  to 6 of the flow have never been run, so the path rests on a method that is itself untried.

**Recommendation:** (c).

**What would change it.** Each of these is something one can see.

- *To (b), the whole:* the checks of O1 and O2 run on 2.x and give counterexamples, and the RFCs
  that answer them replace both the reader of the compiler's output and the proof gate. Then little
  of the core is left to keep, and a rewrite is the honest name. The owner has said that "a rewrite is
  a totally acceptable outcome".
- *To (b), for one part:* the bake-off (#378) records a tool that starts from the Rust passing the
  six controls (section 6) at a lower cost than the present route.
- *To (a):* once Bedrock has shipped and #376 is closed, the objective checks run and report no
  counterexample. Then the objectives add nothing and there is nothing to build beyond Bedrock. Before
  that it cannot happen: #376 is open and is a counterexample to O3.

## 5. One major or two (B2)

The owner decided on 1 January 2027 that the next release is a major version made of Bedrock work
(#310, decision 4; #349).

So "one major or two" is no longer open. What is open: does the foundation ship inside that major or
as the one after it, and what is each called? The next major after 2.x is 3.0 by its number. The same
decision puts a second major later, in which the defaults flip together after the rehearsal.

- (a) Inside: hold the next major until the foundation is ready. 3.0 is Bedrock and the foundation.
- (b) After: ship 3.0 when the conditions of #349 hold. They are named issues, not the whole of the
  Bedrock milestone. The foundation is 4.0, part by part, and the flip of the defaults can share it.

**Recommendation:** (b). Of nine adopters three are on 2.11.1 and the rest on older versions
(products, section 2); for 2.11.1 the inventory lists 20 things a green result does not cover (T4).
Weeks of waiting keep them there.

*Strongest point against:* the owner has used "3.0" for the foundation ("please don't turn 3.0 into
another slop"), and under (b) 3.0 is only the repairs. And adopters move at least twice, three times if
the flip does not share the foundation's major. On 28 December six projects moved twice in one day
(their histories), and every adopter already has an open issue for the next major `[doc]`. Bedrock work on a part that is
later replaced is spent twice; so Bedrock items on parts whose future waits for the bake-off should
be the smallest fix that fails closed.

## 6. Where checks live (B5)

"Where a check lives" means: in which tool a statement about the Rust is checked, and what has to
be written beside the Rust for it. T1 asks that nothing beside the Rust is a second source.

A bake-off (#378) is measuring tools that start from the Rust against the present Lean route, on one
kernel, with six controls:

1. a guard changed so that a forbidden operation passes;
2. a decision replaced by one that always refuses;
3. a refactor that keeps behaviour;
4. the Rust changed and the derived file not updated;
5. an assumption that is not true of the Rust;
6. the same result with the present library alone.

Two of the tools were set aside before. The owner dropped Verus on 2026-12-18, and the review in #358
declined Verus and Creusot, each as "a second way of proving Rust with a standing cost". The owner's
"lean doesn't need to stay" (brief, section 3) is later than the first. Measuring a tool does not adopt
it, and the accepted rule still allows one tool on trial at a time (`objectives.md`, section 8).

Results will be recorded in #378. They were not in when this was written. **Every measured cell waits for them, and no route
is recommended.**

| Route | In use today | Written by hand beside the Rust | Turns red when the Rust changes alone | Cost of a run | The six controls |
|---|---|---|---|---|---|
| Lean, through Charon and Aeneas (the baseline) | tauten and nine products (products, M01: 172 rows) `[doc]` | the world and the proofs; the translation is generated and compared (inventory G10) `[doc]` | the comparison, then the proofs that use the function; #372 shows a claimed function no closed theorem depends on `[doc]` | awaiting the bake-off | awaiting the bake-off |
| Kani | outside tauten, in three products (M08: 9 rows) `[doc]` | awaiting the bake-off | awaiting the bake-off | awaiting the bake-off | awaiting the bake-off |
| proptest, bolero | property tests in nine projects, tauten among them (M11: 119 rows) `[doc]` | awaiting the bake-off | awaiting the bake-off | awaiting the bake-off | awaiting the bake-off |
| Verus | none; dropped on 2026-12-18 ([decisions](../OWNER-DECISIONS.md)) `[doc]` | awaiting the bake-off | awaiting the bake-off | awaiting the bake-off | awaiting the bake-off |
| Creusot | none: it is not among the machinery of products, section 4 `[inferred]` | awaiting the bake-off | awaiting the bake-off | awaiting the bake-off | awaiting the bake-off |

Three questions stay open until then, as #323 records: a bounded search harness, the size of the
Lean part, and replacing any part with a tool that starts from the Rust.

## 7. What would stop this, and when to look again (B3)

The owner has not said what would cancel the work. Four conditions are proposed. Each is something
one can see.

| # | Stop or shrink when | Why this one |
|---|---|---|
| S1 | A gate is over its signed cost twice running, and the only way found back under it weakens what a check can detect | section 3, rows 1 and 2 |
| S2 | A construct or check that tauten took in is used in production by fewer than two products a month after its release | in 0.11.0 no adopter depended on the library (2.0 RFC, line 43); in 2.x `Pool`, `StateCell`, `Machine` and `publish_atomic` are used in production by none of the four adopters read, of nine (inventory T3) `[doc]` |
| S3 | A release candidate fails its carry-over list, or an adopter's migration finds a wrong green that tauten's own gate passed, on two candidates running | section 3, rows 4 and 8 |
| S4 | A tool that exists already covers an objective at lower cost: then that part shrinks to carrying the tool | brief, section 4: borrow before building |

**The cost in S1.** Whether a bounded cost is an objective is asked in the charter, D7. The form is
proposed; the number is not. The only measured figures are of 2.x,
whose calibration tries one change per claim (#301). *Recommendation:* the owner signs two numbers,
one for the gate of every change and one for the run of a release, after one measured run of the
stronger calibration on the owner's Buildbot. Until then no number is in force, and any run slower
than the same project on 2.11.1 is reported with its time. *Against:* a number set late leaves the
first weeks without a limit; a number set early invites meeting it by testing less.

**When to look again.** *Recommendation:* when Bedrock has shipped and the checks for the charter's
three objectives have run on tauten itself. That is the first moment with counterexamples, or
without. *Against:* it is an event and not a date; the owner said "I'm willing to invest in tauten say for weeks".

## 8. Four guards, as conditions of the work (B4)

These come from section 3. They are proposed as conditions that a merge or a release must meet, not
as advice. Parts are already decided; the new part of each is marked.

| # | Guard | Already decided | New here |
|---|---|---|---|
| G1 | **A carry-over list, checked item by item.** Before a release that replaces or removes a part: a list of every rule, test, fix and behaviour of that part, made from the old tests and the changelog by a session that did not write the new part. Each item is marked kept (with the test that shows it), changed (with the reason) or dropped (with the owner's word). A release with an unmarked item does not ship | nothing | all of it |
| G2 | **A real adopter migration before a release.** At least two adopters, one with a proof gate, are moved in disposable copies; their gates and proofs run; the written way across (what turns red, and the fix for each) ships with the release | a rehearsal against two adopters (#309, #349) | one adopter with a proof gate; the written way across as a condition |
| G3 | **Independent verification before each merge** of a change that alters a verdict: someone other than the author runs it and tries to break it. A second round of fixes is checked again | for a release (#310, decision 2; `AGENTS.md`) | before the merge; second rounds |
| G4 | **A cost limit for mutation that is not met by weakening the test.** Seeing the checks fail has a signed cost. A change that lowers what calibration can detect (fewer kinds of change per claim, an early stop, fewer planted faults) is counted as a loosening and needs the owner's word. Where the cost and the strength cannot both be met, the owner chooses | mutation of the Rust code per release, perturbation inside Lean on every run (#310, decision 6; #303); calibration reports survivors (#301) | the link between the cost and the strength |

**Recommendation:** (a), conditions. *Strongest point against:* every merge that alters a verdict
then waits for a second session, on a project where 16 releases once shipped in three days; and G1
needs someone to read 740 old tests.

## 9. What it costs adopters

| | Known | Not known |
|---|---|---|
| The Bedrock major | Strop was measured once at 34 errors and the list was not kept (stropdev/strop#1284). Tympan: 16 new findings (tympan-dev/tympan#545). Collet: 20 edits in 7 files (collet-dev/collet#129) `[doc]` | Gripsack, Alder, Cadence, Writfold, Frisket. A run of each against the candidate settles it (#309) |
| Path (a) | one move | — |
| Path (b) | every adopter writes its policy and its proof wiring again | how much; nothing to measure yet |
| Path (c) | the Bedrock move, then a small move for each part that changes, each with its written way across (G2) | how many parts |
| Standing cost | five versions in use; five wrapper scripts that call tauten in a container; an `Audit.lean` in 12 products and a gate script in 11 (products, section 5) `[doc]` | how often the scripts outside any gate are run |

Agents do not open pull requests in Strop or Gripsack; findings go to their trackers (`AGENTS.md`).

## 10. Decided already, and not reopened here

- A release waits for a green run of the owner's own Buildbot on the exact commit, not for GitHub's
  (#310, decision 2; #343).
- Custom languages are dropped ([decisions](../OWNER-DECISIONS.md), 2026-12-28).
- New features wait for #298 to #302 (#310, decision 1).

Open, and not asked again here:

- Go for helper tools: "a preference and not a decision" ([decisions](../OWNER-DECISIONS.md), open
  item 7).
- Six steps in the flow, not nine: declined by the review in #358, which lists it "so that the owner can
  overrule". The owner has not answered that row.

## 11. What the brief does not decide

- Which tool carries which check (B5; awaiting the bake-off).
- Any verb, command, crate or file format: those are RFCs, after the charter is signed.
- What tauten takes in from the products. The [reach](../world-charter/reach.md) page sizes it; an
  RFC decides each piece.

## 12. After the owner's answer (2027-01-01)

The owner answered B1, in session: "I'm leaning towards rewrite, no need to waste time on fixing 2.0
because we need to do actual development for various projects on 3.0". Then, asked "Is it a rewrite, built
beside 2.x with the known holes as its entry exam?": "yes stop 2.0 and save the tokens and compute for 3.0".
That is path (b), as 3.0. It settles B2: there is no major made from 2.x first.

**No longer applies.** The text above is kept as it was written.

| Section | What |
|---|---|
| 4 | The recommendation of path (c), and "What would change it". The points against (b) stand as risks of the path taken |
| 5 | All of it: the two majors, the recommendation of (b) (3.0 as repairs, 4.0 as the foundation), and the decision on the next release that it starts from ([decisions](../OWNER-DECISIONS.md#settled)) |
| 7 | "When Bedrock has shipped" as the moment to look again: work on 2.x has stopped. The brief's row B3 now says "after three checks" only. The question is open |
| 9 | The rows for the Bedrock major, path (a) and path (c). The cost of path (b) to adopters is still not known |

**Not answered:** B3, B4, B5, B6, and section 5 of the brief (what would cancel this).

**Beside B3** (what stops the work, when to look again). The owner's words, 2027-01-01; not an answer to this row:

> also don't treat this as a surgical procedure please like wait for 2 weeks to evaluate or blah blah, we need to go aggressive here, like if we have the world charter for 3.0, boundaries, what we need to do then we need to build it, not dance around it

**Beside B4** (the four guards). The owner's words, 2027-01-01; not an answer to this row: the same words.

The known faults of 2.x are listed as entry tests for 3.0 in
[#403](https://github.com/tauten-dev/tauten/issues/403).
