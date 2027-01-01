# The candidate objectives and ideas, tested against the inventories

Not signed. An agent's analysis behind sections 2 to 4 of the [world charter](../world-charter.md).
It chooses nothing for the owner: each verdict is a **Recommendation (not a decision; the owner
decides)**, with the strongest point against it.

"The inventory" is [tauten's own](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory.md);
"products" is [the products' side](https://github.com/tauten-dev/tauten/blob/6f0488cc2a9ecf3ae6d37994d4e4fa86bbfd1a9a/docs/world-inventory/products.md);
"joins" and "removed" are files beside them. Ids such as `A3`, `J13`, `K27` are rows there. Nothing
here was run.

## 1. How a candidate was tested

The charter's rules admit an objective only if all four hold:

1. the inventory shows the ingredient;
2. a failure can be named: a past bug, an open issue, a gap that was read in the code;
3. it protects a task of the brief;
4. its choices can be settled in at most three decisions.

Candidates that pass are ranked by stake: how bad, how often, for which task. At most three go into
one sign-off; that cap is itself proposed, not yet decided by the owner (`charter-rules.md`, Budgets). The rest are carried, not dropped.

## 2. The seven candidates

| # | Candidate | Ingredient | A named failure | Where it landed |
|---|---|---|---|---|
| 1 | No green result while a stated guarantee is broken, unless the way round it is visible in the result | inventory G, Safety; actors A1 to A5 | #334: `proofs` passes with zero claims | **O1** |
| 2 | Every claim names its evidence and its strength | inventory I (12 strong statements), H5, T5: three printed labels, ten words in the flow, no map between them | #300: "proved in Lean" stood in six places for a theorem that does not say it | **O1**, the same objective |
| 3 | Nothing is checked from two sources: what is not the Rust is derived from it or gated against it | H2 (lists kept by hand in two or more places, six cases); J24 to J34 | #372: a claimed function on which no closed theorem depends | **O2** |
| 4 | A bounded cost of a run, as a number the owner signs | products K33; products 9, "the cost of a method is named"; inventory T5: tauten states a cost only in a draft or dead document | #183: mutants were 99% of a run of 3 h 47 min | **asked now**: charter D7, with O4 drafted below |
| 5 | A change that weakens a check is counted and needs the owner's word | A1 to A3: nothing compares a policy, a lock or a marker with an earlier one | A3: `--record` overwrites a lock; #252 (closed): a ratchet raised without a word | **O3**, changed (section 3, idea 1) |
| 6 | An adopter can move between versions with a written path | R1 to R15, J29, A13, P10 | nine adopters on five versions, one on 0.6.0 (products 2) | carried: a new kind, next sign-off; brief guard G2 until then. The menu's Controllability is another thing: a way out of every refusing state (R1 to R15) |
| 7 | A loss-free carry-over between majors | H1; removed, section 2 | #273: a fix of 0.4.0 was lost in 2.0 because its test was not carried over | carried: a new kind, next sign-off; brief guard G1 until then. The menu's Coverage is another thing: every object of a stated class (#274, #318) |

**Why 1 and 2 are one objective.** Both say that a result tells no more than the run established:
one about the word "green", the other about the word for strength. The products count them as one
kind, "honest report" (K04). *Against:* two clauses in one statement need two checks; if the first
check shows they pull apart, O1 is split by an amendment.

**Why this order.**

- O1 first: a wrong green result reaches every product on every run, and it came back once after
  it was fixed (#51, then #334).
- O2 second: it is the owner's first task (T1), and the one place where a second source was found
  hiding a dependency is a proof that adopters trust (#372).
- O3 third: today the cheapest way to a green result is to loosen something, and nothing notices
  (A1 to A3).
- Cost fourth, and asked now as a row of its own (D7). It ended the 0.x line. It is not on the
  method's menu, and a new kind of objective is put to the owner by itself. Its number cannot be honest
  before a measured run (#301).
- Candidates 6 and 7 matter at the moment of a release. Until they are objectives, the brief's
  guards G1 and G2 hold them as conditions, if B4 is answered (a). They are new kinds too. The owner may
  pull either forward.

**What O1 covers under D2 (c).** Each kernel function that a product marks or lists is matched with
what its source contains: a listed function that the source lacks is a failure, and a function of a
kernel crate with no claim is named in the result. A proof run that checked no claim is not green, so an
empty list (#334) does not pass. A claim about a decision also needs a case that is answered, so a
decision that always refuses (#373) does not pass. How a tool knows that a function is a decision is for
the RFC of #373. A list that the agent shortens without emptying it is counted by O3 as a removed claim.

**What O2 does with #372 under D4 (c).** The world beside the closed theorem is written by hand and
tied to nothing. The theorem is therefore printed "not tied", and the run's summary says how many such
statements there are. The kernel theorem about the same function keeps its own strength. The list that
should have named the function is read by a verdict, so (b) already makes the missing entry a failure. #372
warns that adding the entry is not enough by itself; the stricter calibration is #301. *Against:* the
print is the same for a sound hand-written world and a wrong one.

**O4, ready for a yes to D7. Not proposed in section 2, which holds at most three.**

```
O4. Cost: a bounded full gate                       (a new kind; only the owner admits it)
Statement:  A full gate on one adopter finishes within the number the owner signs, measured on the
            owner's machine; speed is never bought by checking less: a check cut to fit is named
            in the result and counted under O3.
Protects:   T5; brief, section 1, third line.
Parameter:  D7.
Status:     proposed
Evidence today: none for 2.x with the stronger calibration (#301); 3 h 47 min for 0.x [doc], #183.
Check to write: a measured run against the number, with the machine and its load recorded.
```

**Does "bounded cost" join the menu of objectives?**
*Recommendation (not a decision; the owner decides):* yes, as a candidate. It is a property of the
tool's verbs with a parameter (the number). It has a checkable form (a measured run against that
number). It has a real defect behind it (#183). It is not an instance of an entry on the menu.
*Strongest point against:* the cost of a run belongs to the machine and its load as much as to the
tool. Seven runs that shared one memory cap stalled each other (#371). A number that holds on one
machine is not yet a property of tauten's world, and a stable verdict on a loaded machine has no
known means (section 5). And while the number is open, no check can be written.

## 3. Three ideas put to this draft

### Idea 1. A ratchet on the checks themselves: weakening a property is a counted change

A ratchet is a count that may only move one way.

*For it.* Nothing in 2.x compares a policy with an earlier one (A1). A removed marker is not
noticed (A2). Re-recording a lock overwrites it (A3). The speed-up of calibration from hours to
seconds was itself such a loosening, of tauten's own check, and it was counted nowhere (#301). Four
products already write "never widen a limit to get a green result" as a rule (products 9).

*Verdict:* **kept, changed in three ways.** It is O3.

1. *A count read from history, not a file.* A ratchet file is one more thing beside the source. 2.x
   has four of them and two locks, and two products forbid them (products 9). Comparing a commit
   with a base needs no file.
2. *Changes are counted, not "weakenings".* A tool cannot tell a weaker statement from a stronger
   one without a proof. So the count has kinds. Some kinds always let more pass: a raised budget, a
   new exemption, a removed marker, a deleted test, a removed claim, a lowered bound. A changed
   statement is counted as "changed", unless a checked proof that the new one implies the old one
   comes with it.
3. *"Needs the owner's word" is not something a tool can enforce.* An agent that can write the
   repository can write the same words. The count is shown in every run, and listed at a release,
   where the owner's word is already required.

*Strongest point against.* To count a change to a check, the tool must know that it is the same
check before and after. Matching by name failed in both earlier lines (#184, #298). A renamed test
looks like one deleted and one added. The means are known (a hash of the content, a recorded
rename) and none was tried here. And a count that nobody reads is one more written rule.

### Idea 2. One statement at several strengths (sampled, bounded, proved), the stronger forms derived from the Rust statement

"Sampled" means tried on many generated inputs. "Bounded" means tried on all inputs up to a size.
"Proved" means shown for all.

*For it.* The products state one property several times. The kind "correct decision" (K01, 119
rows) is held by Lean on translated Rust, Lean on a hand-written model, differential tests, random
tests and models, often together. Seven products keep a harness that compares Lean answers with Rust
answers, because their Lean model is written by hand (products 5.3; M02, 136 rows). tauten has the
seed: a `refined` predicate and a `requires` or `ensures` contract are Rust expressions that are
already turned into Lean (J10, J11). Today no proof links such a contract to the function's body,
and the attributes are run-time assertions (inventory C3, X1).

*Verdict:* **kept, narrowed in four ways.** It is not an objective. It is a candidate join for an
RFC, after the charter's Q3 is decided. O1 prints the strength that was reached.

1. *Only for statements about the code.* Sampled, bounded and proved, on one Rust function and one
   Rust statement, differ only in how many cases they cover. A result about a model stays apart:
   the flow's rule that the words for evidence are not rungs of one ladder stands.
2. *One translation of Rust.* The stronger forms go through the same translation as the code.
   A second emitter with its own meaning of integers is the `emit-lean` lesson (#308).
3. *Only what a Rust predicate can say:* a property of every input, an invariant of a step, a
   comparison of two runs. Not "eventually", not fairness, not "some input exists".
4. *Only the statement is shared.* A proof is still written by someone.

*Strongest point against.* A weak statement is weak at every strength. The theorem of #300 would
pass sampled, bounded and proved alike. So this idea needs calibration beside it, and three
strengths of one statement can cost three runs.

*Not measured:* which tool gives "bounded" and "proved" from a Rust statement. **Awaiting the
bake-off.**

### Idea 3. The world as code: one description of what users, crashes and other programs can do

*For it.* An investigation of 1 January 2027 found that what is written by hand beside the Rust is
the world, and that no tool tried removes it (#357). Four products write their own fake file system
with crash points (products 5.5). Eight write a runner for a model checker (5.2). Two judge a
program's log by a model (5.3). Six needs ask that the real program be stopped at many points, and
nothing meets them (6.1). One class of fault is "a proof or model about something the program does
not do" (6.2).

*Verdict:* **kept, changed in three ways.** If D4 is answered (c), O2 makes the need a requirement. The means
wait for the charter's Q4.

1. *The description is Rust, in the product.* The moves of users, crashes and other programs are
   data. A step runs them against a fake host that offers the same ports as the real one. Then the
   world is product source: it compiles, it runs, and it can be translated like a kernel, so that a
   world in Lean would be derived and no longer written by hand. Not tried.
2. *Two uses stand.* Exploring a kernel against the moves (by search or sampling; the tool waits
   for the bake-off). Replaying the same moves on the built program and comparing what is seen.
   Replay is the only thing that ties a world to the real host, and only for the moves replayed.
3. *The export is dropped as stated.* Turning the Rust world into Alloy or TLA+ needs a second
   translator of Rust. No means is known that avoids one (section 5). Once a kernel exists, the
   Rust world is the design-time model. Before any code, Alloy stays, and its result is a claim.

*Strongest point against.* Writing a world in Rust makes it checked, not true. The flow says of
any result over worlds its author listed: it "does not show that those are the worlds". A world
that leaves out a move hides the same fault in Rust as in Lean. Replay reaches only what a test
host can do; it cuts no power. And it is a third thing to keep in step: the world, the fake, and
the agreement of the fake with the real host.

## 4. Further ideas, where the inventories show a need

| | Idea | Where the need shows | Means |
|---|---|---|---|
| A | **Identity, not names, wherever two things are joined.** A check knows a construct by what the compiler says it is | four of the five ways of recognition are text or names (joins, first table); #184, #298, #273, #339 | known for definitions (on `main`, not released; #298) and for constructs (a trait). For a statement across two commits: known, not tried |
| B | **A proved function has a caller,** and the result says which program reaches it | seven needs (products 6.1); J18: the rules and the proofs do not read each other's results; #277 | known: the facts hold the calls, the claims hold the functions. Gaps: #318 |
| C | **One table of joins, generated from the code.** The agent guide, the help texts and the rule pages are copies today | J31; MJ1 to MJ5; inventory C3, X2, X4, X5 | known. It is O2 applied to tauten itself |
| D | **The deletion test.** A construct, a check or a kit enters tauten only when two products delete their own copy in the same change. It leaves when fewer than two use it | in 0.11.0 no adopter depended on the library; in 2.x four constructs are used in production by none of the four adopters read, of nine (inventory T2, T3) | a rule; brief S2 |
| E | **Every kind of check is seen to fail, within the cost limit** | products K37, 32 rows; five mutant runners, three planted-fault runners, five `calibrate.py` (5.2, 5.5) | known (#301, #302, #303). Cost not measured |
| F | **A safety claim comes with a claim that the decision answers.** Doing nothing is always safe | #373 | known: a second claim beside the first. Asked now: charter D2 (c) |
| G | **Examples shared across a seam.** The producer's tests and the consumer's tests read the same files | three needs; the fault class "two products expect different things"; nothing mechanical checks any seam (products 7) | known, not tried |
| H | **Counted work in place of clock time.** A count of steps is the same on a loaded machine | products K33: nine needs; six rows held by nothing | known for part; see section 5 for the rest |

Each is a candidate for an RFC. None is proposed for building here.

## 5. Needed, with no known means

A need is recorded here when the inventories show it and nothing known to this draft meets it.

| # | Needed | Why no means |
|---|---|---|
| NM1 | To derive a world description from a product's Rust | the world is what the code runs in; it is not in the code (#357). Writing it once, in Rust, is a known means; deriving it is not |
| NM2 | To export one world to a design-time language without a second translator of Rust | every export found is a translator that must be trusted for the meaning of what it handles |
| NM3 | To tell a weaker statement from a changed one | it needs a proof that one implies the other; a tool sees only that the text differs |
| NM4 | To enforce "only with the owner's word" by a tool | whoever can write the repository can write the words; it needs an authority agents do not hold. Today agents act with the owner's credentials. A key or an approval kept out of their reach would be such an authority; it costs the owner an act per change, and none exists |
| NM5 | That a sentence in a document agrees with the program | a promise and a description look the same to a tool. Names, counts and tables can be generated; sentences cannot |
| NM6 | A verdict about time (key to screen, a frame, a start) that is the same on a loaded, shared machine | twelve needs in the products (6.1); counted work answers part of it |
| NM7 | Whether a window or a page looks right and reads well | it is a person's judgement. Likeness to the drawings and motion are held by a person with a screenshot or a capture (products 8.2) |
| NM8 | To tell a person's consent from input that a program injected | to the tool both arrive as the same bytes (products K15) |

Needed, nothing yet, and not examined by this draft: in the one GUI product, clipped labels, several
monitors, fractional scale, contrast on translucent panels, screen reader, translation (products 8.2). Of
its 48 things that a person sees or types, 26 have a test, 4 are conventions and 18 have nothing. The
project says its toolkit code "cannot be proved and is only partly testable".

Needed, with means known elsewhere and none tried in this workspace: stopping the real program at
every point and cutting power on a real disk (six needs); the behaviour in each real terminal (five
needs); the identity of a check across two commits.

The full strength of mutation on every run within minutes is a different case. #183 named seven means;
one was finished (#180), the others were closed as not planned. The open plan is #301.

## 6. Known faults that nothing signed would catch

Each was put to the three objectives as they are worded. An objective, a guard or an issue could hold
it; a signed line does not.

| Fault | Why the objectives miss it | Tracked |
|---|---|---|
| A fix that had no test is dropped in a rewrite | nothing is deleted that O3 could count. Brief guard G1 would list it from the changelog, if B4 is (a) | no issue. The cases found are #273, #333, #334, #336, #362 |
| The version of tauten that a product pins is lowered to a weaker one | O3 names no such kind of change | no issue |
| Calibration is cut to one change per claim | under D6 (c) it is counted as "changed", not as a loosening. Brief guard G4 names it, if B4 is (a) | #301 |
| A decision that always refuses satisfies every safety claim | caught only if D2 is answered (c) | #373 |

## 7. Owed before a signature

| # | What | State |
|---|---|---|
| 1 | The brief is signed first, with its section 5 in the owner's words | not done |
| 2 | A review by a model of another maker, which a first charter needs. An independent review of 1 January 2027 was a second session of the same maker | not done |
| 3 | The charter writer's sample of ten inventory rows, with corrections reported in the pull request | not done |
| 4 | D1 is asked alone, before the other rows | not done |
