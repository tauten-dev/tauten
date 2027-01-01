# Where the architecture of 3.0 and the model disagree

**This is the design before its rewrite.** What became of each entry under the rewritten definitions is in [world-model-3.0.md](../world-model-3.0.md).

Each entry is a sentence of the architecture (draft pull request #406 at `7f12dd5`, wiki pages `3.0-00` to `3.0-12`) that has a counterexample in `models/relational/tauten-world/`, or that has none only under an assumption the pages do not list among T1 to T14 and the three joins.
Nothing was added to the model to make 3.0 pass. None of these worlds was run on a tool; there is no 3.0.
An entry marked *known* is one the pages state as a limit themselves, or that was told to the author of this model after two outside reviews; the model reaches it on its own terms. The others were found here.

## A. A green that should not be there, and nothing says so

**A1. A red result is forgotten, so a run can be repeated until it is green.** (page 10, Theorem N; page 12.3) `N_rerun_until_green`, `N_rerun_refuted_law`
The server qualifies a commit. At tier d the sampler draws fresh inputs, as 12.3 asks, and finds a counterexample: red. The same commit is qualified again, draws other inputs, and is green. No file changed, the count is 0, and the release goes out. The page calls a flip "unstable evidence", an error; but only `held` results are kept, a failure is always run again, and manifests are uploaded "after a qualified run", so nothing on the pages remembers the first answer. Theorem N speaks of edits and does not see it. Which of the two answers was right nobody asks; the model is generous here, since under M2 it takes a law that held on samples to be true. With the assumption `Stable` (equal inputs give equal records) there is no such world. Page 12.7 states that assumption and 12.3 breaks it at the one tier that counts.

**A2. A refuted law is taken out on the branch, and no count shows it.** (page 10: "3 and 4 are visible in the count") `TheoremN_Counted`, `RefutedDropped__3_on_the_server`
From a qualified commit an author adds a law. An engine refutes it. The author removes the law and goes on: green, count 0. Theorem N says a removed statement is an entry, and it is, against the red commit. The count is made against the fork point and the last release, and neither ever had the law. The one person who knew of the counterexample is the one who wanted green.

**A3. The green is the pinned tool's own word.** (page 7.4; Theorem G) `A3_Green_any_pin`, `Pin__3_green_of_another_tool`
A commit moves the pin from a 3.0 to another build. The base's tool compares, so the count is 1. But step 4 of the job runs the *candidate's* pinned tool for the verdict, and that tool prints "proved" for a false statement. The result is green with one line, "the pin changed", and no sign that the green means nothing. The lowered pin is no longer silent, which is what the page promises. What no page says is that a non-zero entry for the pin takes the meaning from every other line of the result. T1 to T14 do not contain "the pinned tauten is a tauten".

**A4. A test emptied of its content is not an entry.** (page 7.1; 8.1) `Counted_KCheck`, `Listed_KCheck`, `CutProduct__3_all`, `CutTauten__3_all`
A test, or the check of a tie, still exists under its name and still passes, and now kills less than before. A test is a subject: present or ignored. What it says is hashed nowhere. Count 0. The same holds for tauten's own entry tests, which 11.4 ranks first among the things that break the circle. This is fault #301's kind, in the place meant to close it.

**A5. A proof becomes a sample without a sign.** (page 7.1) `Counted_KBound`, `Listed_KBound`
A law was shown for all inputs at the base and is now only sampled. If the policy's minimum for its kind is `sampled`, the minimum did not change, and the manifest has entries for minimums and not for what was reached. Count 0, although the result prints the weaker word. Option D6 (b) of the charter counts exactly this.

**A6. What an assumption says may change while its name stays.** *known* `R1_assumption_text`, `R1_generator`, `R1_engine_assumptions`
An assumption entry compares as "both present". The author widens its text; count 0, and R1's sentence "it used no assumption that the base did not have" is false. The same for a generator of inputs that is replaced by one that draws less, and for evidence that moves from one engine's assumptions to another's.

**A7. A fix that no test holds can be dropped.** *known, page 7.6* `Fix__3_all`, `Counted_KFix`
Confirmed: with every assumption on, tauten loses a fix, is green, and the count is 0.

## B. True only under an assumption the pages do not list

| | Sentence | Needs | Without it |
|---|---|---|---|
| B1 | 7.4: two counts, one from "the commit this change started from" | `HistoryKept`: the repository shows where the branch left main | The author rewrites the branch so that the place where it left main does not show, or shows wrongly. The server looks up the manifest of another commit, or finds none. `A_counted__without_HistoryKept`. Page 15 says T12 replaces this assumption; it does so only for the count since the last release |
| B2 | the same | `ForkStored`: the commit it started from was itself qualified | The server keeps manifests of commits it qualified, and tier d runs "for a release or on demand". Main moved without a qualification, or the commit still pinned a 2.x. There is no manifest to compare with, and no page says what is then printed. `A_counted__without_ForkStored` |
| B3 | 7.4: what the next release loosens in total | `NoReleaseBetween`: no release came between the run and the tag | Commits A and B are both qualified against release 1. A is released as 2. B, qualified earlier, is tagged as 3: it has a stored green result, as step 6 asks. Its list compares with release 1, and what 2 had and 3 drops is in no list. `A_listed__without_NoReleaseBetween` |
| B4 | 7.4: the comparison is made by the base's tool | `KindsKnown`: the base's tool knows every kind of entry | The candidate's 3.1 has a new kind of relaxation and uses it. The base's 3.0 compares and has no word for it. `A_counted__without_KindsKnown` |
| B5 | 8: a tied file is tied | `TieCatches`: the drift there is, is one the tie would catch | The file drifted in a way its own parting does not exercise; both halves of the check behave, and a statement resting on it is called proved. Theorem D says as much, page 8.6 too; the list a result prints (page 9) does not. `A_tied__without_TieCatches` |
| B6 | 9.2: green means every law holds at its evidence | `PolicyFloor`: the policy asks for evidence that held | The minimum of a whole kind is set to `stated` at tier d. It is counted once, when it changes; it is not one of the thirteen relaxations, so later results do not list it as one. `A_green__without_PolicyFloor` |

## C. Laws and theorems that are false as worded

| | Sentence | Counterexample | The nearest wording with none found |
|---|---|---|---|
| C1 | V2: owing more never turns red into green | Nothing is owed: red, by V3. One waived claim is added: green. `V2_more_owed` | where something was owed already |
| C2 | V2 (higher minimums), and so Q1 (green at a later tier is green at an earlier one) | The type of a minimum allows "refuted". No record meets it. Raise it to "unchecked": green. `V2_higher_minimum`, `Q1` | where no minimum is "refuted" |
| C3 | 6.4: the six laws determine the verdict function | A function that accepts any record, `stated` where `proved` is owed, keeps all six. So does one that is never green. *known* `Soft_keeps_*`, `Soft_is_another_function` | the definition of 6.3 itself as the law |
| C4 | Theorem N: a red run turns green only in four ways | Six more, found one after the other: an error of the run is gone; the pin changed; a law was **added** (the ordinary way: 10.1 puts laws in `Stmt`, not in `Evid`, and case 3 says "changed or removed"); a committed case that refuted was **removed**; a file that is not Rust changed; the text of an assumption changed. And one from C1: the only claims were waived and the waiver is taken back. `TheoremN`, `N_no_error` to `N_something_owed` | `N_no_assumption_reworded`: with all of these taken out |
| C5 | Principle N: what is owed is a function of the compiled program and `Relax` | Two commits with one program: one has a law more and owes "each law present", or has a document more. `PrincipleN` | for the kinds about functions: `PrincipleN_functions` |
| C6 | Q2: equal keys, so equal evidence | Two commits differ only in the generator of a law, which is not in the key: the cached record is reused. *known* `Q2` | with the whole input in the key: `Q2_whole_input` |
| C7 | Theorem S: if the previous tool is right on the candidate, a stable candidate is right on both adopters | The previous tool misses a fault that only an adopter's source has. The new one misses it as well; they agree. *known* `TheoremS_as_worded` | where the previous tool is right on the adopters too: `TheoremS_adopters` |
| C8 | 4.2: the policy ranks proved above verified | Both used one more assumption, the same one: the least preorder does not relate them. *known* `Ranking_with_a_shared_assumption` | none tried |
| C9 | 0: when no process runs, somebody starts one, with any command | Somebody else moves while the process is off and leaves an event in the queue; (start) needs an empty queue, so nothing starts until a power loss. *known* `Start_when_off` | none tried |
| C10 | 5.4: quiet progress can be owed by every kernel | A kernel that waits for a person, left in peace, is idle with an empty queue and never ends. *known* `Quiet_runs_end` | for kernels that never wait: `Quiet_runs_end_without_wait` |

## D. tauten under itself (page 11)

The circle, as it is: with B2 alone, a wrong tool passes itself (`Circle_self_only`), even when the tool before it was right (`Circle_prev_right`).
Each of B1, B2, B4, B5, stage 0 and the metamorphic tests refuses some wrong tool that all the others pass (`Only_*`). Each rests on its own means being right: stage 0 on the proof engine (T6), the rest on the compiler (T1) and the driver (T8).

| | Finding | Run |
|---|---|---|
| D1 | **B3 on tauten's own source refuses nothing** that B1 and B2 do not: if both tools are green there, neither reports anything, so they agree. Where the two differ in strength above the minimum B3 may still say so; the model has no strengths there. B5 is the agreement that does the work | `Only_B3`: none found |
| D2 | B3 and B5 compare "every claim in both results". A tool that no longer derives a whole kind of claim has nothing in common there, and passes. An entry test for that kind would refuse it | `Full_no_kind_dropped` |
| D3 | With every check in use and a right tool before it, a wrong tool can still be released: its defect is one no rule speaks of, and what it misses is in neither adopter, not planted and not in a kernel. *Known, 11.6*, there said of a spot that every stage shares; here the stage before did not share it | `Full_prev_right` |
| D4 | A blindness can be let through by listing it: the difference is then an entry, and what it means is for its reader | `Passed_by_listing` |
| D5 | The first release has stage 0 and B4 only | `First_no_wrong_tool` |

## E. The charter's sentences that 3.0 does not meet as they are written

| | Objective | In 3.0 |
|---|---|---|
| E1 | O1: the word "green" | Tiers a to c print "green" with laws only stated or sampled (`A3_Green_any_tier`). The result names its tier. The sentence of O1 does not know tiers |
| E2 | O1: what was not checked is in the result | A function with no branch, loop or call owes no law, and nothing says that it has none (`Limit3_PlainSilent`). A product made of such functions is green with no law at all (`ZeroClaims__3_all`); with one function that owes a law, none found (`ZeroClaimsOwed__3_all`) |
| E3 | O1, O2 in the wide reading: a strong statement depends on the function it names | Adequacy is owed per function. A law that looks at nothing, beside a good one, is called proved (`Limit3_EmptyLawProved`, `A3_Strength`). The same for a law whose functions are in no crate of the product (`NoDependenceElsewhere__3_all`) |
| E4 | O2 with D4: every list a verdict reads is derived or tied | A file that is not tied leaves the verdict green and is counted (`A3_Verdict_Source`); tied or printed: none found (`A3_Tied_Or_Printed`) |
| E5 | O3: a run counts what it loosens | Only the server's run at tier d counts. A local green with a loosening says nothing of it (`Limit3_LocalNoCount`) |
| E6 | #372: a function that a closed model calls matters to no theorem | The third row of 5.4 is owed for **decisions** that `step` reaches. For a decision: none found. For a function that is not a decision, and owes a law: still there (`ClosedModelOwed__3_all`) |

## Readings taken where the pages are silent

1. The base's tool reads the candidate's tree and builds its manifest (07, step 3); the candidate's tool gives the verdict (step 4).
2. A base without a stored 3.0 manifest counts as no base; with neither base, every relaxation is listed.
3. "Subject" entries are per kind of claim: a function that no longer has a branch is a subject that disappeared.
4. An assumption, a waiver and a widened budget are one sort of thing, a relaxation with a name, the functions it excuses, and a text.
5. A minimum that is lowered is counted at any tier.
6. A red result of the server is stored nowhere.
7. tauten's defects are of two sorts: those some rule or law reports, and those none does.
