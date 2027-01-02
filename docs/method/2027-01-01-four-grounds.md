# Why the flow sorts claims by what can refute them

The record behind the rules added to the flow after 1 January 2027. The rules are in
[the flow](../../skills/project-flow/references/flow.md#the-four-grounds) and in
[From sketch to candidate](../../skills/project-flow/references/step-4-candidate.md). This page holds
only the reasons. The rules are in force when the owner merges them, and not before.

## What the first use in earnest showed

On that day the flow was used on several products at once.

**A design was written as prose.** Its mathematics had proof sketches and read as coherent, and it went
to the owner as a draft. Two outside reviews found about forty defects in a day.

- **About half a bounded model would have found in seconds**, had it been built on the design's own
  definitions. A model did exist. It had been built earlier, on the charter, around a guessed
  mechanism, and every one of its passes rested on premises nobody had listed.
- **The other half no model could find.** A model contains what its author knew. These defects sat in
  what the author assumed about a platform, or in what nobody had tried to write.

**Other products failed in other places** the same day, with the same pattern: a statement was checked
by something that could not have refuted it.

So the question to ask of a claim is not "was it checked?" but "could this kind of check have said
no?". There are four kinds, and each is blind to what the others see.

## The defects, by the ground that could have refuted them

| What was wrong | Ground | What now asks for it |
|---|---|---|
| A law was false at an empty set | the model | definitions in a checker; the small cases, with a witness that they were there |
| A set of laws was also satisfied by a function that always answers "red", and by one that accepts any evidence | the model | the cheapest cheat |
| A model's passes rested on premises nobody had listed, about a mechanism the design does not have | the model | the model is of the design; premises listed per pass |
| A model was written after the program had been probed, and found nothing itself | the model | the report's `Order` line; credit per counterexample |
| Chapters that were each coherent alone contradicted each other where they meet | the model, the program | the seam trace |
| Statements about a compiler were broken by five lines of safe code | the platform | compiled attack programs; the allow-list |
| A tool's crash guarantee did not hold on a real filesystem | the platform | a probe per assumption |
| A tool's claim about which process it acts on did not hold on a real kernel | the platform | a probe per assumption |
| A program written with the designed interfaces could not print its help text, create a directory or wait for a key | the program | the walking skeleton |
| Worked examples failed when run | the program | examples run as part of the gate |
| A terminal was left unusable | the shipped binary | replay; the skeleton's "killed in the middle" path |
| An objective passed on the very fault that motivated it | none: the statement was wrong | the cheapest cheat, asked when the objective is written |

## Two further lessons

- **A sketch is wanted.** The owner wants to see a design early, to judge its direction. What was
  missing was a label saying that nothing had checked it. Hence `sketch` and `candidate`.
- **Repairs must go by class.** The reviews listed examples. Fixing only the listed items leaves their
  siblings in place.

## What an outside review of this change added

The change was itself put to an outside review before it was merged. The central point, in plain words: **an
agent could still get a respectable candidate by carefully writing down what it had not established.** Every
gap was labelled and counted, and nothing tied the labels to the promises: a crash guarantee could rest on
an assumption marked `unprobed`, and the document still read as checked. What the review changed:

- **Promises follow evidence.** Each claim has a row with what it depends on, and a promise over a missing row
  is conditional or out of scope. `not applicable` has to name the condition that is false.
- **The program is compared with the design.** A correct decision can be fed by an adapter that leaves
  something out, and no rule asked about that. Step 5 now compares the wired program with the decision, and
  plants a wiring fault.
- **The cheat is a challenge that can be repeated.** "Write down the one that gets furthest" had no order to go
  by, and let an author record the easy one. There is now a fixed list with a kept witness for each. A
  broken baseline can no longer pass for a rejection, and objectives that need each other are tested together.
- **What a model found is credited to what its writer had seen.** The writer's packet had held probe results
  back in one place and copied them in another.
- **Effects, not exit codes.** A stub can print success, and a killed process is not a power loss.
- **The owner's intent** is refuted by nobody but the owner, so they judge one outcome and one near miss.
- **Contradictions between the rules** were resolved: a skeleton that does nothing useful and yet builds itself;
  a test that must have failed, for behaviour with no past; a reviewer without tools who is asked to run.

Other rules of the same revision came from repairing designs, not from that review: platform probes come before
the model; the product's own past counts as a platform; a second mechanism is searched for; the
trace has empty rows; the skeleton measures what the design costs; an architecture has a name and an exit; an
escaped fault records why its ground missed it.

## What the repair itself taught

A design of several parts was then repaired in one day, by a procedure that nobody had written down. It
worked, and it is now [a page of the flow](../../skills/project-flow/references/repair.md). Three
rules were found by tripping:

- **Whatever is derived says what it is derived from.** The rule "run the model again when a definition changes"
  existed. A model still ran for hours on definitions that a rewrite had replaced, because nothing told it. A
  rule that needs somebody to remember is now a hash and a check.
- **Someone other than the author plants a fault before a merge.** "Green" from the author of a package says
  that the check passed, not that the check can fail. Only breaking something shows that.
- **Every line of a list must be able to fail.** Each list had been tested as a whole. Flipped one line at a time,
  one list had about twenty lines that claimed a test which another line was doing, a dozen that nothing tried,
  eight conditions that could never fail, and one line that was never read.

All three have one shape: something was believed because it had been stated, and nothing would have spoken up had
it been false. That is the question of the four grounds, asked of our own tools.

The order of the gates was corrected too. "Definitions in a checker" can be met by the design's own statements
alone, and a hole between two true statements then shows only at the end. Gate 2 now asks both questions.

An outside review of the written procedure then found that several people could follow it with care and still
put together a design that nobody had checked:

- **Packages were accepted one by one.** Two of them, each green, could be wrong together.
  The gate and the planted faults now run on the combined tree.
- **Some checks could certify the wrong thing.** The first wording of `shadowed` gave credit to a line that nobody
  reads. A hash could be current over a model that had read an old copy. A control could be red because its
  fixture did not load.
- **There was no way back.** Nothing said what happens to merged work when the model fails late.

## What two outside reviews of the repaired design taught

The repaired design and its bounded model were each put to an outside review, on 1 and 2 January 2027.

**The review of the repaired design made sixteen findings.** Most of them were run, not only argued. None had been
caught by the design's own checks. They fall into five classes:

| Class | What now asks for it |
|---|---|
| Hand-overs between parts that were each right | [one case through every hand-over](../../skills/project-flow/references/step-4-candidate.md#one-case-through-every-hand-over) |
| The tool leaned on the product's own code | [who computes each input of a judgement](../../skills/project-flow/references/step-4-candidate.md#who-computes-each-input-of-a-judgement) |
| A skeleton checked something other than its statement | the reviewer's [packet](../../skills/second-opinion/SKILL.md#the-packet), which says what each command checks and how to plant a fault |
| Proved statements said less than their page | [a proved statement names its case](../../skills/project-flow/references/step-4-candidate.md#a-proved-statement-names-its-case) |
| The candidate reported on itself | [who computes each input of a judgement](../../skills/project-flow/references/step-4-candidate.md#who-computes-each-input-of-a-judgement), and the thing being judged as [an actor of the charter](../../skills/project-flow/references/step-2-world-charter.md#2b-the-world-stop) |

**The review of the bounded model found three things:**

- A wrong judge passed every main assert. What now asks about that: "always fails" on [the list of cheats](../../skills/project-flow/references/flow.md#the-cheapest-cheat),
  and the rule that a statement no cheat fails is not a goal by itself.
- The copy made by hand differed from its original in dozens of places. Hence
  [a test that compares them](../../skills/project-flow/references/repair.md#a-copy-written-by-hand).
- A release could slip past a check by timing. Hence
  [between the check and the act](../../skills/project-flow/references/step-4-candidate.md#between-the-check-and-the-act).

**What is not known.** What these rules cost has not been measured, and it is not yet known whether they are worth it.
They are one project's lessons.

## What reviews of three models taught

Three bounded models, each written under these skills, were put to outside reviews, on 3 January 2027. The reviews
found the same causes. So the skill was at fault, and it is repaired before the models.

| Cause | What now asks for it |
|---|---|
| A check with a condition passed, and nothing showed that the condition was met in a case that matters | [a conditional check names its case](../../skills/objective-check/references/model-rules.md#a-conditional-check-names-its-case) |
| The mechanism could be broken while every check stayed green; at most a run noticed | [every fault turns a check red](../../skills/objective-check/references/model-rules.md#every-fault-turns-a-check-red) |
| The checks stopped where the longest scenario stopped, before the harm | [search further than the longest scenario](../../skills/objective-check/references/model-rules.md#search-further-than-the-longest-scenario) |
| The adversary, the caller or the tool could make a safety statement stop applying | [nothing under suspicion switches a safety statement off](../../skills/objective-check/references/model-rules.md#nothing-under-suspicion-switches-a-safety-statement-off) |
| Part of an objective had no check, and a sentence stood in its place | [every clause has a check, or another ground that runs](../../skills/project-flow/references/step-3-objective-checks.md#every-clause-has-a-check-or-another-ground-that-runs) |
| The model was right about itself, and was not what would be built | [the model and the design, field by field](../../skills/project-flow/references/step-4-candidate.md#the-model-and-the-design-field-by-field) |
| A warning that a statement repeats the mechanism was waived | [no waiver for a restatement](../../skills/objective-check/references/model-rules.md#no-waiver-for-a-restatement) |
| All of these could be found in a short attack, and no step asked for one before the model was called done | [ten minutes against the model](../../skills/objective-check/SKILL.md#ten-minutes-against-the-model) |

**What is not known.** What the generated faults and the larger scopes cost in solver time has not been measured.
The rules were attacked twice. Six of them, as first worded, caught two of nine findings cleanly. Reworded, and now
eight, they caught seven of fourteen, and were changed again; nobody has attacked the present wording. Rules do not
replace [the stranger's attack](../../skills/objective-check/SKILL.md#ten-minutes-against-the-model) and an outside
review.

**Five more rules came from a day of repairs and measurements:** [after one round, measure](../../skills/project-flow/references/repair.md#after-one-round-measure), [limits that stay](../../skills/project-flow/references/measurements.md#the-limits-come-first-and-stay), [controls for trusted text](../../skills/project-flow/references/step-4-candidate.md#trusted-text-carries-its-controls), [the oracle attacked first](../../skills/second-opinion/SKILL.md#the-oracle-of-a-mechanism) and [numbers from the raw file](../../skills/project-flow/references/measurements.md#a-number-is-read-from-the-raw-file).

## What was deliberately not done

- No seventh step. The grounds run through the six that exist.
- No rule tied to one of these cases. Each is worded for any project, including one with no code.
- No ban on argued claims. They are labelled and counted; forbidding them would hide them.

## What these rules do not catch

The list is in [the flow](../../skills/project-flow/references/flow.md#what-the-grounds-do-not-catch): a wrong
objective, a platform behaviour nobody touched, rare timing, a shared blind spot and others. The rules themselves are new: none has yet taken a design from sketch to
acceptance, and what they cost is not measured.
