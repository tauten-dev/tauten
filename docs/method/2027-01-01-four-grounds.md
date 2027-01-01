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
| A law was false at an empty set | the model | definitions in a checker; the small cases |
| A set of laws was also satisfied by a function that always answers "red", and by one that accepts any evidence | the model | the cheapest cheat |
| A model's passes rested on premises nobody had listed, about a mechanism the design does not have | the model | the model is of the design; premises listed per pass |
| A model was written after the program had been probed, and found nothing itself | the model | the report's `Order` line |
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

## What was deliberately not done

- No seventh step. The grounds run through the six that exist.
- No rule tied to one of these cases. Each is worded for any project, including one with no code.
- No ban on argued claims. They are labelled and counted; forbidding them would hide them.

## What these rules do not catch

A platform behaviour nobody thought to write down as an assumption. A cheat nobody imagined. A verb
missing from the charter. The rules themselves are new: none has yet taken a design from sketch to
acceptance, and what they cost is not measured.
