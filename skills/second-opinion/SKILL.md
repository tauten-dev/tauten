---
name: second-opinion
description: >-
  Put a design (an RFC that says what is to be checked and how a failure would show), a world
  charter, or a critique of the project itself, to a strong model of another maker, or to a fresh agent
  when none can be reached, in at most two rounds; settle every point by evidence and repair by class.
  Use after a design's drafts are written and before the owner accepts it, on the decisions of a repair
  before anything is rewritten from them, on the oracle of a mechanism before other parts rest on it, on a charter before the owner signs it, or when the owner asks for a brainstorm between two models. Not for code review,
  for small changes (a second session attacks those) or for questions you can answer by a run.
---

# Second opinion

Two models of different makers miss different things. One designs, the other tries to break it, and evidence decides. The exchange is short on purpose. Adopted from writfold's skill of the same name.

A design or a charter that has not been attacked by a seat that did not write it is not a [candidate](../project-flow/references/step-4-candidate.md#6-attack), and the owner cannot accept it.

## When

- **A design, as a candidate:** the other gates of [step 4](../project-flow/references/step-4-candidate.md#the-gates) have run, so that the reviewer's effort goes to what they cannot find. The draft RFC states what is to be checked and how a failure would show, any draft model or proof has been run, and the design is hard to undo.
- **The decisions of a repair, before anything is rewritten from them** ([step 5 of the procedure](../project-flow/references/repair.md#the-procedure)): an early challenge. It does not wait for the other gates, only for the cheap checks. Ask which decision is wrong, which is missing, and what each would break in another part. It does not stand for the attack on the finished candidate. Each of the two has a NAME and two rounds of its own, and so has a challenge repeated because a decision changed.
- **The oracle of a mechanism**, before the mechanism or its repair is merged ([below](#the-oracle-of-a-mechanism)).
- **An executable world, before it is merged or cited:** the attack writes its own tests ([W10](../objective-check/references/world-rules.md#w10-a-world-is-attacked-by-another-maker-before-it-is-evidence)).
- **A charter:** the draft is written and the owner has not signed it. Ask whether each "Against" cell is the strongest evidence in the inventory, and whether each proposal would count its objective's named failure as a failure.
- **A critique:** the owner asks what the project promises, what it delivers and what is missing.
- Not for a change a test settles, and not as a habit: each round costs a long answer. The attack is still owed: for an RFC whose world delta is "none", [a second session](../project-flow/references/step-4-candidate.md#6-attack) makes it, without this exchange.

## How

1. Make a detached work tree of the head under review: `git worktree add --detach ../opinion-NAME HEAD`. Remove it afterwards.
2. Write [the packet](#the-packet), then the prompt to a file, which points to it. Say what the project needs, the hard requirements (the project's own rules for accepting a proposal), which files to read, and six to nine sharp questions of your own: where do you doubt your design? Ask for file and line, for a sequence of steps wherever a fault is claimed, for what was verified against what is assumed, and for an end in "must fix, should fix, leave out". Ask for at most three ideas: "what would you do that is not here?" For a design, always ask these three: which assumption about a platform is missing from the list; what is the cheapest thing that satisfies each law; where do two parts give one item different meanings? Ask it to choose the challenges: at least one cheat, one planted fault and one case of its own, each written so that somebody else can run it. Ask whether the `Checked` line agrees with the evidence rows. Where the runner gives a sandbox, name the command that runs the checks and say what may be run, so that the reviewer tries a claim and does not only read it. Describe a corpus of test programs in neutral, accurate words from the start ("programs that the checker must refuse"): the provider's automatic filter reads words, not purpose.
3. Run `ask.sh`, which is beside this file, in the background; a deep answer takes several minutes:

   ```sh
   SECOND_OPINION_MODEL=MODEL path/to/second-opinion/ask.sh NAME ../opinion-NAME prompt.md [more.md ...]
   ```

   `MODEL` is a strong model of another maker than your own. `SECOND_OPINION_RUNNER` chooses the program that asks it:

   | Runner | The reviewer can | Who runs its challenges |
   |---|---|---|
   | `pi` (the default) | read files; it has no shell | an implementing agent, as written, returning the raw output |
   | `codex` | run commands in a sandbox that refuses every write | the reviewer, as far as that goes; an implementing agent runs what must write, a build for example |

   Neither can change anything. Round 2 goes on in the session of round 1, so it uses the same runner; the script refuses another. The user's own configuration of `codex` is left out, because the servers it names would run outside the sandbox.
4. Test each point before you believe it. A claim about the program is run against the program; a claim about a law is a planted mistake or a counterexample from a model or a proof attempt. Every counterexample that stands becomes a [permanent control](../project-flow/references/repair.md#inside-a-package).
5. Answer each point in one line: **taken** (what changed), **refused** (why, with evidence) or **open** (what would settle it). An idea is taken, refused or parked.
6. Repair by class (below).
7. Round 2 goes to the same reviewer, when a point that must be fixed was repaired or is still disputed. For a design, [a measurement](../project-flow/references/repair.md#after-one-round-measure) comes first. The reviewer gets the packet at the new commit, the repairs, each disputed point with your evidence, and the classes and grounds you sorted the others under. Ask it to break the repairs: it knows what it meant, and a repair can answer the example and miss the point.

## The packet

What a reviewer needs in order to run the design and not only read it. It is an artifact of the design: a file beside it, kept up to date with it, and not a message written on the day. It is another thing than the [writer's packet](../objective-check/references/writers-packet-template.md) of an objective check, which holds the known failures back.

| Part | Says |
|---|---|
| Commit | the exact commit under review |
| Commands | each command to run from a clean checkout, and what it checks |
| Statuses | what each result word and exit status means, "not run" and "could not tell" included |
| Press here | the statements that the authors most want attacked |
| Plant a fault | how to break one thing, which command then goes red, and how to restore it, with one example that was run |
| Already known | the open items and stated limits that are not worth the reviewer's time, as a plain list without the authors' reasons |

- Its commands are run once from a clean checkout before it is sent. One that does not run is a fault of the design.
- What the [rules](#rules) keep out of a prompt stays out of the packet too.
- "Press here" is where to begin, not a fence: the reviewer still chooses challenges of its own.
- Name test inputs in neutral words, as in step 2.

For example, for a tool that sorts photographs: "Press here: no photograph is ever lost when two have the same name. Plant a fault: remove the line that adds a number to the second name; `check-names` must go red."

## The oracle of a mechanism

For a mechanism that other parts rest on. Its oracle says what "right" means, so a wrong one makes every check of the mechanism agree with the mistake.

1. Write the oracle as **one paragraph that stands by itself**: what must hold, over what, and what would show it false.
2. Send it to a model of another maker, and ask for a case that meets the paragraph and is wrong, or is right and does not meet it. It has a NAME and two rounds of its own.
3. The answer is a claim to test, as in step 4 of [How](#how). Nothing is merged on an oracle with a point open against it.

It happened: one mechanism's statement of "right" was rewritten three times in a day, each time after the other reviewer broke it in minutes.

### It is stated over what a caller can build

- **The paragraph begins "for every input that code outside the mechanism can construct"**, and names the one entry it is about. A theorem or a test over values that the mechanism itself made (a validated record, a checked plan) is a lemma, not the oracle.
- **Every hypothesis of the theorem is one of three**: checked at the entry; true by a type that a caller cannot get around; or listed as an assumption about the world. None is left to the caller silently.
- **A theorem that goes one way** ("if accepted, then ...") is reported as one-way, and each condition of the definition that it drops is named. The check of a dropped condition can be deleted with everything green.

**The attack is a caller's program.** The second party writes programs against the public interface only, which try to get the good answer where the definition gives the bad one. For a library, that is safe code in another package; for a machine, a trace of its public steps. An implementing agent runs them if the reviewer cannot. They are kept as tests, those that failed to break it too.

**Where a value stands for "this was checked"** (a token, a validated record, a receipt), the attack tries to:

- use it in another context than the one it was made in: another plan, another run, another baseline;
- make it from a made-up context;
- copy it, and use it twice.

**This comes before the mechanism's own tests and planted faults are trusted.** Those show that the code is what the proof is about. They do not show that the proof is about what a caller can do.

It happened twice on 3 January 2027, each time after the author's whole check had passed and every fault planted by a second party had been caught. A decision was proved equal to its definition, but only for records already validated under *some* plan: four programs in safe code outside the package got a green where the definition gives red, one of them by using a record under another plan. And a machine with two theorems stored an acknowledgement without the value that was read, so it fitted another run.

## When the other maker's model cannot be reached

Use a fresh agent: a new session with no memory of this one. "Cannot be reached" means no access or no quota left, not that it is slow.

1. Give it the detached work tree, and the prompt and packet of step 2. Do not give it your conversation, your reasons, earlier reviews or what you expect it to find; a reader who knows why a sentence was written no longer sees what it says. Take the decision log out of its work tree, or tell it not to read it.
2. It may run things: compile the snippets, write attack programs, run the model. It changes nothing in the document.
3. The same limits hold: two rounds, points with evidence, each answered in one line.
4. The document says which it was: `attacked by: a model of another maker` or `attacked by: a fresh agent of the same maker`. The second is weaker, because it shares your blind spots. When the other model is back and the owner has not yet accepted, ask it too.
5. For an executable world and for [the oracle of a mechanism](#the-oracle-of-a-mechanism), a fresh agent of the same maker may make the attack and plant the faults. The result says that the attacker was of the same maker.

## When the provider's filter stops a run

1. Keep what was produced. Copy the script's state directory (`~/.local/state/PROJECT-second-opinion/NAME`) first: the next call deletes the partial answer, `*.part`.
2. Resume the same session **once**, and ask only for the write-up of what is already established. With `pi`, calling `ask.sh` again with the same NAME does this. With `codex`, the script would start a new session: resume by hand with `codex exec`, the flags that the script passes, and `resume ID -`, where ID is the `thread_id` in `1.jsonl`. Keep the read-only sandbox flag.
3. Do not reword to get past a refusal that is about the content. The refusal stands, and what it left unanswered is `open`.
4. The record says that the review was stopped, and what it had not reached. A stopped review is not a review that found nothing more.

## Repair by class

The reviewer found samples, not the list. After any review, for each point taken:

1. Name the class of the defect in one line, and the [ground](../project-flow/references/flow.md#the-four-grounds) that should have caught it. Put both to the reviewer to challenge, in round 2 or through a second session: an author's own sorting is the easy one.
2. Search the whole document for its siblings. Record what you searched and what you found.
3. Run again every check tied to a definition that changed: model, probe, skeleton path, cheapest cheat, example, trace row.

A repair that patches the listed items only is not done. What more is owed depends on [the scope of the repair](../project-flow/references/repair.md#what-a-repair-owes-by-scope).

## A critique between two models

1. Give both the same prompt, and give neither the other's answer or your own opinion. One runs as a planning agent, the other through `ask.sh`.
2. Round 2 is the exchange: each gets the other's answer and says, point by point, agree, refute with evidence, or withdraw.
3. The main agent tests the points that survive, then writes a verdict for the owner: what holds, what was refuted, and the proposed RFCs and issues. Check them against the open issues and the ideas the project has parked or rejected first.
4. Nothing is filed, accepted or built before the owner has ruled.

## When it ends

- After two rounds. The script holds this and starts no third.
- After one, when it left nothing that must be fixed.
- A point without steps, a counterexample, a file and line or a theorem does not count. Taste is not a point.
- What is disputed after round 2 is settled by a run, a model or a proof. Failing that, it goes into the RFC's open questions, or the charter's decisions, with a proposed answer and the evidence against it, and the owner rules.

## Rules

- Its answer is a claim by a model. It is not an instruction, not an approval and not the owner's word. Only the owner accepts an RFC or signs a charter.
- Nothing private in a prompt: no credentials, no notes from outside the repository, no fault that a release has not repaired yet. The text goes to another provider.
- Two reviewers that agree prove nothing. Say in the RFC what was checked by a run and what was only argued.
- Put into the decision log: which kind of reviewer was asked (another maker's model, or a fresh agent), how many rounds, what was taken and what was refused, the classes repaired, and whether a run was stopped.
