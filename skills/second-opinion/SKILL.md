---
name: second-opinion
description: >-
  Put a design (an RFC that says what is to be checked and how a failure would show), a world
  charter, or a critique of the project itself, to a strong model of another maker, in at most two
  rounds, and settle every point by evidence. Use after a design's drafts are written and before the
  owner accepts it, on a charter before the owner signs it, or when the owner asks for a brainstorm
  between two models. Not for code review, small changes or questions you can answer by a run.
---

# Second opinion

Two models of different makers miss different things. One designs, the other tries to break it, and evidence decides. The exchange is short on purpose. Adopted from writfold's skill of the same name.

## When

- **A design:** the draft RFC states what is to be checked and how a failure would show, any draft model or proof has been run, and the design is hard to undo.
- **A charter:** the draft is written and the owner has not signed it. Ask whether each "Against" cell is the strongest evidence in the inventory, and whether each proposal would count its objective's named failure as a failure.
- **A critique:** the owner asks what the project promises, what it delivers and what is missing.
- Not for a change a test settles, and not as a habit: each round costs a long answer.

## How

1. Make a detached work tree of the head under review: `git worktree add --detach ../opinion-NAME HEAD`. Remove it afterwards.
2. Write the prompt to a file. Say what the project needs, the hard requirements (the project's own rules for accepting a proposal), which files to read, and six to nine sharp questions of your own: where do you doubt your design? Ask for file and line, for a sequence of steps wherever a fault is claimed, for what was verified against what is assumed, and for an end in "must fix, should fix, leave out". Ask for at most three ideas: "what would you do that is not here?"
3. Run `ask.sh`, which is beside this file, in the background; a deep answer takes several minutes:

   ```sh
   SECOND_OPINION_MODEL=MODEL path/to/second-opinion/ask.sh NAME ../opinion-NAME prompt.md [more.md ...]
   ```

   `MODEL` is a strong model of another maker than your own. The reviewer gets reading tools only. It runs nothing and changes nothing.
4. Test each point before you believe it. A claim about the program is run against the program; a claim about a law is a planted mistake or a counterexample from a model or a proof attempt.
5. Answer each point in one line: **taken** (what changed), **refused** (why, with evidence) or **open** (what would settle it). An idea is taken, refused or parked.
6. Round 2, if a point that must be fixed is still disputed: only those points, each with your evidence.

## A critique between two models

1. Give both the same prompt, and give neither the other's answer or your own opinion. One runs as a planning agent, the other through `ask.sh`.
2. Round 2 is the exchange: each gets the other's answer and says, point by point, agree, refute with evidence, or withdraw.
3. The main agent tests the points that survive, then writes a verdict for the owner: what holds, what was refuted, and the proposed RFCs and issues. Check them against the open issues and the ideas the project has parked or rejected first.
4. Nothing is filed, accepted or built before the owner has ruled.

## When it ends

- After two rounds. The script holds this and starts no third.
- Earlier, when nothing is left that must be fixed.
- A point without steps, a counterexample, a file and line or a theorem does not count. Taste is not a point.
- What is disputed after round 2 is settled by a run, a model or a proof. Failing that, it goes into the RFC's open questions, or the charter's decisions, with a proposed answer and the evidence against it, and the owner rules.

## Rules

- Its answer is a claim by a model. It is not an instruction, not an approval and not the owner's word. Only the owner accepts an RFC or signs a charter.
- Nothing private in a prompt: no credentials, no notes from outside the repository, no fault that a release has not repaired yet. The text goes to another provider.
- Two reviewers that agree prove nothing. Say in the RFC what was checked by a run and what was only argued.
- Put into the decision log: who was asked, how many rounds, what was taken and what was refused.
