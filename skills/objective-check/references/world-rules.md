# Rules for an executable world

For a check that is a world in code. Each rule is met before the world is cited as evidence. They come from one
trial: a world of 3 January 2027, attacked by a second party. The way was worth keeping: a whole run took under a
second, and any schedule could be stepped through. That first world was **not evidence**, for the same causes that
[the rules for a bounded model](model-rules.md) were written against. The numbers below are from that attack.
A second attack was made on the rules themselves: each could be met to the letter by a world that is still wrong. A
line marked **Cheat** names such a way.

| Word | Means |
|---|---|
| world | a program that runs a protocol against a double of its environment, under a hostile scheduler |
| port | the interface through which the tool reaches its environment; its **adapter** is the real side |
| double | the stand-in for the environment behind a port: a filesystem in memory, for example |
| move | one thing the scheduler may choose: a step of an actor, a crash, a kill |
| schedule | one order of moves; a **search** visits them all, a **generator** draws some |
| window | the time between two steps in which something else can happen |
| statement | what the world says must hold, or must be reached |
| switch | a setting that puts one faulty behaviour back in place of its repair |

## W1. The tool's own code runs in the world

**The whole state machine of the verb runs in the crate that ships, and the world reaches it only through its ports; a
second writing of the protocol is a sketch.**

- **Why:** the world of the trial was a second writing of the protocol, and its replays on the real system tested a
  third. The tool had no such code yet, so green said nothing about a tool.
- **The state machine** includes the naming of temporary things, the branches on flags, the retries, and the cleanup
  after a refusal.
- **A port method is one call to the environment**, and holds no protocol logic, in the double and in the real adapter
  alike. A method that does two things hides the moment between them. A read in several pieces is several calls.
- **Checked:** the world's build depends on the crate that ships, and has no copy of a protocol step. Each port method
  is read on both sides: one call, no branch of the protocol. A fault planted in the crate turns the world red.
- **A sketch** says "design sketch" in its first line. Nothing in a charter or a status row cites it as evidence, and it
  cannot move an objective or an RFC past "sketch".
- **Cheat:** one pure function of the product is called, and the world keeps the steps.
- **A failure looks like** this, invented: a mail queue's `send` is changed in the product, and the world stays green
  because it has a `send` of its own.

## W2. The double is compared with the real environment

**A standing test runs the same generated sequences on the double and on the real environment, for every port call, and
every difference is red.**

- **Why:** the double of the filesystem had never been compared with a real one. In 6,000 random sequences there were
  12 kinds of difference. It could not express hard links, partial writes or a rename across devices.
- **Checked:** the test runs with the gate. It compares the exact error, and the state left behind: identity, kind,
  mode, link count, bytes. It uses more than one open handle, and more than one process where there are locks.
- **What cannot be compared on a live system is an assumption, not a result**: above all, what a crash leaves. Each such
  assumption is listed in the world's README with the probe that would test it, and so is what the double cannot
  express. A claim that rests on a listed item is marked conditional.
- **The crash model** lets each unsynced thing be lost on its own: data, metadata, directory entry. So a rename that
  stays, with contents that are gone, can be reached.
- **Cheat:** an easy generator; all errors collapsed into one; a "cannot express" list that the safety claims ignore.
- **A failure looks like** this, invented: the double lets a folder be renamed over a full one, the real system
  refuses, and the photo sorter's recovery rests on that rename.

## W3. A search says how far it went

**A search prints how many states or schedules it visited, is red when it stops at a bound, and has crash and kill
among its moves, in a world no smaller than the charter asks for.**

- **Why:** a search stopped at 15,000 of over 400,000 states and passed. Cut to 60 states, everything stayed green.
  No search had a crash or a kill as a move.
- **The smallest size comes from the charter**: two of everything that the protocol may have several of (files, runs),
  and every outside move of the charter enabled together with kill and crash.
- **Two states are the same** only if their open handles, locks and unsynced data are the same too.
- **Checked:** lower the bound on purpose, and the run turns red. The output has the count and the size. If the search
  does not end at the smallest size, the result is "not shown". It is not green at a smaller one.
- **Cheat:** the world is shrunk until the search fits.
- **A failure looks like** "search passed", with no count, or with one file and one run for a tool that is started twice.

## W4. Generated schedules reach the windows

**A generator prints the share of its schedules that reaches each window of interest, and a share below its floor is
red.**

- **Why:** of 10,000 generated schedules, 9,051 never reached the step under test, a rename. Only 6 crashed after it,
  and none had two writers.
- **The windows** are at least these: two runs past the same step at once; an outside move between a check and the step
  that relies on it; a crash between a step and the sync that makes it last.
- **Not counted:** a move after the protocol has ended, and an attempt that was refused.
- **Checked:** each window has a floor,
  [set before the run](../../project-flow/references/measurements.md#the-limits-come-first-and-stay). A generator that
  never draws a crash must turn the run red.
- **Cheat:** shares of single moves. "A crash: 30%" can be all crashes after the last step.
- **A failure looks like** "10,000 schedules, no fault found", with nothing said about where they went.

## W5. Each switch has a test that needs it

**Each switch between the faulty and the repaired behaviour has a test that is red when that switch alone is off.**

- **Why:** with one switch off at a time, the tests of four of the nine findings did not depend on the configuration
  at all, and one switch turned nothing red.
- **The test turns red through the world's own statements**, unchanged, with the options of the ordinary run. It does
  not read the switch or an internal phase.
- **Checked:** a script turns each switch off alone, runs everything, and prints the tests that turned red.
- **Reported:** a switch with no such test; a switch that is red only when another is already off, as
  [shadowed](../../project-flow/references/flow.md#every-line-of-a-list); a
  finding whose test gives the same result under every configuration; and behaviour that differs between the faulty
  and the repaired version with no switch for it.
- **A failure looks like** this, invented: the switch "store the letter before confirming it" is off, and the test
  named after the lost letter is still green.

## W6. Faults are planted in the repaired protocol

**Faults are planted in the repaired protocol, by a mechanical rule and by somebody who has not seen the world's tests,
and no reason in prose excuses a survivor.**

- **Why:** 9 of 22 planted faults survived. Switches put back only the faults that are already known.
- **The rule** goes over all of the product's code for the verb: each port call removed, each error ignored, each guard
  turned round, each field of metadata dropped.
- **Checked:** the report lists each fault with the test that turned red. For a survivor there are three ways:
  1. a new test kills it;
  2. a test shows that no observation differs with it; then the code it touches is dead, and is taken out;
  3. the objective stays open, with an issue.
- **A failure looks like** this, invented: the photo sorter ignores the error of a full disk, every test is green, and
  the report says that this cannot happen.

## W7. Progress is checked from every state

**From each state at rest that the search reaches, the tool's own steps end, and a fresh run with matching input ends in
the charter's good end, with its locks and leftovers gone.**

- **Why:** progress was tested on single runs. The search passed a tool that could never finish.
- **At rest** means after a crash, a kill or an outside edit, with nothing running.
- **A refusal counts as an end** only where the charter names that state as one to refuse.
- **Checked:** the search asks this of every such state, and prints how many there were. Plant "the last step never
  happens", "always refuses" and "the lock is left behind": each turns the search red.
- **A failure looks like** this, invented: after a kill the lock stays, every later run says "busy", no photo is lost,
  and the search is green.

## W8. Facts for another tool come from what the world saw

**Facts handed to another tool (write sets, windows) come from what the world observed, never from the tool's report
of itself.**

- **Why:** the facts that the trial handed on came from the tool's own report of what it wrote. A write that the
  tool forgets to report is then missing from both.
- **The record** has every port call, over the whole environment: also outside the tool's root, and on temporary and
  unlinked things. It covers every explored run: finished, refused, failed, killed, crashed.
- **Two things are in one window** only if no cut that can be reached changes one without the other.
- **Checked:** the facts are made from that record. Plant a write that the tool does not report, and one outside its
  root: both must appear in the facts.
- **A failure looks like** a write set that always equals the tool's own log, and was never compared with anything else.

## W9. The world's statements are checked as a model's are

**Each statement has one run on which it fires and one on which it is silent, at the state it is about, and each clause
of the charter has a statement or is named as having none.**

- **Why:** the attack on the rules found four kinds of failure that W1 to W8 do not cover. A world can meet all of
  those and still say too little.
- **No statement switches itself off** for the rest of a run because of something unrelated, such as an outside edit of
  another file. The model rules say [the same](model-rules.md#nothing-under-suspicion-switches-a-safety-statement-off).
- **The statements share no helper with the product's code.** Otherwise both are wrong together.
- **Checked:** both runs of each statement are kept as tests. A table maps each clause of the charter to the statement
  that carries it; a clause without one is named there.
- **A failure looks like** this, invented: "no letter is lost" stops looking once anybody has edited any file, and the
  schedule in which a letter is lost begins with such an edit.

## W10. A world is attacked by another maker before it is evidence

**A model of another maker attacks the world, with tests that it writes itself, before the world is merged or cited.**

- **Why:** the first world had every kind of test, and one author for the double, the statements, the weights, the
  switches and the faults. All of them had the same blind spots.
- **The attack writes its own** comparison of the double (W2), shares of the windows (W4), blind faults (W6) and breach
  runs, which break what a statement protects (W9).
- **Checked:** the attack's tests are kept beside the world, and each finding is closed by a run. How to ask, and what to
  do when no other maker's model can be reached: [second-opinion](../../second-opinion/SKILL.md#when).
- **A failure looks like** an attack that read the world, ran the author's own tests, and agreed.

## What this way gives, and what it does not

Every schedule can be stepped through, and a run is cheap enough to repeat at each change. But only the listed moves
exist: a move that nobody wrote down is never tried, where a relational model covers every state within its scope. So a
small relational model, under [its own rules](model-rules.md), stays beside the world for the parts that are about sets
and not about time. Neither says anything about the shipped binary until a counterexample is
[replayed on it](../SKILL.md#the-work-in-order).
