# Rules for an executable world

For a check that is a world in code. Each rule is met before the world is cited as evidence. They come from one
trial: a world of 3 January 2027, attacked by a second party. The way was worth keeping: a whole run took under a
second, and any schedule could be stepped through. That first world was **not evidence**, for the same causes that
[the rules for a bounded model](model-rules.md) were written against. The numbers below are from that attack.

| Word | Means |
|---|---|
| world | a program that runs a protocol against a double of its environment, under a hostile scheduler |
| port | the interface through which the tool reaches its environment |
| double | the stand-in for the environment behind a port: a filesystem in memory, for example |
| move | one thing the scheduler may choose: a step of an actor, a crash, a kill |
| schedule | one order of moves; a **search** visits them all, a **generator** draws some |
| switch | a setting that puts one faulty behaviour back in place of its repair |

## W1. The tool's own code runs in the world

**The world runs the tool's real code, through its ports; a second writing of the protocol is a sketch.**

- **Why:** the world of the trial was a second writing of the protocol, and its replays on the real system tested a
  third. The tool had no such code yet, so green said nothing about a tool.
- **Checked:** the world's build depends on the crate that ships, and has no copy of a protocol step. A fault planted
  in that crate turns the world red. Where the tool has no code yet, the world's first line says "design sketch", and
  nothing in a charter or a status row cites it as evidence.
- **A failure looks like** this, invented: a mail queue's `send` is changed in the product, and the world stays green
  because it has a `send` of its own.

## W2. The double is compared with the real environment

**A standing test runs the same generated sequences on the double and on the real environment, and every difference
is red.**

- **Why:** the double of the filesystem had never been compared with a real one. In 6,000 random sequences there were
  12 kinds of difference. It could not express hard links, partial writes or a rename across devices.
- **Checked:** the test runs with the gate, and compares results, errors and the state left behind. What the double
  cannot express is a list in the world's README. Each item is a limit of every result of the world.
- **A failure looks like** this, invented: the double lets a folder be renamed over a full one, the real system
  refuses, and the photo sorter's recovery rests on that rename.

## W3. A search says how far it went

**A search prints how many states or schedules it visited, is red when it stops at a bound, and has crash and kill
among its moves.**

- **Why:** a search stopped at 15,000 of over 400,000 states and passed. Cut to 60 states, everything stayed green.
  No search had a crash or a kill as a move.
- **Checked:** lower the bound on purpose, and the run turns red. The output has the count, and the size of the world
  that was searched to its end: actors, files, crashes. If the search does not end, make that world smaller and say so.
- **A failure looks like** "search passed", with no count, or with a count that equals the bound.

## W4. Generated schedules reach what they are about

**A generator prints the share of its schedules that reaches each move of interest, and a share below its floor is
red.**

- **Why:** of 10,000 generated schedules, 9,051 never reached the step under test, a rename. Only 6 crashed after it,
  and none had two writers.
- **Checked:** the moves of interest are at least each step of the protocol, a crash after each step, and two writers
  at once. Each has a floor, [set before the run](../../project-flow/references/measurements.md#the-limits-come-first-and-stay).
  A generator that never draws a crash must turn the run red.
- **A failure looks like** "10,000 schedules, no fault found", with nothing said about where they went.

## W5. Each switch has a test that needs it

**Each switch between the faulty and the repaired behaviour has a test that is red when that switch alone is off.**

- **Why:** with one switch off at a time, the tests of four of the nine findings did not depend on the configuration
  at all, and one switch turned nothing red.
- **Checked:** a script turns each switch off alone, runs everything, and prints the tests that turned red. A switch
  with no such test is reported, and so is a finding whose test gives the same result under every configuration.
- **A failure looks like** this, invented: the switch "store the letter before confirming it" is off, and the test
  named after the lost letter is still green.

## W6. Faults are planted in the repaired protocol

**Faults are planted in the repaired protocol, and not only by its author; each survivor is killed by a new test or
listed with the reason it changes nothing.**

- **Why:** 9 of 22 planted faults survived. Switches put back only the faults that are already known.
- **Checked:** the faults are in the tool's code (W1), and some are chosen by somebody who did not write the world. The
  report lists each fault with the test that turned red. "It changes nothing" needs its reason: what is the same with
  the fault and without it.
- **A failure looks like** a list on which every fault is the author's, or a survivor marked "harmless" and no more.

## W7. Progress is checked inside the search

**A tool that can never finish, or that leaves the user stuck, fails the search.**

- **Why:** progress was tested on single runs. The search passed a tool that could never finish.
- **Checked:** from every state that the search reaches, crashes included, some course leads to an end that the charter
  allows, once the outside actors stop. Plant "the last step never happens" and "always refuses": both turn the search
  red.
- **A failure looks like** this, invented: after a kill the lock stays, every later run says "busy", no photo is lost,
  and the search is green.

## W8. Facts for another tool come from what the world saw

**Facts handed to another tool (write sets, windows) come from what the world observed, never from the tool's report
of itself.**

- **Why:** the facts that the trial handed on came from the tool's own report of what it wrote. A write that the
  tool forgets to report is then missing from both.
- **Checked:** the double records each call at the port, and the facts are made from that record. Plant a write that
  the tool does not report: it must appear in the facts.
- **A failure looks like** a write set that always equals the tool's own log, and was never compared with anything else.

## What this way gives, and what it does not

Every schedule can be stepped through, and a run is cheap enough to repeat at each change. But only the listed moves
exist: a move that nobody wrote down is never tried, where a relational model covers every state within its scope. So a
small relational model, under [its own rules](model-rules.md), stays beside the world for the parts that are about sets
and not about time. Neither says anything about the shipped binary until a counterexample is
[replayed on it](../SKILL.md#the-work-in-order).
