# Step 4. From sketch to candidate

What a design needs before the owner can accept it. [Step 4](step-4-rfcs.md) says what the RFC
contains and who signs it; this page says what must have been run. The words *ground*, *cheapest
cheat*, *sketch*, *candidate* and *evidence row* are defined in [the flow](flow.md#the-four-grounds).

A design may be shown to the owner as a sketch at any time, to judge direction. It cannot be accepted
as one.

Probes, models and the skeleton are written by an implementing agent on the design's branch. They are
evidence for the design and are not "building" it: the skeleton's answers may be placeholders, and it
is not merged before acceptance. Probes may be merged at any time, because they are about the platform.

## The gates

Do them in this order: each is cheaper than the repair it saves in the next. What the order really
costs or saves has not been measured.

| # | Gate | Ground | Needed when the design | Size |
|---|---|---|---|---|
| 1 | [Probes](#1-probes) | platform | relies on anything the product does not own | at most a page of them |
| 2a | [The design's own statements in a checker](#2-the-model-is-of-the-design) | model | adds or changes a definition, a law or a decision | a few small files |
| 2b | [The charter's objectives asked of the design's definitions](#2b-the-objectives-asked-of-the-design) | model | the same, and [the selection](#which-objectives-to-ask) finds an objective; an architecture: always | the world model, run again |
| 3 | [Walking skeleton](#3-the-walking-skeleton) | program | adds or changes what a user or a caller can invoke | at most a day |
| 4 | [Seam trace](#4-the-seam-trace) | model, program | has more than one part, touches a format two parts share, or has a model | one table, and [one case run through each hand-over](#one-case-through-every-hand-over); for a model, [its fields against the design](#the-model-and-the-design-field-by-field) |
| 5 | [Cheapest cheats](flow.md#the-cheapest-cheat) | all | always; never `not applicable` | one line and one run each; and each proved statement [names its case](#a-proved-statement-names-its-case) |
| 6 | [Marks; snippets and examples run](#5-marks-snippets-and-examples) | all | always; never `not applicable` | — |
| 7 | [Attack](#6-attack) | all | always; never `not applicable` | by the size of the change |

**Probes come first because they give the model its words**: a model of a platform nobody asked says
what its author believes. The list of assumptions is finished only after gate 3, from what the skeleton
touched ([below](#1-probes)).

**`not applicable` is a claim.** It names which condition in the column "Needed when" is false, and cites
the row of the world delta that shows it (or "world delta: none"). "Too costly" and "could not run" are
`open`, never `not applicable`: they say that the evidence is missing, not that it is not needed. A gate
is never left out, because a missing line reads as an oversight or as a pass, and nobody can tell which.

Record the results in the RFC's Evidence section ([rfc-sections-template.md](rfc-sections-template.md)),
with one [evidence row](flow.md#evidence-rows) per claim the design relies on. Then write the `Checked`
line from the rows.

### The order for a small tool

For a tool of about a week. This order is a proposal: it has not been measured.

1. Show the sketch at once.
2. Try the cheats and the riskiest probes first: they are the cheapest way to lose the design.
3. Sketch the seam trace.
4. Check the smallest definitions that matter (2a), and ask of them the objectives they serve (2b).
5. Take one real path end to end. This is an early experiment, to lose a bad design soon. It is not yet gate 3,
   which asks for a path for every verb.
6. Finish the trace and the other paths.
7. Attack.

Cut scope before evidence. Never cut the failure that motivated the work, the challenge by someone else,
an effect that can be observed, or the honest limits.

## 1. Probes

A probe is the smallest real program or command that fails if one assumption about a platform is
false. A platform is anything the product relies on and does not own: a compiler, a filesystem, a
kernel interface, a terminal, a protocol, a file format, a library, another tool's output. **The
product's own past is one too**: a cache, a file or a state that the previous version wrote and the new
one reads. Probe it with an artifact that the previous version really wrote.

- **One per assumption**, against the real platform, never a fake of it: a fake repeats what you
  believe.
- **List from use, not from memory.** When the skeleton runs, list every call, file, format and tool
  it touched, and add a row for each that has none. A remembered list holds what its author already knew.
- **Name the failure it induced.** The process died; the system crashed; power was lost: they keep
  different things. A killed process loses no write the kernel already has, so it says nothing about a
  power loss.
- **Show that the event happened.** The id was reused, the write was lost, the other process did get in
  between. Without that the result is `inconclusive`, and the assumption stays `unprobed`.
- **Kept and run.** `probes/<assumption id>-<name>` in the repository, run with the gate. Its output
  names the platform and the version: a pass says nothing about another version.
- **Seen to fail once.** Run it where the assumption is deliberately broken, or show the run that
  refuted an earlier wording. Record the command. Delete a probe that cannot be made to fail.
- **No probe yet:** write `unprobed` wherever the assumption is listed, with the reason if it cannot
  be probed. `unprobed` is allowed at step 2. In a candidate each one is counted and named in Limits,
  and every promise that rests on it is conditional on it ([the rule](flow.md#evidence-rows)).
- **A refuted assumption** is a finding. Change the design; if the charter signed the assumption,
  propose an amendment.

**Claims about a language or a compiler.** The probes are attack programs, compiled: each tries, in
code the compiler accepts, to break what the design says cannot happen. Each contains the disputed
behaviour itself, and shows that it happened beside what the design's checker answered. The design states
what it relies on as an allow-list. What is not on the list is unknown, and unknown is refused, never
assumed harmless: a list of known dangers is always missing the next one. Each of its lines has been
[seen to matter](flow.md#every-line-of-a-list).

## 2. The model is of the design

- **Build it on the design's own definitions**, not on the charter's prose around a mechanism you
  guessed. A pass about a guessed mechanism says nothing about the design. Where the model is a copy written by
  hand, [a test compares the two](repair.md#a-copy-written-by-hand).
- **The checker first, the prose second.** Every logical or finite definition exists in the checker
  (Alloy through the referee; a proof checker where the word "proved" is used), and the prose quotes
  it with its file and name. There is no theorem that exists only as prose: until the checker has it,
  it is a statement marked `argued`.
- **Ask the small cases, and show that they were there.** For each law, a witness run finds an instance,
  in the scope used, of each boundary case in which the law's condition is met: none, one, two with equal
  values where equality matters, and the largest the scope allows. A fact elsewhere in the model can
  exclude the empty case, and the law then passes without having been asked.
  The [rules for a bounded model](../../objective-check/references/model-rules.md) hold in 2a and 2b: what a
  witness must contain, how far to search, and which faults a check must notice.
- **Give every mover a witness.** Each move of an adversary or of the environment has a run in which it
  happens. An actor that cannot move has not been resisted.
- **Ask the second question.** An assert asks whether the mechanism satisfies the laws. For every set of
  laws, another run searches for a second mechanism, or a second input, with the same result. What it
  finds is a cheat, a missing law, or a freedom the design states.
- **Run it again when a definition changes.** List, per definition, the checks that use it. A result
  from before the change is `stale`, and [a check says so](repair.md#whatever-is-derived), not somebody's memory.
- **Class each restriction that a pass rests on.** Start from the referee's core, then add what a core
  does not show: multiplicities, what never changes, the scope. Each is one of:

  | Class | Justified by |
  |---|---|
  | a definition of the design | the design's text, where the restriction is something the product itself does or refuses |
  | an assumption about the environment | a signed row of the charter that says this |
  | a search bound | nothing; it is reported as the bound |

  **The citation must justify the restriction itself**, not only mention the same thing. "An actor does
  not move here" is an assumption about the environment, also when it sits inside a definition of the
  design. A restriction that no citation justifies is an `unlisted premise`: the pass is reported as
  resting on it, and it goes to the owner as an assumption ([step 6](step-6-loop-back.md)) or out of the
  model.
- **List what the model cannot say.** Each item goes to a probe, the skeleton or the replay, or is
  listed as `unchecked`. A model contains only what its author knew.

### A proved statement names its case

A statement of the form "if these conditions hold, then this" is true when nothing can meet the conditions. It can
be proved, and it says nothing. So each statement with conditions **names one case** in which they all hold
together and the conclusion is not trivially true. **A check confirms that the case fits the statement**: it
applies the statement to the case, and does not only build something similar beside it.

Invented: "if a list is sorted and shorter than itself, searching it finds the item" can be proved, and no list
meets it. "If a list is sorted, searching it finds an item that is in it" names the list 2, 5, 9 and the item 5.
The empty list would not do: no item is in it.

Where the statement is about a mechanism's entry, the case is one that a caller can build through the public entry.

A statement with no such case is marked `open`, whatever the checker accepted.

### Trusted text carries its controls

Trusted text is whatever an engine believes without checking: an axiom, a specification of a library function, a
meaning written by hand. The aim is to have none. **Each item that remains** has:

1. **a control that uses that item and asks for `false`**, and fails;
2. **a planted wrong version of the item**, which turns a named control red;
3. where the item models code that can be run, **both run on the same inputs and compared**, as for
   [a copy written by hand](repair.md#a-copy-written-by-hand). Some inputs are asymmetric: swapping the two arguments
   changes the answer.

**A result with trusted text and without these is not green.** It is the rule for models,
[every fault turns a check red](../../objective-check/references/model-rules.md#every-fault-turns-a-check-red), asked
of what the engine is told.

It happened: a first set of trusted lines proved `false` while the run was green, and only a control that asked for
`false` showed it. An outside review of 3 January 2027 then found a hole in the controls. A trusted specification that
promised `false` for a library function passed them, because no control called that function. Hence "per item".

These controls test what the engine believes, not what the statement covers: **a mechanism's oracle is over
caller-built values and is attacked by a caller's program**
([how](../../second-opinion/SKILL.md#it-is-stated-over-what-a-caller-can-build)).

### 2b. The objectives asked of the design

The rules above hold for both halves of gate 2. In 2a the question is whether the design's own statements are
true. In 2b it is whether the charter's objectives survive them: put the design's definitions into the world
model as the mechanism, let its adversary move, and ask the objectives selected below.

**Both are needed.** 2a finds a false statement. 2b finds two true statements that an adversary walks between,
which no check of either statement can show. For an RFC, 2b is the "Run after" of its section on signed
objectives; it is not run twice.

#### Between the check and the act

Some objectives are about a sequence (start, end, publish) or about who did something. For these:

- **The model has separate events and separate actors.** A model in which checking and acting are one event
  cannot show what happens between them.
- **Ask what can happen between the check and the act**, and let every actor move there.
- **The check and the act it guards are one step, or the check is repeated at the act.** Repeating it earlier only
  makes the gap shorter. Where the platform offers no such step, the gap is a stated limit.
- **An actor that holds the owner's credentials can do what the owner can.** Say so as a stated trust, or close it.
  A record that "the owner approved" shows only that somebody with those credentials did.

Invented: a tool sees that the tests of a branch passed, and then publishes the branch. A commit that arrives in
between is published untested. Publishing the exact commit that was tested closes the gap.

#### Which objectives to ask

Defined here only; the other pages link to it.

1. Start from every entity, verb, definition and format that changes.
2. Add whatever reads, writes or cites one of them, and repeat until nothing is added. The "Depends on" column of
   the evidence rows and the seam trace show these links. A change reaches an objective through a part that
   neither of them names.
3. Ask every signed objective whose statement, parameter or check names anything in that set. For an architecture,
   and for a repair of several parts, ask all of them.
4. List the objectives left out, each with the reason.

### Promises outside a model

Two parts can agree in the model about every rectangle, and the letters are still cut off on the screen. For a promise
that is visual, or that no model can refute for another reason, write down before the work is handed out:

- the **representative cases**, the awkward ones included;
- a **near miss** that must be refused, judged by the owner;
- the **environment** it is produced in (fonts, terminal, sizes, versions);
- the **comparison**: what is compared with what, and which difference is a failure.

Then run the real path that produces the output, not a stand-in for it. Without these four the promise is `unchecked`.

## 3. The walking skeleton

The thinnest end-to-end program, written against the designed interfaces, compiled and run. It shows
whether the interfaces can carry what the product must do. What it computes may be a placeholder; what
it does to the world is real.

- **Assert what can be observed** on each path: the output, the state created, the input consumed; for a
  refusal, its reason. A stub can print success.
- **One path for every verb of the charter.** A verb that cannot be written is a finding about the
  design, not about the skeleton. A verb the design leaves for later is a path that says so and exits
  non-zero; it is counted as `open`, and the design claims nothing about it.
- **The shape of the real product, not a toy.** If the product is interactive, the skeleton waits for
  input. If it starts other programs, it starts one. If it keeps state, it writes and reads some.
- **The paths nobody designs for:** help and version; wrong arguments; the first run with no state; a
  second run; killed in the middle and started again. One of these may be `not applicable` by itself (a
  tool without state has no recovery path), by [the same rule](#the-gates) as a gate.
- **No way around the interfaces.** Where the skeleton had to call the platform directly, or change a
  signature, write it down: that is the finding.
- **Measure what the design costs.** Write one behaviour twice, directly and under the design, and
  report the lines and the running time of both. A number that decides has
  [its limit written first](measurements.md#the-limits-come-first-and-stay).
- **Anything others build on** (a library, a framework, a tool for building other things) has callers in
  place of verbs: each public entry point is used, and two small real clients, unlike each other, are
  built with the designed interfaces. One client shows that the design fits that client. The tool built
  with itself, and the rehearsal on an adopter, belong to [step 5](step-5-build.md): they need the
  product to work.
- **A shipped product** is its own skeleton. Add, on the branch, a path for each verb the RFC touches
  and run the list above on it.

In step 5 the skeleton is the first commit, and it grows into the product.

## 4. The seam trace

Follow one item end to end through every part and every mode, in one table. For a product the item is
one command, from its arguments to its last effect and what it prints. Each cell says what the item
means there and cites the definition it uses.

| Mode | <part 1: arguments> | <part 2: decision> | <part 3: effect> | <part 4: output and exit status> |
|---|---|---|---|---|
| normal run | `name` is a path as typed (section 2.1) | `name` is a resolved path (section 3.4) **differs** | ... | ... |
| first run, no state | | | | |
| failed run | | | | |
| run after a crash | | | | |
| item absent or empty at this part | | | | |
| state written by the previous version | | | | |

- Where two parts give the item different meanings, that is a finding. So is a cell with no
  definition to cite.
- **Absent or empty is asked at each part:** no input, no state, nothing to compare with, a process that
  is off. Each part has its own way to be empty, so one answer for the whole row is not enough.
- Each part coherent alone is not evidence. The person who wrote both parts reads past the gap, so
  quote the definitions; do not recall them.
- Trace the item that crosses the most parts. Then, at each boundary, **one witness for each distinct
  meaning an item can have there** (a path that is a link, an id that was reused): items on the same route
  can mean different things. Trace a second item in full only if it takes a different route.

### One case through every hand-over

The table compares meanings on paper. Two parts can each be right, and the value still changes on the way from one
to the other. So where one part hands a value to another (computed here, stored there, read back, compared later):

- **One case is executed through both parts**, with a value that is not the trivial one. Zero, the empty text and
  "no difference" often survive a broken hand-over.
- **Whatever is written down and read back has its round trip checked**: what is read back is what was written.
  Include the values that the written form finds hard: a separator inside the value, leading zeros, a line break,
  nothing at all.
- Keep the case. In step 5 it runs on the binary.

Invented: a test runner finds that the text `007` breaks a program, and saves it as `007`. The replay reads a
number, 7, which the program accepts. The failure is reported as gone. Saving is right, reading is right, and no
test of either part alone shows it.

### Who computes each input of a judgement

For a design that judges something: a checker, a test runner, a comparison, a count. **The checker does not lean on
the thing it checks.**

- **It never uses the judged program's own code for its bookkeeping**: printing, copying, comparing, ordering,
  hashing, cleaning up. Any of these can be wrong, or can stop, in the very program that is under suspicion.
- **Nothing that a verdict or a count depends on is computed only by the thing being judged.** List each input of
  the judgement with who computes it. Where the answer is "the judged program", compute it elsewhere, confirm it
  independently, or state it as a limit of the verdict.

Invented, a tool that grades sorting programs handed in by students:

| Input of the verdict | Computed by | So |
|---|---|---|
| the sorted list | the student's program | this is what is judged |
| "are two items equal?" | the student's own `equals` | wrong: an `equals` that always says yes passes. The tool compares the stored fields itself |
| how many cases ran | a counter that the student's program prints | wrong: the tool counts the answers it received |

The same is asked of the design's own checks, and first at
[the world stop](step-2-world-charter.md#2b-the-world-stop).

### The model and the design, field by field

A model can be right about itself and not be the thing that will be built. So every guard, and every field that the
model's gate uses, has a row: against the parameters of the design's function, the code where a tool is shipped, the
stored or sent format, and what a signature covers.

Invented: a parcel office hands out a parcel if the code matches and the parcel was not handed out before.

| Guard or field | Model | Function's parameters | Shipped code, 1.4.0 | Format | Signature covers it | Value supplied by | So |
|---|---|---|---|---|---|---|---|
| `code` | yes | yes | yes | yes | yes | the sender's label | same |
| `handedOut` | yes | yes | yes | no | no | the caller | **finding**: a caller who says "no" gets the parcel twice |
| `expired` | yes | yes | no | yes | yes | the sender's label | **finding**: designed, and never built |
| `weight` | no | yes | yes | yes | no | the tool, `scale.rs:42` | **finding**: the model never asks about it |

- **Who supplies the value** is asked of the design: computed by the tool or handed in by the caller, and covered by
  a signature or not. "Computed by the tool" cites the line that computes it; before there is code, it is a claim of
  the design and is marked so.
- **Every difference is a finding**: in the model, the design or the code only, or supplied by somebody else. A reason in
  prose does not settle it.
- A sibling tool that reads or writes the format has a column of its own.

## 5. Marks, snippets and examples

In a candidate every statement that claims something carries what checked it:

| Mark | Means |
|---|---|
| `[proved: <name>]` | the checker accepted the theorem of that name, about the definitions quoted, and its [case](#a-proved-statement-names-its-case) fits it |
| `[no counterexample: <scope>]` | a bounded model, run to that scope |
| `[probed: <id>]` | the probe of that assumption passed, on the version it names |
| `[run: <command>]` | executed: the skeleton, an example |
| `[argued]` | prose reasoning; counted in the `Checked` line |
| `[assumption: <id>]` | a row of the charter; with `unprobed` where it has no probe |
| `[open]` | not settled; also in "Open questions" |

- **Every snippet compiles and every worked example runs, by a command the document names**, as part of
  the gate. Take them from files that the gate builds, and do not retype them.
- **An example asserts its documented result.** One that is meant to be refused is run, and refused for
  the reason the document gives. A wrong answer can exit with 0.
- **A definition has one home.** A second copy is generated from it, or it is a finding, because two
  copies come to disagree and both look right.

## 6. Attack

A seat that did not write the design attacks it ([second-opinion](../../second-opinion/SKILL.md)). Use
the other maker's model. When it cannot be reached, use a fresh agent that is given the document and
not the author's reasoning. The document says which of the two it was.

**It scales with the change.** For an RFC whose world delta is "none", a second session that did not
write it is enough, and the document says so. Otherwise, at most two rounds.

**The reviewer works from a packet that belongs to the design**: the commit, the commands, what each status means,
the statements to press, how to plant a fault, and what is already known
([its contents](../../second-opinion/SKILL.md#the-packet)). A second round goes to the same reviewer, on the repairs.

**The reviewer chooses the challenges**: the cheats, the planted faults, the cases. The reviewer also runs
them when its runner gives it a sandbox; otherwise an implementing agent runs them as written and returns
the raw output. Either way **its counterexamples become permanent tests**, or the next change brings the
fault back.

**The oracle of a mechanism that other parts rest on is attacked earlier, by itself**
([how](../../second-opinion/SKILL.md#the-oracle-of-a-mechanism)).

**One round of repairs, then a measurement.** Round 2 waits for
[the numbers that could overturn the design](repair.md#after-one-round-measure). The design names them, with their
limits, while it is being written.

The attack is on the finished candidate. In a repair, a [challenge of the decisions](repair.md#the-procedure)
comes earlier, and does not replace it.

The attack also compares the `Checked` line with the evidence rows, as long as the line is
written by hand.

After any review, whoever did it:

1. Name the **class** of each defect ("a law that was never asked about the empty case") and the ground
   that should have caught it. The reviewer challenges both: the author's sorting is the easy one.
2. Search the whole document for its siblings. Record what was searched and what was found.
3. Run again every check tied to a definition that changed, until it passes, and read the trace rows that cite it.

A repair that patches the listed items only is not done: the reviewer found samples, not the list. What
more is owed depends on [the scope of the repair](repair.md#what-a-repair-owes-by-scope).

## Against ceremony

- A probe or a cheat that has never been seen to fail is no evidence. One that cannot fail is deleted.
- Leave a section empty rather than fill it without a run. Empty is counted; filled-in is believed.
- **When most answers to a required field are the null answer** ("none", "n/a", "plain"), review the field,
  not the author. It asks the wrong question, or it is asked of the wrong documents.
- **Sizes.** A bug fix owes nothing on this page. A new verb owes its path in the skeleton, probes for what
  it newly touches, and the objectives [selected](#which-objectives-to-ask). A new project owes at most a day of skeleton and a page of probes. Gates 5 to 7
  scale with what there is to challenge.
- What all this still does not catch is listed in
  [the flow](flow.md#what-the-grounds-do-not-catch). Say it in the RFC's Limits where it matters.
