# Step 4. From sketch to candidate

What a design needs before the owner can accept it. [Step 4](step-4-rfcs.md) says what the RFC
contains and who signs it; this page says what must have been run. The words *ground*, *cheapest
cheat*, *sketch* and *candidate* are defined in [the flow](flow.md#the-four-grounds).

A design may be shown to the owner as a sketch at any time, to judge direction. It cannot be accepted
as one.

Probes, models and the skeleton are written by an implementing agent on the design's branch. They are
evidence for the design and are not "building" it: the skeleton does nothing useful, and it is not
merged before acceptance. Probes may be merged at any time, because they are about the platform.

## The gates

Do them in this order: each is cheaper than the repair it saves in the next.

| # | Gate | Ground | Needed when the design | Size |
|---|---|---|---|---|
| 1 | [Definitions in a checker](#1-the-model-is-of-the-design) | model | adds or changes a definition, a law or a decision | a few small files |
| 2 | [Probes](#2-probes) | platform | relies on anything the product does not own | a few dozen lines each |
| 3 | [Walking skeleton](#3-the-walking-skeleton) | program | adds or changes what a user or a caller can invoke | a day for a small tool |
| 4 | [Seam trace](#4-the-seam-trace) | model, program | has more than one part, or touches a format two parts share | one table |
| 5 | [Cheapest cheats](flow.md#the-cheapest-cheat) | all | always | one line and one run each |
| 6 | [Marks; snippets and examples run](#5-marks-snippets-and-examples) | all | always | — |
| 7 | [Attack](#6-attack) | all | always | at most two rounds |

A gate that does not apply is written `not applicable: <why>`. It is not left out, because a missing
line reads as an oversight or as a pass, and nobody can tell which.

Record the results in the RFC's Evidence section
([rfc-sections-template.md](rfc-sections-template.md)). Then write the status line: `Checked:
candidate: <the gates passed>; argued N, unprobed N, open N`.

## 1. The model is of the design

- **Build it on the design's own definitions**, not on the charter's prose around a mechanism you
  guessed. A pass about a guessed mechanism says nothing about the design.
- **The checker first, the prose second.** Every logical or finite definition exists in the checker
  (Alloy through the referee; a proof checker where the word "proved" is used), and the prose quotes
  it with its file and name. There is no theorem that exists only as prose: until the checker has it,
  it is a statement marked `argued`.
- **Ask the small cases.** Every law is run on the empty set, one element, and two that are equal.
- **Run it again when a definition changes.** List, per definition, the checks that use it. A result
  from before the change is void.
- **List what each pass rests on.** Start from the referee's core, then add what a core does not
  show: multiplicities, what never changes, the scope. Each clause is a definition of the design
  (cite it) or a row of the charter (cite its id). Anything else is an `unlisted premise`: the pass is
  reported as resting on it, and the premise goes to the owner as an assumption
  ([step 6](step-6-loop-back.md)) or out of the model.
- **List what the model cannot say.** Each item goes to a probe, the skeleton or the replay, or is
  listed as `unchecked`. A model contains only what its author knew.

## 2. Probes

A probe is the smallest real program or command that fails if one assumption about a platform is
false. A platform is anything the product relies on and does not own: a compiler, a filesystem, a
kernel interface, a terminal, a protocol, a file format, a library, another tool's output.

- **One per assumption**, against the real platform, never a fake of it: a fake repeats what you
  believe.
- **Kept and run.** `probes/<assumption id>-<name>` in the repository, run with the gate. Its output
  names the platform and the version: a pass says nothing about another version.
- **Seen to fail once.** Run it where the assumption is deliberately broken, or show the run that
  refuted an earlier wording. Record the command. Delete a probe that cannot be made to fail.
- **No probe yet:** write `unprobed` wherever the assumption is listed, with the reason if it cannot
  be probed (a power loss). `unprobed` is allowed at step 2. In a candidate each one is counted in
  the status line and named in Limits.
- **A refuted assumption** is a finding. Change the design; if the charter signed the assumption,
  propose an amendment.

**Claims about a language or a compiler.** The probes are attack programs, compiled: each tries, in
code the compiler accepts, to break what the design says cannot happen. The design states what it
relies on as an allow-list. What is not on the list is unknown, and unknown is refused, never assumed
harmless: a list of known dangers is always missing the next one.

## 3. The walking skeleton

The thinnest end-to-end program, written against the designed interfaces, compiled and run. It does
nothing useful. It shows whether the interfaces can carry what the product must do.

- **One path for every verb of the charter.** A verb that cannot be written is a finding about the
  design, not about the skeleton. A verb the design leaves for later is a path that says so and exits
  non-zero; it is counted as `open`, and the design claims nothing about it.
- **The shape of the real product, not a toy.** If the product is interactive, the skeleton waits for
  input. If it starts other programs, it starts one. If it keeps state, it writes and reads some.
- **The paths nobody designs for:** help and version; wrong arguments; the first run with no state; a
  second run; killed in the middle and started again.
- **No way around the interfaces.** Where the skeleton had to call the platform directly, or change a
  signature, write it down: that is the finding.
- **A library** has callers in place of verbs: one small program that uses each public entry point.
- **A tool for building other things:** the skeleton includes the tool built with itself, and one
  thing built with it.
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

- Where two parts give the item different meanings, that is a finding. So is a cell with no
  definition to cite.
- Each part coherent alone is not evidence. The person who wrote both parts reads past the gap, so
  quote the definitions; do not recall them.
- Trace the item that crosses the most parts. Trace a second only if it takes a different route.

## 5. Marks, snippets and examples

In a candidate every statement that claims something carries what checked it:

| Mark | Means |
|---|---|
| `[proved: <name>]` | the checker accepted the theorem of that name, about the definitions quoted |
| `[no counterexample: <scope>]` | a bounded model, run to that scope |
| `[probed: <id>]` | the probe of that assumption passed, on the version it names |
| `[run: <command>]` | executed: the skeleton, an example |
| `[argued]` | prose reasoning; counted in the status line |
| `[assumption: <id>]` | a row of the charter; with `unprobed` where it has no probe |
| `[open]` | not settled; also in "Open questions" |

Every code snippet compiles and every worked example runs, as part of the gate: take them from files
that the gate builds, and do not retype them. A snippet that is meant to be refused is run and
refused.

## 6. Attack

A seat that did not write the design attacks it ([second-opinion](../../second-opinion/SKILL.md)). Use
the other maker's model. When it cannot be reached, use a fresh agent that is given the document and
not the author's reasoning. The document says which of the two it was.

For an RFC whose world delta is "none", a second session that did not write it is enough, and the
document says so.

After any review, whoever did it:

1. Name the **class** of each defect ("a law that was never asked about the empty case").
2. Search the whole document for its siblings, and say what you searched.
3. Run again every check tied to a definition that changed, and read the trace rows that cite it.

A repair that patches the listed items only is not done: the reviewer found samples, not the list.

## Against ceremony

- A probe or a cheat that has never been seen to fail is no evidence. One that cannot fail is deleted.
- Leave a section empty rather than fill it without a run. Empty is counted; filled-in is believed.
- Scale by the table of gates, not by leaving steps out in silence.
- What all this still does not catch is listed in
  [the flow](flow.md#what-the-grounds-do-not-catch). Say it in the RFC's Limits where it matters.
