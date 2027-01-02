<!-- converted -->
# 10 Nothing is opt-in

Map: [3.0](../3.0.md). Exact definitions and statements: [wiki page 10](../../wiki/3.0/3.0-10-Nothing-is-opt-in.md).

**In short.** What a function or a crate owes is computed from the compiled program and the relaxations alone. The author supplies statements and evidence. A statement can only add to what is owed. The only way to owe less is a relaxation, which is counted. The check is inside the compiler. From a red run to a green one there are exactly eight ways, and the two that owe less are in the count. What a run on the server did not see met is kept there, so neither another run nor a deleted law makes it go away ([part 7](07-ratchet.md)).

Every part of the design can be built as something that an author turns on, and 2.x built most of them that way. That is why this is a part of its own.

## What 2.x has, and what failed

| In 2.x | Consequence |
|---|---|
| components and their budgets are declared in a configuration file | a crate nobody listed has no budget |
| kernel functions and their claims are two hand-written lists | an unlisted function owes nothing ([#301](https://github.com/tauten-dev/tauten/issues/301)); a trial found the fixed-shape recogniser matched none of the statements that existed |
| constructs are attributes | code that does not use them is unchecked |
| the check is a command | a runner that leaves it out passes ([#307](https://github.com/tauten-dev/tauten/issues/307)) |
| the agent guide is written by hand | it describes checks that do not exist and misses ones that do ([#305](https://github.com/tauten-dev/tauten/issues/305)) |

## The mechanisms

| Mechanism | Position |
|---|---|
| an empty effect budget for each crate by default | **Kept, and sharpened.** No function of a product performs an effect. An effect is a request that the kernel returns. Only a capability that the product defines has a budget that is not empty |
| types at the boundary | **Kept, and made structural.** The boundary is where a value enters from outside, read from the facts (wiki 3.4). Collections are included. A type that says nothing about its values is printed in a figure for each kernel and is no relaxation |
| laws owed by structure | **Kept.** A decision, a step function, and a public function with a branch, a loop or a call owe a law |
| laws tried by changed functions | **Changed.** The claim is that the laws determine the function, and changed functions are its sampled strength. Cost and fallback: [part 12](12-tiers-and-cost.md) |
| a world for every step function, every effect taken, a crash at every point | **Kept, and moved into tauten.** The composition and the default world are tauten's, so nobody has to remember them |
| from the charter to the code | **Kept for promise-level claims only.** A law of one function names no objective. If every law had to name one, authors would learn to write any id |
| tauten in the place of the compiler | **Kept.** Facts and every rule about one crate at `cargo check`. The library does not compile without it |
| guidance in every diagnostic | **Kept, and enforced by type.** A rule without a correction does not compile |

## How it will be built

**The wrapper.** The project template writes one line:

```toml
# .cargo/config.toml
[build]
rustc-wrapper = "tauten-rustc"
```

It is the wrapper for every crate. Cargo has a second setting, `rustc-workspace-wrapper`, which covers the members of the workspace only. An earlier form of this page used that one. With it the library itself is compiled without the reader, and its guard stops the build. It would also leave the effects of dependencies unread. The recorded runs are in row wrapper.

The wrapper decides for each crate what to do, from the metadata of Cargo:

| Class | How it is known | What is done |
|---|---|---|
| workspace | a member of the workspace | facts, rules, everything owed |
| qualified | its source and version are in the list of qualified crates, and its own manifest has the digest that is pinned | the facts are made and compared with the pinned ones; nothing is owed again |
| other | anything else | facts about effects; one relaxation "dependency not under tauten" |

The class is never read from the crate itself. A crate that says that it is qualified is in the class "other".

**The guard of the library** is a compile error unless the reader has set its flag. The documentation tool is another program, and no wrapper of Cargo covers it. Cargo has a setting of its own for it, beside that of the wrapper, and both name a program of the reader. So the reader knows a documentation build by the program that runs, and not by a flag that anyone can set.

**The derivation** has two functions. One takes the facts and the relaxations, and gives what the subjects owe. It has no argument for statements, so it cannot depend on one. The other takes one statement and gives what that statement owes. The obligations are the two together.

**Instances.** A generic function is judged in the unit that creates an instance of it. When a crate above creates one, the reader judges it there, from the body that the compiler keeps for it. The rules for instances are in [part 2](02-effects.md).

A diagnostic, in the form that the compiler's own take:

```text
error[TAU-L001]: `next` owes a law: it is public and has a branch
  --> kernel/src/lib.rs:12:8
   |
12 | pub fn next(after: Generation) -> Option<Generation> {
   |        ^^^^
   = construct: law
help: say what is true of every answer
   |
   | #[tauten::law(next)]
   | fn next_law(after: Generation, out: Option<Generation>) -> bool {
   |     /* what must hold */
   | }
```

## Tested against itself

What is checked now:

- in Lean: the eight ways are all there are, and none is superfluous (rows N and N.each); what a subject owes does not depend on statements (row N-principle); the counterexamples to the earlier forms;
- by runs of Cargo on a small product: where the library compiles and where it does not (row wrapper).

What will be checked on the built tool:

- One planted crate for each row of the table in wiki 10.1. Each is red at `cargo check` with the id of the rule, or counted, as the row says. Its correction compiles when it is applied.
- **Changes with a known direction**, from a green corpus. Take away one record of a required job, one fact file, one statement that something owes: the run is red. Take away one counterexample from a red run: its job has no answer, and the run is still not green. Add one relaxation: the count rises.
- A change that must *not* be expected to go red: deleting a law that nothing else owes. The run may stay green. Then a promise is gone, and the count is what shows it.
- A dependency moved from the class "workspace" to a path outside it: the count rises by 1.
- The guide for agents is generated. A planted rule without a correction does not compile.
- The corpus built without the wrapper does not compile. Built with the flag set by hand it compiles locally, and the job of the server refuses it.

## What is open

- **Instances** (row instance-local). Three programs of the corpus still get through the rules as they are.
- **How many function items there are.** A reader that misses a function owes nothing for it. The number that the reader found has to be compared with one that comes from elsewhere: a second pass of the compiler that does not share the reader's code. Until there is one, the number is a row of the trusted base.

## Cost

Tier a. This part adds the derivation of what is owed to the check of each crate. The wrapper reads every dependency once for each version and each set of features, and keeps the facts.

## Limits: what cannot be forced

An invariant that nobody stated; a good law and not a copy of the code; the right observation or goal; the truth of an assumption; a construct of tauten where a type of the product plays its part; the signature of the owner; code that is not built. Wiki 10.7 says for each what is done instead. Wiki 10.8 has the chain from objective to program, link by link, and the nine moves left to an author who wants green cheaply. The first of them, to restate the code as its law, is not counted. It is the weakest point of the design.

## If the author does not use it

That is what this part is about: nothing in it is for the author to use.
