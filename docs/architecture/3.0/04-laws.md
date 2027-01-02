<!-- converted -->
# 4 Laws

Map: [3.0](../3.0.md). Definitions and statements: [wiki page 4](../../wiki/3.0/3.0-04-Laws.md). This page says how they will be built, what it costs, and what is open.

**In short.** A law is a Rust predicate over the input and the answer of a kernel function. tauten generates the claim that the function returns on every input and the law accepts the answer. Engines show it, and the strength of what they showed is defined on [wiki page 6](../../wiki/3.0/3.0-06-Verdict.md). Every function that the product runs and that has a choice in its answer owes a case for each outcome. Every one with a branch owes a grade that says how much its laws fix. Laws, cases and generators owe a short fixed list and no laws of their own.

## What 2.x has, and what failed

2.x has theorems in Lean about a translation of the Rust (none of them is a statement of this design, such as A1). They are listed by hand in two places, with a calibration that mutates and checks again.

| Fault | Cause |
|---|---|
| [#308](https://github.com/tauten-dev/tauten/issues/308), [#369](https://github.com/tauten-dev/tauten/issues/369) | a second translator whose statements can be false of the program; arithmetic that means one thing in Rust and another in the statement |
| [#301](https://github.com/tauten-dev/tauten/issues/301), [#402](https://github.com/tauten-dev/tauten/issues/402), [#401](https://github.com/tauten-dev/tauten/issues/401), [#391](https://github.com/tauten-dev/tauten/issues/391) | what is owed for a function decided by lists, names and position; a definition accepted as a statement with a proof |
| [#373](https://github.com/tauten-dev/tauten/issues/373), [#372](https://github.com/tauten-dev/tauten/issues/372) | a decision that always refuses satisfies its claims; a function that nothing finished depends on |
| [#334](https://github.com/tauten-dev/tauten/issues/334) | a proof run with no claims was green |
| cost | mutation was 99% of a gate of 3 h 47 min in 0.x |

What 3.0 does instead:

1. The law is the Rust function, read by every engine.
2. What is owed is derived from the calls and the types. No list, name or attribute makes a function owe less.
3. Outcomes are asked for at every position of the answer, and both the function and its laws are checked at each case.
4. How much the laws fix is one claim, determination. Mutation testing is a separate and weaker one, for the functions whose laws leave something open.
5. Search is outside the gate.

## What the author writes

Laws, cases, observations and witnesses are plain functions with an attribute that names their subject. The attribute supplies a statement or evidence. None of them decides whether a function is a subject; the calls do.

| Attribute | On | Says |
|---|---|---|
| `law` | a function of the inputs and the answer that returns `bool` | the property |
| `case` | a function without arguments that returns an input | the input for one outcome, and which outcome |
| `observe` | a function of the answer or the state | the part that was promised, for the grade `determined up to` |
| `witness` | a function without arguments that returns an input | an input that kills a mutant, and the mutant |

An outcome that no input gives is declared with a macro of its own, `impossible!`, with the reason, and is counted. It is no attribute, because Rust would attach one to the next item, which is about something else.

A law, two cases and a wrong version of `free_slot` as they look in compiled Rust are in `spec/3.0/sketch/pool/src/lib.rs`, and wiki 4.7 quotes them.

<!-- code sketch/pool/src/lib.rs#live -->

```rust
/// A case is a function without arguments, so it can also build a value that owns memory.
#[tauten::case(of = is_live, gives = true)]
pub fn live() -> (Table, RawHandle) {
    (vec![SlotMeta { generation: 3, state: SlotState::Occupied }], RawHandle { index: 0, generation: 3 })
}
```

<!-- end -->

A relation that every operation keeps needs no attribute of its own. It is a predicate, and each operation has a law that uses it.

## How what is owed is derived

All of it is computed from the [facts](01-facts.md), for each function of a kernel crate, in this order.

1. **Level.** Follow the calls from the roots of the artifact. What they reach is a subject, everything else a statement. For a statement, its role gives a fixed list and the derivation is done with it.
2. **Origin.** A function that the compiler's own record of expansion gives to a standard derive owes nothing. The attribute `automatically_derived` is not read, since anybody can write it.
3. **Fragment.** If a mutable reference can leave the function, in the returned type or behind a `&mut` parameter, the function is outside the definitions of wiki page 4. Its claims rest on tried inputs, and no grade above `mutants` is given.
4. **Positions.** Walk the returned type, and what each `&mut` parameter points to, through fields, references and boxes. Look at each type once for the types it stands in, so that sharing costs nothing. Stop at a collection and where a type would be entered inside itself. Print where it stopped. Answer "unknown" for a type that cannot be seen into, and for more than 1,000 types or positions.
5. **Equality.** For the grade by the form of a law, take the `==` that the body of the law resolves to. It has to compare the answer with a value of the same type. Then ask whether `==` of that type is the language's own, and not of a float, or derived for every part.

The attack corpus has a first version of these rules, `spec/3.0/attacks/probe/src/rules/nv.rs`. It is an instrument for trying the definitions and no draft of the reader. What it says about the two functions of the example with levels:

| Program | Says |
|---|---|
| `n-law-owes-no-law` | a correct function with a law and both cases; the law owes nothing further |
| `n-two-levels` | a helper that the product and the law both call owes two outcomes |

## Engines

An engine is behind an adapter, and the adapter is tauten's code. It is two functions without effects: one turns a claim into a program to start with its arguments, the other turns what the program wrote into a record. The loop starts the program. So the adapters stay under the empty budget.

An adapter gives a record only when every case and witness evaluated inside the engine gave the answer of the compiled function. A disagreement gives no record and is an error of the run, "engine and compiled code disagree".

**An engine runs no code of the product that the claim does not name.** The first skeleton gave the function a copy of the input, made by the product's own `Clone`. With a `Clone` that loses a part, a wrong function was held:

<!-- out sketch/expected/engines.txt#a `Clone` that gives another value -->

```text
a `Clone` that gives another value, and a `Debug` that ends the process
```

<!-- end -->

Now an input is made and lent, to the function and to the laws. An argument that the function takes for itself is made again, in the same way. Nothing is copied, compared, sorted or dropped by the engine. The job of a case asks every law about the actual answer, and the laws are in its key. An input without a generator is drawn by its number, so a type with many values is no work. An engine that tries every value refuses a type with more than 65,536 of them and says so:

<!-- out sketch/expected/engines.txt#an input with 32 parts -->

```text
an input with 32 parts of two values each
```

<!-- end -->

**No engine ties its result to the function.** In a bake-off, deleting the one attribute that connected a function to its specification let a changed function pass in two tools; only a count of verified items fell by one. So the link is tauten's:

- tauten lists, from the facts, every claim that is owed, and hands each to the engine with an id;
- only a record with that id counts. A total or a summary is never read;
- where a function needs a second text as its specification, because it has a loop or returns early, "the function equals its text" is one of the listed claims. Without the attribute that claim has no record, and the run is red.

### What a verdict is of

Decided on [#567](https://github.com/tauten-dev/tauten/issues/567) for the verifier, after a comparison of guessed configurations was defeated twice.

- **One named build, taken from the compiler's own invocation.** `tauten.toml` lists the artifacts that are released, with their profiles (`[[released]]`). With none it is what `cargo build --release` makes: each program of the workspace, or its libraries. Cargo builds each of them with the reader in the place of the compiler. The facts, what is owed and the input of the verifier come from that one invocation. Its arguments, in their order, and the libraries of the toolchain make the hash in the header. Each build has its own verdict, and the result prints each.
- **Overflow checks are on** for a kernel in every build that is listed, or it is red.
- **The conditions of the verifier are those of the build**, except for three of its own. Both print theirs, and a difference is red. The compiler reports each use of one of the three outside of an annotation, and that is red too.
- **The names of the verifier's library are in no scope of the author's code.** What is generated calls them by their full path.
- **What is assumed of the standard library is listed** for the verified laws, and counted.
- **A law depends on the answer of its function** only if that is shown: it fails when the function is hidden, and the verifier knows one answer for everything else that the law leads to. Otherwise nobody knows, and that is red.

A green says nothing of a kernel that somebody else builds, as a library with flags of his own. That an artifact is released from the build that was listed is a condition of the release tier, and it is printed with every result.

### The position, and its grounds

Three adapters: a sampler (proptest), a verifier (Verus), and a proof kernel (Lean, over the translation by Charon and Aeneas). Accepting this is decision 1 of [the owner's decisions](16-decisions.md). The bake-off of 1 January 2027 gave each tool the same kernel decision with its step machine, one invariant, one positive obligation and six planted faults:

| | Sampler | Bounded model checker (Kani) | Verifier (Verus) | Proof kernel (Lean route) |
|---|---|---|---|---|
| what was shown | the invariant on sampled runs of up to 40 steps | one step from any state that satisfies a hand-written invariant, for one destination; 2 of 35 harnesses ran out of memory at 10 GB. Without an invariant: one step from the start | the invariant for runs of any length, any work list, start and merge included | the invariant for all reachable states, in a world that lacked one moment |
| clean run | 7 s build, 21 to 26 s for a million runs; every planted fault within about 4 s | 1,413 s | 8 to 9.5 s, and the same after a change | 22 s translation check and 459 s build |
| text written | 380 lines | 295 | about 500 of specification and proof, 190 attribute lines, 15 product lines; 59 lines of second text for four functions | the proof reaches 8,660 hand-written lines, shared with others |
| after a refactoring that kept behaviour | 0 lines | 0 | 6 | about 20, three tries |
| shares tauten's pinned compiler | yes | no | no | yes |

1. **`verified`, by Verus, is the default for claims about all inputs.** At 9 s it fits the tier of every test run. For a function without a loop or an early return the Rust body serves as its own specification, so nothing is written twice.
2. **`proved`, by the Lean route, is kept for a small fixed set**: tauten's own kernels, stage 0 of the bootstrap, and any claim an owner marks. tauten judging itself is the one place where a fault in the verifier could hide a fault in what reports it. No product owes it by default.
3. **A bounded model checker is not required.** Where it needed a hand-written invariant to get past one step, the verifier took the same invariant and covered every size in seconds.
4. **Two engines on one law are allowed and not required.** Both records are printed, and a refutation by either one is a refutation.

| Objection | Answer |
|---|---|
| one trial, one builder, one protocol, and a Lean proof that already existed | true. The position is stated with the measurements that would overturn it, and an engine is an adapter |
| a verifier with an SMT solver times out, and is unstable across versions and load | the pinned digest is a manifest entry, so a new version means that everything is verified again. Limits are set in the solver's own count of work where it has one, not in seconds. A failure or a time-out is never taken from a cache. A claim that flips between two runs with one key is the error "unstable evidence" |
| a verifier can be told to trust | the adapter lists every trusted item from the verifier's own report, and each is a counted relaxation |
| about 190 lines of attributes in one kernel | they are evidence and not statements, and sit under a configuration flag that adds attributes and no code; a rule checks that nothing else depends on the flag. They are a cost in reading the kernel |
| a second pinned toolchain that reads the source through another compiler version | this is join 1 of the [trusted base](09-trusted-base.md), and it is wider for Verus than for the Lean route. Every case and witness is stated to the engine and must give the compiled answer |
| two strengths for "all inputs" cost twice | the Lean route is paid once, by tauten, for proofs that exist |

**What would overturn it.** None of these has been run.

- The same exercise on two more kernels, one of them by another builder on a kernel without an existing proof. If Verus cannot state the claim, needs more than the 60 s of its tier, or needs more text by hand than the Lean route, the default goes back to the Lean route.
- Each verified claim run twenty times under load and on two versions of the verifier. A flip that the limit does not remove makes `verified` unusable as a gate.
- A case on which the verifier's answer differs from the compiled one. Then that toolchain is dropped.
- The laws of tauten's verdict kernel in both engines. If the Lean text is not much longer there, the second engine is not worth a second toolchain.

## Tested against itself

What runs today, in `spec/3.0`:

- nineteen programs of the family `n`, each under the first rules and the present ones;
- wrong versions of `free_slot` and of `alloc_slot` against the first law and the present ones;
- nine wrong laws and functions, in Lean.

What the implementation has to add:

- the six planted faults of the bake-off: a fault in the decision (red); a decision that always refuses (red by a missing case, and not by a safety law); a refactoring that keeps behaviour (green, no statement changed); the link between function and statement removed (red); a false assumption about the world (counted and shown); a weakened property (seen by the ratchet);
- a law that is always true; a law that calls its function; a case whose function gives another outcome; a witness that no longer kills; a proof of another statement; a proof with an added axiom: each red;
- a law whose helper changed while its own text did not: the cone changed, and the ratchet counts it;
- the wrong versions of `propagate` against its law;
- an adapter made to read another feature set: its record is invalid;
- a verifier's report whose total is right and in which one id is missing: red;
- a verifier told to trust one more item: the count of relaxations rises by one;
- a time-out under load followed by a clean run: the time-out is not found in the cache.

## Cost

Sampler: tier b; build 7 s, 21 to 26 s for a million runs (measured). Verifier: tier b; 8 to 9.5 s for one kernel's invariant at any run length (measured, one trial). Proof kernel: tier c; 22 s and 459 s for that kernel, about 606 s for the largest adopter's gate by the 2.x route (measured). Grades: [part 12](12-tiers-and-cost.md). Search is unbounded and outside the gate: 67 to 431 s for a product at 5 s for each outcome (measured).

What adopters would owe with outcomes counted at the head of the type: 34 to 48 new statements across seven products, against 1,298 under a rule of fixed shape (measured). By position they will owe more, and how many is not measured.

## Open

| Question | What would settle it |
|---|---|
| outcomes that no position shows: a number as an answer, a list of answers, answers below a type that holds itself | run the rules over the seven adopters and count such answers; then decide whether kernel functions may give them |
| how many cases the positions of a real syntax tree ask for | the same run |
| whether an author finds the relation that is kept, such as "spent", without help | the first products; `find` could propose one from a failing sequence of calls |
| whether the grade `determined up to` is worth its third claim beside a kept relation | the same |

## If the author does not use it

A public function with a branch, a loop or a call, and no law, is red at the first build, with a law skeleton for its signature. A law that says nothing is red by rule NV and by its grade.
