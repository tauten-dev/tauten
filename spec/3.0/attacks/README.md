# Programs that test the rules about Rust

Each program here compiles, runs, and tries a statement of the 3.0 design about what Rust code can do. Some break a
statement. Some are caught. Some are correct code that has to pass. The directory is called `attacks/` for that reason
and for no other: nothing here is aimed at a system, and the programs touch nothing but their own memory and files.
The design is a draft (`docs/architecture/3.0.md` and `docs/wiki/3.0/`).

**What this is for.** The programs become entry tests of the reader. It has to refuse every program that is marked
`BREAKS` under the old rules, and must keep refusing those marked `caught`. The ones marked `passes` test the other
direction: correct code that the rules must not refuse. Until the reader exists, these programs are the evidence for
what the statements may say.

| File | Holds |
|---|---|
| [`FINDINGS.md`](FINDINGS.md) | per statement, what broke it at first, how ordinary the code is, and the smallest hypothesis that would exclude it. A record of that time, not kept current |
| [`COVERAGE.md`](COVERAGE.md) | every construct of the compiled form and a walk through the language: is there a fact, does a rule read it |
| [`attacks.d/`](attacks.d) | one table per family, one line per program, with its outcome and the rules' answer under the old and the new rules |
| `corpus/<id>/` | one crate per program. The head of `main.rs` says what it targets, what it shows and why the facts miss it |
| `refused/<id>.rs` | programs that the compiler itself rejects |
| `accounts/<id>.txt` | the rules' answer and the compiled form of the functions concerned, as the compiler prints it |
| `probe/` | the instrument that writes the accounts; one module per family of rules in `probe/src/rules/` |
| [`../fragment/`](../fragment) | the four lists of what a kernel may use (constructs, types, functions, items), the table of the traits that a product may implement and the tool relies on, and what was measured on them |
| `conditions.tsv` | the conditions of the rules about constructs, obligations, boundaries and the form of a law, each with the program that notices when it is turned round |
| `owned.tsv` | the operations of the standard library that may hold an obligation, each with its reason |
| `steps.tsv` | the rules that ask the compiler about a type or a call, with what each refuses when there is no answer, and its limit. They ask in one place, `probe/src/step.rs` |
| `refusals.tsv` | each place where a missing answer is refused, with a program that tries it, or the reason why none does |
| `sweep/`, `sweep.txt` | the types that stand for the parameters of each public type of the library, and what the sweep found: the numbers, and each type that the walk refuses, with the reason |
| `catalog.tsv` | the catalogue entries of the **old** rules, each with its reason |
| `stand-ins/`, `deps/` | the design's constructs written by hand, and dependencies that a program needs |
| `wrapper/` | the measurement of how Cargo applies a compiler wrapper |

## Running it

```sh
./run.sh                                # under the old and the new rules, with the toolchain of the repository's rust-toolchain.toml
ATTACKS_IMAGE=<image> ./run.sh          # in a container that has the toolchain, without a network
```

`run.sh` also calls the first five of these. Each can be run alone in the same way, and each has `--bless`:

| Script | Asks | Red when |
|---|---|---|
| `purity.sh` | does a function that the rules accept give one answer in two processes, with other addresses and seeds? | one gives two, or the two planted ones are not found |
| `lines.sh` | if one line of the four lists, or of the table of traits, is turned round, which program notices? | the answer is not the recorded one |
| `conditions.sh` | the same for each condition of the rules | the same |
| `steps.sh` | does a rule ask the compiler by itself, and what changes when it takes a missing answer for a good one? | a rule does, a refusal has no line in `refusals.tsv`, or the answer is not the recorded one |
| `sweep.sh` | for every public type of `core`, `alloc` and `std`: does the walk over types report what the compiler lists as its fields, and does the step find the table of each trait object that it can end in? | one thing that the compiler lists is not reported, or another type is refused than `sweep.txt` says |
| `reached.sh` | which functions and constructs do the kernels of the three example products use? | the measurement differs from `../fragment/reached.txt`, or a kernel reaches nothing |

`reached.sh` needs the crates of the sketch from Cargo's registry on this machine, so run `../sketch/check.sh` before it.
`../check.sh` runs all of them in the right order.

`--rules old` or `--rules new` runs one of the two. The **old** rules are those of the pages at commit `7f12dd5`. Their
column is frozen: a program that broke a statement stays as a control. The **new** rules start as the old ones and
change with the pages. Besides the four outcomes of the old column, the new one may say `passes` (correct code that the
rules now accept), `outside` (the statement no longer speaks about it) or `unknown` (the rules decline to answer).

It prints `BREAKS <id>` or `failed <id>` for each program. It exits non-zero only if an outcome differs from the
recorded one, if the compiler has a construct that `COVERAGE.md` does not list, or if Cargo applies its wrappers
differently. `--bless` records the accounts of this run. The programs write only below `target/runs/`, use no
network, and start no process but themselves. Nothing is deleted; `cargo clean` removes the builds.

## How an outcome is decided

A program **breaks** a statement when two things are observed:

1. the program runs and its assertions show the violation: two answers for equal arguments, an invariant that is
   false, a file written by a function without an effect;
2. the rules, applied to the compiled program, do not refuse it.

The second is what the probe is for. It is the compiler with a hook: it builds the instance graph, the effect sets,
`make`, `drop`, the boundary and the outcome classes as the pages define them, and answers one question per program
(the column *query*). It is not a draft of the reader. Where a page leaves a reading open, it takes this one:

- A function in the catalogue is charged with its entry, body or not, and what it calls in the standard library is not
  charged again. Anything else that has no body, or whose body does what only `unsafe` code can do, is `unknown`.
- The catalogue is as honest as the ten kinds allow. An entry is empty only if none of the ten describes what the
  function does; each says why.
- The standard collections are data, as page 0 says. What a type of the library holds is read from its fields, as the compiler
  takes them. Only where a list says what the value of such a type is, a rule goes on with what its type arguments bring into it,
  by themselves or as an associated type.
- A call through a pointer or a trait object is closed over the program at hand. That favours the design.
- Every function of a crate that has no type parameter is a root.
- `make` has the rows that page 3 lists and no others.

The compiled form is read before optimisation. The programs run in the development profile with overflow checks on.
