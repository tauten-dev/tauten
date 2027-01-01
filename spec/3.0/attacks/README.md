# Attacks on the 3.0 theorems that are about Rust

Programs that compile, run, and break a statement of the 3.0 design about what Rust code can do, or try to and fail.
The design is a draft (`docs/architecture/3.0.md` and `docs/wiki/3.0/`). Nothing here changes it.

**What this is for.** These programs become entry tests of the reader: it has to refuse every program that is
marked `BREAKS` today, and it must keep refusing those marked `caught`. The five that show the design refusing
correct code are tests in the other direction. Until the reader exists, the corpus is the evidence for how the
theorems have to change.

| File | Holds |
|---|---|
| [`FINDINGS.md`](FINDINGS.md) | per statement, what breaks it, how ordinary the code is, and the smallest hypothesis that would exclude it |
| [`COVERAGE.md`](COVERAGE.md) | every construct of the compiled form and a walk through the language: is there a fact, does a rule read it |
| [`attacks.d/`](attacks.d) | one table per family, one line per attack, with its outcome and the rules' answer under the old and the new rules |
| `corpus/<id>/` | one crate per attack. The head of `main.rs` says what it targets, what it shows and why the facts miss it |
| `refused/<id>.rs` | attacks that the compiler itself rejects |
| `accounts/<id>.txt` | the rules' answer and the compiled form of the functions concerned, as the compiler prints it |
| `probe/` | the instrument that writes the accounts; one module per family of rules in `probe/src/rules/` |
| `catalog.tsv` | the catalogue entries that the accounts rest on, each with its reason |
| `stand-ins/`, `deps/` | the design's constructs written by hand, and dependencies that an attack needs |
| `wrapper/` | the measurement of how Cargo applies a compiler wrapper |

## Running it

```sh
./run.sh                                # under the old and the new rules, with the toolchain of the repository's rust-toolchain.toml
ATTACKS_IMAGE=<image> ./run.sh          # in a container that has the toolchain, without a network
```

`--rules old` or `--rules new` runs one of the two. The **old** rules are those of the pages at commit `7f12dd5`. Their
column is frozen: a program that broke a statement stays as a control. The **new** rules start as the old ones and
change with the pages. Besides the four outcomes of the old column, the new one may say `passes` (correct code that the
rules now accept), `outside` (the statement no longer speaks about it) or `unknown` (the rules decline to answer).

It prints `BREAKS <id>` or `failed <id>` for each attack. It exits non-zero only if an outcome differs from the
recorded one, if the compiler has a construct that `COVERAGE.md` does not list, or if Cargo applies its wrappers
differently. `--bless` records the accounts of this run. The attacks write only below `target/runs/`, use no
network, and start no process but themselves. Nothing is deleted; `cargo clean` removes the builds.

## How an outcome is decided

An attack **breaks** a statement when two things are observed:

1. the program runs and its assertions show the violation: two answers for equal arguments, an invariant that is
   false, a file written by a function without an effect;
2. the rules, applied to the compiled program, do not refuse it.

The second is what the probe is for. It is the compiler with a hook: it builds the instance graph, the effect sets,
`make`, `drop`, the boundary and the outcome classes as the pages define them, and answers one question per attack
(the column *query*). It is not a draft of the reader. Where a page leaves a reading open, it takes this one:

- A function in the catalogue is charged with its entry, body or not, and what it calls in the standard library is not
  charged again. Anything else that has no body, or whose body does what only `unsafe` code can do, is `unknown`.
- The catalogue is as honest as the ten kinds allow. An entry is empty only if none of the ten describes what the
  function does; each says why.
- The standard collections are data, as page 0 says, and `part` continues with their type arguments.
- A call through a pointer or a trait object is closed over the program at hand. That favours the design.
- Every function of a crate that has no type parameter is a root.
- `make` has the rows that page 3 lists and no others.

The compiled form is read before optimisation. The programs run in the development profile with overflow checks on.
