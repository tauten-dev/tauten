# Step 0 of 3.0: what was measured

Numbers and refusals only. What they mean for the design is decided elsewhere. Each row names the row of
[15-open-measurements](../../../docs/architecture/3.0/15-open-measurements.md) that it answers. The commit is `fc66c96` of this
repository unless a row says another. Times are of three runs, as lowest to highest, on a machine that did other work too: its load
is given beside them.

## A. The Lean route on the function that decides

What was run: `a-lean/`. The function is `verdict` of `spec/3.0/sketch/iface/src/design/verdict.rs`, with `meets`. Translator and prover
are the ones of the image `tauten-lean:v2.11.1`.

| What | Number |
|---|---|
| does the function translate as it is written | **no**: refused, exact words below |
| does it after a change | yes, when it is rewritten with `for` loops and 6 helper functions |
| lines of Rust: the function with `meets` as written, and after the change | 26, 48 |
| lines of Rust: the whole crate that is translated, as written and after | 200, 222 |
| lines of Lean that come out | 1,359 in two files |
| functions of the standard library that come out without a meaning, and types | 13, 1 |
| lines of Lean by hand for those (they are trusted, nothing checks them against the library) | 146 |
| time of the front end (with the build of the crate), and of the translator | 0.45 to 0.48 s, 9.7 to 10.3 s (load 13 to 16) |
| is the translated function shown equal to `Spec3.Judge.judge`, the one that `P06Verdict.lean` proves right | **yes**, without `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` |
| lines of proof by hand | **633** (583 without empty lines and comments); with the 146 trusted ones 779; with the check that the hypotheses can be met 808 |
| time to check the generated files and the proof | each of the 9 files 1.5 to 2.5 s |
| time spent on statement and proof, by the clock | 13 min of the 90 |
| do the sketch's own tests pass on the rewritten function | yes, 18 of 18 (`same.sh`) |

**Row "the definitions in Lean shown equal to the Rust" (#438).** Two thresholds stand there. The size, about 1,000 lines of proof:
633, **below it**. "The translator cannot read the crate": it **cannot** read the function as written, and can read the
rewritten one. This is one of the three functions that the row names; the other two were not tried.

What the theorem says (`proof/Equal.lean`, `verdict_is_the_judge`): for every plan, obligations, records and errors, the function returns,
its colour is the one of `judge`, and a green names the run and the tree of the plan. It has four hypotheses:

- the lengths of the four lists and one more add up to at most `usize::MAX`, for the list of reasons is a `Vec`;
- no record covers nothing (`Sampled` of 0, `Replayed` of no run). `Judge.Cov` has no such value;
- no obligation asks for such a coverage, for the same reason;
- each record is of this run. The Rust asks that in the function; in Lean `Run.admit` sees to it before.

Numbers stand for names, hashes and texts in `Judge`. The theorem holds for every numbering that gives different numbers to different
things, and `Names.lean` shows that there is one.

### What is refused, and what each change costs

Each step is the smallest change from a version that is known, translated by itself (`steps/`, output in `raw/`).

| Form | Translator's answer |
|---|---|
| the function as written | `Unimplemented` at the closure that returns an iterator; `Unimplemented: found an occurrence of a lifetime constraint relating a higher-ranked lifetime to a free lifetime` at a method used as a function (`.map(ValidRecord::record)`); `Internal error, please file an issue` at the library's `Iterator`, which ends the program |
| without the method path and that closure, adapters kept | the same `Internal error` at `Iterator`, which ends the program |
| `iter().cloned().map(..).collect()` | the same |
| `iter().filter(..).next()` | `Can't end abstraction 3 as it is set as non-endable` |
| `iter().all(..)` with a comparison of an enum in the closure | `Internal error, please file an issue` at the closure |
| `iter().any(..)` with a closure | translates, with one more function of the library without a meaning |
| a search as a loop inside the loop, with a flag | `Could not match the contexts` |
| a search as a loop that returns early, in a function of its own | translates |

So for the kernel's author: no `map`, `filter`, `collect`, `extend`, `all` or `next` on iterators; a loop for each; each search in a
function of its own. The types and `meets` did not change. The sketch's own derive, `Data`, was taken off the types; whether it
translates was not tried.

## B. The other engine on the same function

What was run: `b-verus/`, with Verus 0.2026.12.27.fb52791 (Rust 1.100.1), which was on the machine. Input: the crate of A that translates
(step `2-loops`), inside the macro of the verifier.

| What | Number |
|---|---|
| is the function accepted as written | **no**, exact words below |
| is the rewritten function of A accepted | yes, when `BTreeSet::is_subset` and `is_superset` are given a meaning |
| is the same property shown | **yes**: 140 verified, 0 errors |
| lines added or changed for statement and proof, in all | **230** (217 without empty lines and comments); none of them changes what runs |
| of these, taken on trust | 24 lines: 5 axioms and the meaning of 2 functions of the library |
| time of a run | 2.9 to 3.1 s by the verifier's count, 3.5 to 5.0 s with the start of the container (load 8 to 9) |
| time spent, by the clock | 12 min |
| wrong copies of the function that are refused (`controls.sh`) | 8 of 8 |

**Row "the engines for all inputs" (#378), its fourth measurement "the laws of the verdict kernel in both engines".** Done for one
function: 230 lines here, 633 and 146 trusted in A. The row states no number. Its other three measurements were not run.

The statement is that of A with these differences: it is written over the types of the Rust and not over numbers, so no numbering is
needed; that it says the same as `Spec3.Judge.judge` was seen by reading and is not checked by a machine; there is no hypothesis about lengths, for the library
of the verifier lets a `Vec` grow without end; that each record is of the run is in the answer and not a hypothesis. `unchecked`, a function beside the one asked about, was left out of the check.

| Form | Verifier's answer |
|---|---|
| `is_subset`, `is_superset` of a `BTreeSet` | `is not supported (note: you may be able to add a Verus specification to this function with assume_specification)` |
| `.map(Reason::Error)` | `Verus does not currently support using a datatype constructor as a function value` |
| `.cloned()` | `core::iter::adapters::cloned::Cloned is not supported` |
| `Vec::extend` | `alloc::vec::impl&%21::extend is not supported` |

The list ends where the verifier stopped: what it says of the other adapters once these are gone was not tried.

## What did not work

- A: the function as written does not translate, nor do five of the six forms between it and the one that does.
- A: the library of Lean in the image can be read by its root user only. The proof is checked as root of the container.
- B: the function as written is not accepted.
- B: a first set of trusted lines proved `false`: it claimed an order for a derived `Ord` that the verifier takes to have none. The run was
  green with it, "0 errors". Only a control that asks for `false` showed it. The order is now proved and the control is in `controls.sh`.
- B: the verifier itself ended twice with `panicked at vir/src/recursion.rs:707:66: no entry found for key`, at a `reveal` of a
  definition that is not hidden.

## What was not measured, and why

- A: the other functions that decide (`validate`, `Run::admit`, the comparison with the base). Only the one was asked for.
- B: the verifier on the function as written, past the four forms above.
- A: whether the 146 lines of models agree with the standard library. Nothing in the image compares them.
