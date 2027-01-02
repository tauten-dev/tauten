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
| time of a run | 3.3 to 4.3 s by the verifier's count, 4.1 to 5.0 s with the start of the container (load 9 to 10) |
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

## C. Can kernels be written in the fragment?

What was run: `c-fragment/`. The rules and the lists are those of `spec/3.0/attacks` and `spec/3.0/fragment` at `fc66c96`, unchanged. The
patch to the probe (`probe.patch`) makes it ask about every function of a crate, keep every reason, and not end the compiler at a
constant that a trait only declares. Each function is asked about by itself, with everything below it. The adopter is `gripsack`, its
crate `crates/gripsack-kernel` at `bdd7cb3f`, 9,057 lines.

"Refused" is: the body holds something that no list allows, or something that it calls does, or its signature is not of kernel shape.

| Kernel | Functions | Refused | of those by hand | refused: own body / only below / only signature |
|---|---|---|---|---|
| adopter, as it is written (`no_std`) | 558 | 396 | 392 of 542 | 256 / 51 / 85 |
| adopter, the same built with `std` | 558 | 115 | 111 of 542 | 63 / 26 / 22 |
| the same without the files `convenience*` | 404 | 36 | 32 of 388 | 12 / 20 / 0 |
| sketch batch, `kernel.rs`, `types.rs`, `decide.rs` | 92 | 38 | 11 of 39 | 3 / 8 / 0 |
| sketch interactive, `kernel.rs` | 39 | 15 | 3 of 18 | 1 / 2 / 0 |
| sketch publish, `kernel.rs` | 28 | 12 | 1 of 2 | 1 / 0 / 0 |
| the sketch's `cargo-tauten`, `kernel.rs` | 98 | 76 | 49 of 59 | 24 / 15 / 10 |
| the sketch's `cargo-tauten`, whole crate | 655 | 517 | 177 of 229 | 104 / 61 / 12 |

The rest of the functions is written by a derive of the compiler, or, 238 in `cargo-tauten`, by another macro; all 238 are refused. The files `convenience*`
hold the `Clone`, `PartialEq` and `Debug` that the adopter writes itself, so that the translator does not see a derive: 154 functions.

**The two first rows are the same code.** The lists name functions as `std::vec::Vec::push`. In a crate with `#![no_std]` the compiler
prints `alloc::vec::Vec::push`, and no list has a line for that. 281 of the 396 refusals go when the one line `#![no_std]` goes.

Which list refuses, for functions written by hand (a function can be refused by several; number of functions):

| | library functions | types of locals | constructs | a call that stays open | signature |
|---|---|---|---|---|---|
| adopter, `no_std` | 250 | 44 | 40 | 0 | 363 a type that is not listed, 4 open parameter |
| adopter, `std` | 53 | 48 | 42 | 0 | 54 and 4 |
| adopter, `std`, without `convenience*` | 10 | 4 | 2 | 0 | 0 |
| sketch batch | 0 | 3 | 2 | 3 | 3 open parameter |
| sketch interactive | 1 | 0 | 0 | 0 | 0 |
| sketch publish | 1 | 0 | 0 | 0 | 0 |
| `cargo-tauten`, `kernel.rs` | 16 | 4 | 15 | 5 | 28 open parameter |
| `cargo-tauten`, whole crate | 91 | 13 | 21 | 6 | 33 open parameter, 21 not listed, 2 function pointer |

Functions of the standard library that are called, by these functions or below them: on the list / not on it. None is refused by name.

| | collections | strings, formatting | arithmetic | iterators | other | all |
|---|---|---|---|---|---|---|
| adopter, `no_std` | 3 / 13 | 4 / 13 | 1 / 0 | 1 / 3 | 0 / 14 | 9 / 43 |
| adopter, `std` | 13 / 3 | 8 / 9 | 1 / 0 | 3 / 1 | 9 / 5 | 34 / 18 |
| adopter, `std`, without `convenience*` | 9 / 2 | 1 / 1 | 1 / 0 | 0 / 0 | 5 / 0 | 16 / 3 |
| sketch batch | 12 / 3 | 27 / 2 | 5 / 3 | 16 / 0 | 17 / 4 | 77 / 12 |
| sketch interactive | 8 / 2 | 21 / 2 | 4 / 3 | 10 / 0 | 14 / 3 | 57 / 10 |
| sketch publish | 3 / 1 | 4 / 2 | 0 / 1 | 0 / 0 | 4 / 4 | 11 / 8 |
| `cargo-tauten`, `kernel.rs` | 24 / 27 | 32 / 13 | 7 / 9 | 29 / 19 | 40 / 24 | 132 / 92 |

The most frequent refusals in the adopter's kernel, in functions written by hand, each with a line of its code:

| | as written | with `std` | What is refused | A line |
|---|---|---|---|---|
| 1 | 182 | 0 | `<Vec as Deref>::deref` | `if blocks.len() != 1 \|\| !ordered(&blocks, out.len()) {` |
| 2 | 82 | 0 | `Vec::push` | `out.push(b' ');` |
| 3 | 69 | 0 | `Vec::new` | `let mut out: Vec<u8> = Vec::new();` |
| 4 | 63 | 0 | `Formatter::write_str` | `f.write_str(match self {` |
| 5 | 54 | 54 | a local of the type `dyn Debug` | `.field("kind", &self.kind)` |
| 6 | 54 | 54 | `CastKind::Unsize` | `.field("key", &self.key)` |
| 7 | 51 | 51 | `DebugStruct::field` | `.field("digest", &self.digest)` |
| 8 | 41 | 0 | `core::cmp::impls::eq` | `(DueReason::Changed(a), DueReason::Changed(b)) => a == b,` |
| 9 | 37 | 0 | `Vec::len` | `while i < normalized.len() {` |
| 10 | 36 | 0 | `Formatter::write_fmt`, `Arguments::new` | `DueReason::Changed(diffs) => write!(f, "Changed({diffs:?})"),` |

With `std` the next are: `Vec::extend_from_slice` 24 (`out.extend_from_slice(&style.prefix);`), `mem::discriminant` 24
(`Mode => |a, b| core::mem::discriminant(a) == core::mem::discriminant(b),`), a closure as a function pointer 20 and the call of it 20
(`let same: fn(&Self, &Self) -> bool = $same;`), `core::slice::index::index` 9 and a local of the type `RangeFrom<usize>` 4
(`same_bytes(&list[start..], token)`). Without `convenience*` all that is left is `extend_from_slice`, `index`, `RangeFrom` and, 6 times in 2 functions, the
compiler's own check of a null reference.

In `cargo-tauten` the most frequent are that check (30, in 15 functions of `kernel.rs`) with its raw pointer (35, in 2), and `Option::as_ref` (9, in 7).

**Row "the kernels inside the fragment" (#445).** The position is that a kernel can be written with listed functions only. No kernel measured here is. Between
the adopter's deciding files and that stand 3 library functions, one type and one construct when they are built with `std`, and 15 library
functions and the types in the signatures when they are not. **Row "honest programs that a rule
refuses" (row 20).** The refusals with their reasons are above; which of them are of code that is right was not judged. Neither row states a number.

## D. The budget of the first tier

What was run: `d-tier/`. The reader is the probe with the patch of C, so it asks about every function of the crate by itself. It was built
both ways, since it runs inside the compiler. An edit is one new function at the end of one file. Seconds, lowest to highest of three runs. Load 9 to 11.

| | adopter's kernel (558 functions): from nothing | after an edit | `cargo-tauten` of the sketch (655) with the 5 crates below it: from nothing | after an edit |
|---|---|---|---|---|
| `cargo check` alone | 0.24 to 0.25 | 0.24 to 0.25 | 3.7 to 4.1 | 1.04 to 1.12 |
| with the reader, `release` | 0.46 to 0.55 | 0.40 to 0.40 | 7.4 to 8.5 | 4.3 to 4.6 |
| with the reader, `dev` | 0.88 to 0.88 | 0.81 to 1.03 | 12.5 to 15.0 | 9.9 to 12.4 |

**Row "what each tier takes" (#458), 10 s for the first tier; row "the reader with instances".** The adopter's crate is below 10 s in every
run. The largest example is below it in every run with the reader built for release (1.5 to 2.6 s left from nothing),
and above it in five of six runs with the reader built for development (9.9 to 15.0 s). The second row asks for the three largest adopters; one crate of one adopter was timed.

## E. Two counts on the adopter's kernel

What was run: `e-counts/`, on the crate of C built with `std`. The first count uses the walk of the rule `NV`, with one change: it notes a number too, of which the
rule says nothing.

| #451: the answer is, or holds | is it, of 388 | holds one, of 388 | is it, of all 542 | holds one, of all 542 |
|---|---|---|---|---|
| a number | 22 | 130 | 22 | 152 |
| a collection | 59 | 141 | 61 | 165 |
| a type inside itself | 0 | 4 | 0 | 4 |
| any of these, and no position at all where the rule asks for an outcome | | 92 | | 103 |

388 are the functions written by hand without `convenience*`. What is inside a collection is not looked at. Of the 388, 188 can be called from outside the crate: 10 answer
with a number, 32 with a collection.

**Row "answers that hide a decision" (#451).** The position taken, if they are few, is to refuse them. The row states no number for "few"; the count is 81 of 388 that answer with one, and 92
of 388 that hold one and show the rule no outcome.

| #447 | Number |
|---|---|
| positions where a value comes in, by rule B with the crate taken as published | 591 |
| of these with a bare value | **450** |
| the most frequent: `[u8; 32]`, `u16`, `usize`, `u32`, `[u8]`, `u64` | 53, 53, 34, 33, 28, 21 |

**Row "values with nothing to state" (#447).** The three examples have 1 of 8. The two counts are not of the same thing: this crate has no command, event or answer in
the sense of 3.0, so all 591 positions are in signatures of functions that another crate can call. The row states no number.

## What did not work

- A: the function as written does not translate, nor do five of the six forms between it and the one that does.
- A: the library of Lean in the image can be read by its root user only. The proof is checked as root of the container.
- B: the function as written is not accepted.
- B: a first set of trusted lines proved `false`: it claimed an order for a derived `Ord` that the verifier takes to have none. The run was
  green with it, "0 errors". Only a control that asks for `false` showed it. The order is now proved and the control is in `controls.sh`.
- B: the verifier itself ended twice with `panicked at vir/src/recursion.rs:707:66: no entry found for key`, at a `reveal` of a
  definition that is not hidden.
- C: in the first run the sketch's `interactive` ended the compiler: `does not have a "mir_for_ctfe"`, at a constant that a trait declares and a type
  parameter fills. The patch answers "no body" there. `tauten-iface` ends it in another way (`can't type-check body`) and was left out: it is the library and no kernel.

## What was not measured, and why

- A: the other functions that decide (`validate`, `Run::admit`, the comparison with the base). Only the one was asked for.
- B: the verifier on the function as written, past the four forms above.
- A: whether the 146 lines of models agree with the standard library. Nothing in the image compares them.
- C: the other adopters, and whether what is refused is right.
- C, E: with the crate as written the lists do not know the paths, so E was counted on the copy built with `std`.
- D: a run with nothing else on the machine, and a reader that asks only about what a kernel reaches.
- D, E: the three largest adopters; one was asked for.
