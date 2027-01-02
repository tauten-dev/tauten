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

## C2: walking the library's bodies

What was run: `c2-bodies/`, on the kernels of C, in its image (`1.100.0-nightly`, 2026-09-16), the adopter at `bdd7cb3f`. The probe is the one of C with
a second patch (`c2-bodies/probe.patch`); no list is changed. A function of the library is no longer a closed box. It is read by the rules for
constructs, types of locals and open calls, as the product's code is, and the walk ends at a **primitive**:

- it has no body, or is an intrinsic;
- it is an `unsafe fn`, or its body calls one, reads through a raw pointer, or holds a `transmute`, a union, an `unsafe` intrinsic or assembly.

`entries.tsv` is asked about primitives only. Below one the walk goes on as before, only to find code of the product. What the library runs at the end of a value
is walked too. A closure of the library counts with the function that it is written in. The probe before this patch gives the numbers of C again, for every kernel.
"Listed": a primitive is allowed if `entries.tsv` has its line. "Every": all primitives are allowed, those too that the list refuses by name. All counts are in
`c2-bodies/raw/counts.txt`.

**1. Is the body there?** Of 946 functions of the library that these kernels reach, by definition, directly or below: **832 have a body, 114 have none**.

| Why there is none | functions |
|---|---|
| not generic and not inline, so the library is shipped without it | 74 |
| an intrinsic | 32 |
| foreign | 5 |
| a method of a trait object | 2 |
| a static | 1 |

The ten of these that most functions of the kernels reach: `panicking::panic_nounwind_fmt` 462, `intrinsics::ctpop` 434, `alloc::__rust_dealloc` 376,
`panicking::panic_fmt` 347, `alloc::__rust_alloc`, `__rust_alloc_zeroed` and `__rust_no_alloc_shim_is_unstable_v2` 284 each, `intrinsics::cold_path` 277,
`raw_vec::handle_error` 275, `panicking::panic_nounwind` 271. Most lie below a primitive, where the walk does not need them.

**2. Refused, before and after**

| Kernel | functions | before (C) | after, listed | after, every | nothing of the library counted | primitives | deepest |
|---|---|---|---|---|---|---|---|
| adopter, as it is written (`no_std`) | 558 | 396 | 398 | 388 | 388 | 57 | 5 |
| adopter, built with `std` | 558 | 115 | 231 | 109 | 109 | 57 | 5 |
| the same without the files `convenience*` | 404 | 36 | 144 | 31 | 31 | 18 | 4 |
| sketch batch, kernel | 92 | 38 | 55 | 34 | 28 | 91 | 8 |
| sketch interactive, kernel | 39 | 15 | 25 | 13 | 10 | 68 | 12 |
| sketch publish, kernel | 28 | 12 | 13 | 10 | 10 | 20 | 5 |
| the sketch's `cargo-tauten`, `kernel.rs` | 98 | 76 | 84 | 68 | 63 | 194 | 14 |
| the sketch's `cargo-tauten`, whole crate | 655 | 517 | 551 | 468 | 429 | 273 | 14 |

The fifth column is the upper bound of way 2. The sixth counts only what is in the product's own code and signatures, so no treatment of the library goes below it.

With the list as it is, more is refused than before. The list has lines for the functions that authors call, and the walk asks about those below: `Vec::push` is
listed and is walked to `Vec::push_mut`, which is not. In the adopter's kernel built with `std`, 131 functions reach `<Vec as Drop>::drop` and
`<RawVec as Drop>::drop`, and 89 reach `push_mut`. The rules of today ask nothing about the drop code of the library. Not walked either, the numbers under "listed"
are 398, 202, 120, 49, 21, 10, 81 and 545; those under "every" do not change.

Of the 550 functions that the walk itself reaches, 237 lie one body deep, 118 two, 58 three, 137 deeper. **Limits:** 3 functions of the whole crate `cargo-tauten` are
refused for type arguments that grow past the limit, the same number of reasons as before; none elsewhere. The largest walk has 8,013 instances of the 20,000 allowed. The probe has no limit
of depth.

Seconds for the whole `cargo check` from nothing, three runs each, lowest to highest, load 12 to 20 (D had 9 to 11):

| | adopter (558) | `cargo-tauten` (655) and the crates below it |
|---|---|---|
| D, `release` | 0.46 to 0.55 | 7.4 to 8.5 |
| the probe of C again, `release` | 0.43 to 0.58 | 7.8 to 8.5 |
| the bodies walked, `release` | 0.60 to 0.62 | 8.6 to 10.6 |
| the probe of C again, `dev` | 1.11 to 1.44 | 17.3 to 18.7 |
| the bodies walked, `dev` | 1.15 to 1.39 | 22.3 to 24.4 |

**3. The table.** Over all kernels, without the rest of the crate `cargo-tauten`:

| | lines, by printed path | by definition | paths already in `entries.tsv` | paths to add |
|---|---|---|---|---|
| way 1: the functions of the library that the product's code calls | 257 | 287 | 150 | 107 |
| way 2: the primitives | **208** | 225 | 65 | **143** |
| way 2, the drops of the library not walked | 198 | 215 | 65 | 133 |

For `kernel.rs` of `cargo-tauten` alone: 224 paths, 92 to add, against 182, 123 to add. 100 of the 225 primitives are called by the product's code itself. 187 of the 287
functions that it calls are walked through and would need no line.

| Group | primitives | on the list |
|---|---|---|
| slices, strings and arrays | 73 | 26 |
| formatting | 55 | 11 |
| allocation, `Vec` and `Box` | 35 | 15 |
| hashing and maps (all but 4 are of ordered maps) | 22 | 4 |
| arithmetic | 12 | 4 |
| other (iterators, `?`, a table of white space) | 10 | 4 |
| comparison | 7 | 1 |
| panicking machinery | 6 | 1 |
| pointers and addresses (3 intrinsics) | 3 | 0 |
| I/O and the system (two drops) | 2 | 0 |

The groups are made by patterns over names. The ten most reached, with the functions of the kernels that reach them: `<RawVec as Drop>::drop` and `<Vec as Drop>::drop` 349 each, `<Vec as Deref>::deref` 303,
`Vec::new` 201, `Vec::push_mut` 197, `Formatter::write_str` 143, `Vec::len` 100, `<Vec as Index>::index` 89, `Arguments::new` 86, the `eq` of two `Vec` 65.

Why a function is a primitive:

| | primitives |
|---|---|
| its own code is `unsafe` | 78 |
| only code that the compiler inlined into it is | 84 |
| it has no body | 58 |
| only an assumption about a variant, which the compiler adds, as in the `from_residual` of `?` | 5 |

**The library is shipped optimised**, so small functions are gone into their callers, and the callers become primitives. The 84 got theirs from 53 functions, above all
`str::as_bytes`, `NonNull::as_ptr`, `Vec::as_ptr` and `Vec::as_slice`; 35 of the 53 are not among the primitives themselves. 3 of the 84 are primitives
only because of the text of a panic.

**4. What is refused inside the library.** 52 places (a body and a construct), and 138 functions of the kernels have at least one below them.

| Construct | bodies | functions of the kernels that it blocks |
|---|---|---|
| a local that is a trait object | 9 | 74 |
| a call without a known target | 2 | 53 |
| no body (the method of a trait object) | 2 | 50 |
| a local of the type `RangeFrom`, which `types.tsv` refuses | 2 | 39 |
| a call that no type argument settles | 7 | 36 |
| a local with an open type parameter | 9 | 31 |
| `CastKind::Unsize` | 10 | 28 |
| `BinOp::Mul` without an overflow check | 2 | 22 |
| `BinOp::Sub`, the same | 6 | 18 |
| an overflow check that may be another crate's | 2 | 4 |
| the drop code of an open type | 1 | 1 |

The five bodies that block most: `Formatter::write_fmt` 46, `fmt::Write::write_str` 46, `slice::index::index` 39, `hash::impls::hash` 26, `Result::expect` 22. Only 2
functions have a refusal of this kind and no other cause besides primitives, both for `BinOp::Mul`.

**5. What stays refused and is no function of the library.** Functions, in brackets those written by hand. A cause counts in the function itself or in code of the product below it, so these are
more than in C, which counts the function itself.

| | adopter, `std` | sketch batch | interactive | publish | `cargo-tauten`, `kernel.rs` | whole crate |
|---|---|---|---|---|---|---|
| open type parameter in the signature | 4 (4) | 15 (3) | 5 (0) | 4 (0) | 43 (28) | 261 (33) |
| a local that is a raw pointer | 0 | 0 | 0 | 0 | 10 (10) | 10 (10) |
| the compiler's check of a null reference | 3 (3) | 0 | 0 | 0 | 22 (22) | 36 (36) |
| a `transmute` | 0 | 0 | 0 | 0 | 10 (10) | 10 (10) |
| written by a macro that is no derive | 0 | 0 | 0 | 0 | 0 | 238 of 238 |

Every raw pointer there is a `*const Work`, and the state of that kernel is a `Box<Work>`; the functions with a `transmute` are the same 10.
Of its 59 functions written by hand, 45 stay refused with every primitive allowed.

The compiled form of `b.number`, where `b` is a `&Box<Held>` and the build has debug assertions (`field_of_a_box` in `c2-bodies/control`):

```
_2 = no_retag copy (*_1);
_3 = copy (_2.0: std::ptr::Unique<Held>) as *const Held (BoxDerefTransmute);
_4 = copy _3 as *const () (PtrToPtr);
_5 = copy _4 as usize (Transmute);
_6 = Sub(const <Held as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);
_7 = BitAnd(copy _5, copy _6);
_8 = Eq(copy _7, const 0_usize);
assert(copy _8, "misaligned pointer dereference: ...") -> [success: bb1, unwind unreachable];
   (bb1: the same for the address 0, and "null pointer dereference occurred")
_0 = copy ((*_3).0: u32);
```

The rules of today accept this one. `&b.number` has the same form, but its last check is `assert(copy _14, "null reference produced")`, and that is refused, before and after.

**6. The control** (`c2-bodies/control`)

| Program | before | listed | every |
|---|---|---|---|
| the number that orders a hash map: `RandomState::new().hash_one(x)` | refused | **refused**, at `RandomState::new > LocalKey::with > LocalKey::try_with` | refused, but for a plain `BinOp::Add` in the hash function |
| where a value lies: `all.subslice_range(part).is_some()` | refused | **refused**, at `subslice_range` | **accepted** |
| `ptr::eq`, and a `HashSet` in between | refused | refused, also by the product's own locals | refused |
| `Reverse(Reverse(a)) < Reverse(Reverse(b))`; `Option::filter`, `or`, `is_some_and` | refused | **accepted** | accepted |
| `Option<Option<u32>> ==` | accepted | accepted | accepted |
| `cmp::max(a, b)`, over `Ord::max` | refused | refused: the intrinsic `integer_max` has no line | accepted |

So with the list as it is the first program is refused and the place is named, and the second kind is accepted. **With every primitive allowed, a program that reads an address is accepted**, and so are
`Vec::capacity`, `VecDeque::as_slices` and `{:p}`, which `entries.tsv` refuses by name: the last columns of 2 are a bound and no mode to run in.

**What the walk does not see.** The random keys come from `hashmap_random_keys`, and no refusal names it. It hangs on a constant of the library
(`RandomState::new::KEYS`), and the constants of the library are not walked, before or now. A line that allows `try_with` and the other primitives on the way would leave only the
`BinOp::Add` to refuse the program. With the constants walked too (`C2_CONSTS=walked`), `KEYS` is a primitive that is refused, and `hashmap_random_keys` lies unnamed below it. "Every" then goes to 388, 109, 31, 35,
18, 10, 74 and 508, and with the list as it is the field of a `Box` is refused.

### What did not work

- The first count of way 1 took 117 paths as listed and not 150: it compared `core::` with `std::`. Corrected before anything was written here.
- `subslice_range` was meant as a walk through three wrappers. The compiler has inlined them, so it ends after one.
- `cmp::max` was meant as a program to accept. It is refused, as above.

### What was not measured

- The library without its optimisations. How many primitives the 84 would become is not known; the 35 functions are where the walk would go next, and not where it would end.
- Whether a line for each primitive could be written and would be true. A line such as `try_with` speaks of a function that runs what it is given.
- Way 1 by runs; its number is the functions that are called, and not those that an engine accepts.
- The check after an edit, and a run with nothing else on the machine.
- Other adopters, another toolchain, and what the shipped bodies of another target hold.

## A2 and B2: the form without sets and text

What was run: `a2-lean/` (`run.sh` has the order) and `b2-verus/`, with the same translator, prover and verifier as in A and B. It is the form that
[#532](https://github.com/tauten-dev/tauten/issues/532) named and A did not try. The Rust is one file, `a2-lean/crate/src/verdict.rs`, and both engines read it.

**Against the limits of #532**

| Limit | A, B | A2, B2 |
|---|---|---|
| 1: the translator with `-abort-on-error` ends with status 0 | not run so; run now, **0** (`a2-lean/raw/first-form.txt`) | **0** |
| 1: axioms in the translation, none | 13 functions and 1 type | **0** |
| 1: axioms under the equality | `propext`, `Classical.choice`, `Quot.sound` | the same three |
| 1: lines by hand for the equality, without empty lines and comments, at most about 1,000 | 583, and 118 trusted | **660**, and 0 trusted |
| 2: under the verifier in 60 s, with no trusted item beyond the verifier itself | 3.3 to 4.3 s, 24 trusted lines | 9.4 to 15.6 s by the verifier's count, **0** trusted lines |
| the control: a wrong judge of the row `verdict-wrong` is translated, and its equality refuted | not run | **translated, and refuted by a proof** |

"Trusted" counts what was written by hand here. Both engines still bring a library of their own that says what the standard library does. In the translation of `verdict` these
are the `Vec` (`new`, `push`, `is_empty`, `deref`, `==`), the iterator over a slice, `==` of arrays and of `u8` and `u64`, the default `!=`, and `clone` of `u32`. Nothing here checks them against the library.

### 1. Where the 13 functions and the type came from

From `a-lean/proof/Translated/FunsExternal.lean` and `TypesExternal.lean`. **Six of `BTreeSet` (five functions and the type), five of `String`, three of neither.**

| Without a meaning in A | From | Brought in by |
|---|---|---|
| the type `BTreeSet` | `BTreeSet` | `Replayed`, `assumes`, `bases` |
| `BTreeSet == BTreeSet` | `BTreeSet` | the derived `==` of `Coverage`, `Evidence`, `Minimum` |
| `BTreeSet::contains` | `BTreeSet` | `bases.contains(base)` in `meets` |
| `BTreeSet::is_subset` | `BTreeSet` | `assumes.is_subset(allowed)` in `meets` |
| `BTreeSet::is_superset` | `BTreeSet` | `runs.is_superset(wanted)` in `includes` |
| `BTreeSet::is_empty` | `BTreeSet` | `runs.is_empty()` in `is_empty` |
| `String == String` | `String` | the derived `==` of `ClaimId` |
| `String::clone` | `String` | the copies of `ClaimId` and `RunError` in a reason |
| `String::cmp`, `partial_cmp`, and a function of its `Eq` | `String`, 3 functions | `BTreeSet<String>` asks for `Ord` |
| `<[T; N]>::cmp` | neither: the order of arrays | the derived `Ord` of `Hash256`, which `BTreeSet<Hash256>` asks for |
| `(U, T) == (U, T)` | neither: the equality of pairs | `(generator, seed) == (g, s)` in `includes` |
| `into_iter` of a `&Vec` | neither | `for p in &plan.jobs` |

### 2. The second form

A text is its hash (`Name`), a set of hashes is a `Hashes`, a list that rises strictly, and `bases` is a `Vec<Base>`. Loops and helpers are those of A. Against A, `verdict` itself has one line more.

| What | Number |
|---|---|
| status of the translator | 0 |
| library functions and types without a meaning | **0** |
| lines of Rust: `verdict` with its helpers and `meets`, as the sketch writes it, in A, here | 26, 48, 53 |
| lines of Rust: the whole crate, as the sketch writes it, in A, here (with loops for `validate` and `unchecked` too) | 200, 222, 264 |
| lines of Lean out, for `verdict` and what it calls | 1,286 in two files (A: 1,359) |
| time, for the whole file below: front end, translator, each file of the proof | 0.5 s, 13.3 to 14.9 s, 2.0 to 4.2 s (load 14 to 16) |
| the sketch's own tests of `verdict.rs`, with their texts and sets made into the new types | 8 of 8 (`same.sh`) |

Each change, tried alone (`tries/`):

| Form | Left without a meaning |
|---|---|
| sets and texts gone, nothing else | 2: `==` of pairs, `into_iter` of a `&Vec` |
| and the pair compared by its parts | 1: `into_iter` of a `&Vec` |
| and `for p in plan.jobs.as_slice()` | 1: `Vec::as_slice` |
| and `for p in plan.jobs.iter()` | **0** |
| and `let jobs: &[Planned] = &plan.jobs; for p in jobs` | **0**; this one is kept |
| `checked` with the derived order, `a >= b` on hashes | 1 more: `<[T; N]>::cmp` |
| `checked` with `sort_unstable` and `dedup` | 3 more: those two, and `<[T; N]>::cmp` |

`within` and `holds` look through the whole list for each member, where the set walked both once. Nothing was measured of its speed.

### 3. The equality, and what was added to it

Accepted by Lean's kernel, all with the three standard axioms; no `sorry`, `axiom`, `native_decide`, `unsafe` or `opaque` by hand. 0 lines of models. Each part has its own lines:

| Part | What it says | lines | without empty lines and comments |
|---|---|---|---|
| the colour (`verdict_is_the_judge`) | for all records: green exactly when each record is of the run **and** `Spec3.Judge.judge` says green, else red; a green names the run and the tree | 727 | 660 |
| of these, what is stated, for this part and the next | `Statement.lean` | 141 | 113 |
| the reasons (`verdict_says_why`) | a red has one, and the reasons are **exactly** those that are true of the inputs | 75 | 70 |
| `checked` (`checked_is_sorted`) | gives a set for exactly the lists that rise strictly | 92 | 87 |
| `validate` (`validate_lets_through`, `for_valid_records`) | see below | 63 | 57 |
| the conditions can be met, and a green and a red are reached through the translated body | `Names`, `Example`, `Reach` | 89 | 81 |
| all | | **1,046** | **955** |

The stop rule was 1,000 lines. The equality is below it in either count. All five parts together are below it without empty lines and comments, and above it with them. The clock: the colour about 4 min after the first line of
Lean, with the files of A to start from; all of it, with the wrong copies, about 18 min of the 150.

**Hypotheses.** The colour has four, as in A, but not the same four: "each record is of this run" is gone, and "sorted" is new. The reasons have only the first.

| Hypothesis | Needed for | Who can discharge it |
|---|---|---|
| the lengths of the four lists and one more are at most `usize::MAX` | the list of reasons is a `Vec` | the caller. In Rust a list of such values is far shorter; that is not shown |
| no record covers nothing | `Judge.Cov` has no such value | **`validate`**: shown, `validate_lets_through` |
| the sets in the records rise strictly | two records are compared as lists, and in `Judge` as sets | **a type**: `Hashes` has a private field, and only `checked` makes one. `checked` translates, and is shown to give exactly the lists that rise. That every `Hashes` came from it is privacy in Rust; Lean sees a plain `Vec`, so there it stays a hypothesis |
| no obligation asks for a coverage of nothing | as the second | the caller. In the sketch `Policy::read` refuses `samples = 0`; nothing in `verdict.rs` does |

The sets of the obligations, and the bases, need not be sorted: they are only searched. `validate_lets_through` says that what `validate` lets through is the record that was found, is of the run, and covers something. So
`for_valid_records` has for such records the equality with `judge` alone, with the first, third and fourth hypothesis left. That `validate` equals `Run.valid` was not tried.

The reasons are said over the types of the Rust (`Says` in `Statement.lean`). That `NotShown` there means the `meets` of `Judge` is a lemma of the first part, and needs its hypotheses. Two records are a conflict when they
differ as lists. And that one hash stands for one text is assumed by the form itself, in both engines: no statement here mentions a text.

### The whole file, the derive, and the two other functions that decide

Translator only, always with `-abort-on-error`, but for `validate` and `checked`, above.

| What | Status | Without a meaning |
|---|---|---|
| the whole file: `verdict`, `validate`, `unchecked`, `lasting`, with every derive | 0 | 14, none of them called by a function that was written: 11 for the derived `Debug` and `Hash`, and 3 for the derived `==` of `Build::env`, a list of pairs with an `Option` |
| the same, with `Debug`, `Hash`, and the equality of `Build`, `Header` and `Plan` left out by name (`without.txt`). **The proofs are about this one** | 0 | **0**; 3,078 lines |
| the sketch's own derive, `Data`, on the 25 types that have it, with the sketch's implementations for the types of the library | 0 | 5 more: `Iterator::map`, `next` of it, `Option::as_ref`, `!=` of `bool`, a function of the `Eq` of `Option` |
| the same, with a loop for the `Vec` and a `match` for the `Option` | 0 | 2 more: the last two |
| the spread of effects as the corpus writes it (`e4-vec-is-not-data`; the sketch has only its signature) | 0, with a warning that two functions of `Step` are not modelled | 0 |
| the same with `while` loops, in two functions, and in one with a loop in a loop | 0, 0 | 0, 0 |
| the comparison with the base (`manifest.rs`: `compare`, `counted`, `mark`, `at_least` and what they call), with loops, and a manifest as a list of lines | 0 | 0 |

`Data` asks for `Debug` and `Hash`, so a file with it cannot leave those out. The comparison is a file of 131 lines written for this; `floor` and `manifest`, which make the manifests, were not tried, and it was not compared with the sketch's by a run.

**Rules for an author**, each from a refusal or from something without a meaning, in this run:

| Do not write | Because the translator says | Write |
|---|---|---|
| a loop in a loop that sets a flag of the outer one (`8-flag-bool`) | `Could not match the contexts`, status 2 | the search as a function that returns early |
| the same that keeps a reference to what it found (`7-flag`) | `Unimplemented: found a loan and its corresponding borrow in the same region abstraction`, status 2 | the same |
| `iter().find(..).ok_or(..)?` (`9-validate-written`) | `Unimplemented: found an occurrence of a lifetime constraint relating a higher-ranked lifetime to a free lifetime`, status 2 | the search as a function, and `let .. else` |
| `==` of pairs or of `Option`; `<` or `cmp` of arrays; `for x in &vec`; `as_slice`; `sort`, `dedup`; `map` | nothing: status 0, and an axiom | the parts; a loop over the bytes; `for x in slice`; a check that the list rises |

So status 0 alone does not show that nothing is assumed. A loop in a loop is not refused as such (`propagate-nested`).

### 4. Wrong copies

Each goes through the same commands (`wrong.sh`). All four translate with status 0 and no axiom. For each, the proof of the right function, unchanged, stops at a goal that it names, **and** the statement is proved false of the copy on one
input that meets every hypothesis, with the three standard axioms (117 lines for the four).

| Copy | The proof of the right function stops at | Shown |
|---|---|---|
| **`conflictPasses`, of the row `verdict-wrong`**: does not notice that one job has two conclusions | `Verdict.lean:51`, the loop over the jobs (`step2`) | not the judge: green, where the judge is red |
| own: a subset is tested by its length | `Loops.lean:24`, `within_eq` | not the judge |
| own: a bound over one set of values passes for another | `Loops.lean:47`, `includes_eq` | not the judge |
| own: the colour is right, and a refuted claim is called "not shown" | `Verdict.lean:59`, the loop over the obligations (`step3`) | its reasons are not the true ones. The first statement does not speak of it |

No item is trusted by hand in either engine, so there was none to call for `false`, to plant a fault in, or to compare with the compiled library.

### 5. The verifier

The image was found on the machine and not named by a variable: it says `0.2026.12.27.fb52791`, the version of B. Nothing was pulled or built.

| What | Number |
|---|---|
| is the crate accepted as it is | **no**: ``loop must have a `decreases` clause``, at the `while` of `rising`. With that and the proof added, no other refusal |
| is the colour shown | **yes**; with the reasons as well **yes**: 156 verified, 0 errors |
| lines added for the colour, with `checked`, `validate` and `owes_nothing` | **345** (330 without empty lines and comments); none changes what runs |
| lines added for the reasons, on top | 45 (42) |
| lines taken on trust | **0** (B: 24) |
| time by the verifier's count, without and with the reasons | 14.3 to 15.6 s, 9.4 to 9.7 s (load 10 to 14); why the longer one is faster was not looked into |
| wrong copies refused (`controls.sh`) | 12 of 12 |
| false statements refused, four of them `false` itself | 8 of 8 |

The statement is that of A2, over the types of the Rust, with the last three hypotheses of the table and without the lengths. The comparison with `Spec3.Judge.judge` was again by reading. The controls that no colour is forced use the
contract of `verdict`, for that is all a caller sees here. That both colours are reached by the body is shown by the tests of the compiled crate (`same.sh`) and not by the verifier.

### 6. Does the tool's own kernel have several requests open at once? (#533)

**No.** In `spec/3.0/sketch`:

- `iface/src/design/program.rs:97`: a step ends in one `Action`, and `Action::Do` holds one `Request`.
- `program.rs:217-221`: the loop performs that request and gives its answer to the next `K::step`. There is no step in between.
- `cargo-tauten/src/kernel.rs:169`: `ask` is the only place of this kernel that makes an `Action::Do`.
- `kernel.rs:289`: an engine that has started is waited for; `:290-293`, `:308`, `:310`: the next one (`engine(s, job + 1)`) comes after the end of the last one.

What does overlap is a program and a request. The start is answered at once by `Started`, and the program runs on. So `:302-305` sends the order to kill while the engine runs, and `:311-313`, when the time of the tier is over, goes on to
read the tree and does not wait for the end of the reader or the engine.

### What did not work

- `as_slice`, as above. `--start-from` of the translator's front end does not take a method, so the whole file is translated without it.
- A first proof that the wrong copies are green let `simp` unfold the loops without end or stop half-way; a form of one turn that it can follow (`Unroll.lean`) does it.
- The first order of the files in `proof/build.sh` worked only because an older result was there. Found by building from nothing.

### What was not measured

- Whether a `type_invariant` of the verifier can carry "sorted", so that no hypothesis is left.
- `unchecked` and `lasting` have no proof in Lean. In the verifier the part of `unchecked` that decides for one function has one, and `lasting` is only accepted.
- The equality of `validate` with `Run.valid`, and proofs about the spread of effects and the comparison.
- What the change of the types costs the other crates of the sketch. They still use sets and texts.
- The models in the two engines' own libraries against the compiled library.
