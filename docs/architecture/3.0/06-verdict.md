<!-- converted -->
# 6 The verdict algebra

Map: [3.0](../3.0.md). Exact definitions and statements: [wiki page 6](../../wiki/3.0/3.0-06-Verdict.md).

**In short.** One pure function from four things to a colour: the obligations, derived from the source; the plan, which is the set of jobs that must come to a conclusion; the records that may be believed; and the errors. Green is one exact condition, and the function is the only one that meets it.

## What 2.x has, and what failed

2.x decides "passed" in several places: each subcommand, a summary line parsed from text, scripts of the product, the build server's reading of an exit status.

| Fault | Cause |
|---|---|
| [#334](https://github.com/tauten-dev/tauten/issues/334) | zero claims was green |
| [#299](https://github.com/tauten-dev/tauten/issues/299) | wrong directory, unknown key, missing or stale facts: green |
| [#390](https://github.com/tauten-dev/tauten/issues/390), [#399](https://github.com/tauten-dev/tauten/issues/399), [#400](https://github.com/tauten-dev/tauten/issues/400) | the result read from text: only the last summary, a quoted line, output cut at a bad byte |
| [#370](https://github.com/tauten-dev/tauten/issues/370) | a product's script could state the verdict |
| [#307](https://github.com/tauten-dev/tauten/issues/307) | a runner that forgot a check passed |
| [#392](https://github.com/tauten-dev/tauten/issues/392), [#393](https://github.com/tauten-dev/tauten/issues/393) | an unreadable model and checks that could not run counted as passed |
| [#384](https://github.com/tauten-dev/tauten/issues/384) | a test that stopped running was invisible |

## How it will be built

The crate `tauten-verdict` is the first one built. It is a kernel crate with no dependencies, so it also holds what its types need: the hash, the header of a run and the key of a subject. Its types and the signature of its function follow `spec/3.0/lean/Spec3/P06Interface.lean`. That file has definitions only, and it is the place to start reading. A first form of the crate compiles and is used by the skeletons:

<!-- code sketch/iface/src/design/verdict.rs#Coverage -->

```rust
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Coverage {
    /// At least one drawn input. Two draws compare only with one generator and one seed.
    Sampled { n: u64, generator: Hash256, seed: u64 },
    /// Every input up to a size, with the finite set of values used for each scalar type named, and printed.
    Bounded { size: u64, domain: Hash256 },
    /// These runs, by name.
    Replayed(BTreeSet<Hash256>),
    All,
}
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Minimum -->

```rust
/// A refutation is no minimum, by type.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Minimum { Waived, Structural, Need { cover: Coverage, bases: BTreeSet<Base>, assumes: BTreeSet<String> } }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Job -->

```rust
/// Two draws of one sampler for one claim are two jobs, and each has to end.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Job { pub claim: ClaimId, pub issuer: Issuer, pub draw: u32, pub configuration: Hash256, pub purpose: Purpose }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Planned -->

```rust
/// A job with the hash of the engine's whole input.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Planned { pub job: Job, pub key: Hash256, pub grant: Grant }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Grant -->

```rust
/// The most that a job can show when it succeeds: what it was configured to cover, the one base its engine has, and the
/// assumptions that its result carries in any case.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Grant { pub cover: Coverage, pub base: Base, pub assumes: BTreeSet<String> }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Plan -->

```rust
/// Fixed before any engine starts. `cache`: does this tier read a cache?
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Plan { pub header: Header, pub cache: bool, pub jobs: Vec<Planned> }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Record -->

```rust
/// The conclusion of a job.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Record { pub job: Job, pub evidence: Evidence }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Found -->

```rust
/// A record as an adapter or a file gives it, before anybody trusts it. The run that wrote it is plain bytes, because
/// nobody but the loop can make a [`RunId`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Found { pub record: Record, pub key: Hash256, pub run: [u8; 16] }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#ValidRecord -->

```rust
/// A record that fits a job of a run, and the run that admitted it. Only [`validate`] makes one.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct ValidRecord { found: Found, by: RunId }
```

<!-- end -->

The function takes the plan, what is owed, the valid records and the errors, and gives a green value or a list of reasons.


| In the Lean file | In the crate | What the Rust type adds |
|---|---|---|
| `Cov` | coverage | a description in place of a list of points: a generator, a seed and a count; a bound and the representatives of each scalar type; a selection of runs; or all. It cannot be empty |
| `Ev` | evidence | there is no third case for "unchecked" or "stated" |
| `Min` | minimum | a refutation cannot be written as a minimum |
| `Strength`, `Ev.label` | strength, label | the table of admitted bases is the whole policy about engines |
| `Job`, `plan` | job, plan | the plan is made by one function that is given no record of this run. It is given the ledger of earlier ones ([part 7](07-ratchet.md)) |
| `Found`, `Run.admit` | a record as read, and a valid record | the constructor of a valid record is private to the function that admits it |
| `judge` | the verdict function | it returns a green value, whose constructor is private, or a list of reasons. It takes valid records only |
| `finish` | the end of a run | "over budget" is neither green nor red |

**How the compiled form was brought in line.** It differed from the definition in four points, and each is now a test that is red on the old form: it dropped every record of another run, so that nothing was ever used again; it did not look whether a record names the assumptions that come with its job; a selection of no runs was a coverage; and there was no base for the replay of runs on the artifact. The old answers stay beside the new ones in `spec/3.0/trace/controls.txt`.

**What the crate adds to the definition.** A run is a value of the loop, and a file cannot make one. So a record that was read says by its bytes which run wrote it, and only the function that admits records compares them with the run. An admitted record holds the run that admitted it. The verdict of another run refuses it.

**Comparing descriptions.** The definition compares sets of points, and the crate compares descriptions. It may say "at least as large" only in the cases that wiki 6.2 shows to be sound: the same sequence and no fewer draws; no smaller bound and no fewer representatives, both; a selection of runs that contains the other; or all inputs. For a sample within an explored domain the adapter looks up each draw and writes down that it did. In every other case the answer is no. A wrong no costs a job. A wrong yes is a false green.

**What a job can show** is a table in the policy from the configuration of an engine to a base, a coverage and the assumptions that come with it. It is small, it is read by people, and it is trusted (row grant-true). An adapter cannot widen it.

**The exit status.** The status of a run is a type of tauten with two ways to end with 0. One takes the green value. The other is for help and version, and can be reached only before a check was asked for. Each command of a program says what a run of it owes: a pass, or nothing, with the reason. Whatever the start of the program can return is a command, so the list is complete by type. A command that is left out does not compile, and one that only a last arm for all others covers is refused. The green value carries the number of its run, so that one from elsewhere does not fit.

**What was not checked** is a field of the result with names, and not a count:

<!-- code sketch/iface/src/design/verdict.rs#unchecked -->

```rust
/// The functions that owe nothing, by name. A result says so of each: a number does not tell a reader which one was left
/// unchecked. `Judge.unchecked`.
pub fn unchecked<'a>(functions: impl IntoIterator<Item = &'a str>, owed: &[Obligation]) -> BTreeSet<&'a str> {
    functions.into_iter().filter(|f| owed.iter().all(|o| o.claim.subject != *f || o.minimum == Minimum::Waived)).collect()
}
```

<!-- end -->

The functions come from the facts. Laws, cases and generators are not on the list, since they are what is stated.

**The result** is one file, `target/tauten/result.json`, with a schema generated from the types. The printed summary is rendered from it by one function. Records are binary files in a directory made for the run and named by its number.

**Tests are subjects.** The list of tests (each test, whether it is ignored, which feature guards it) is read from the facts. An ignored test is a relaxation, and needs a reason.

## Tested against itself

What is checked now, in Lean:

- the function meets its specification, and no other function does (row verdict);
- every wrong judge on the list is rejected, and so is every record that is wrong in one way (rows verdict-wrong and valid-wrong);
- the countermodels to earlier forms still hold of those forms. Two of them are easy to fall into again: a job that is only a claim and an engine, and a coverage that is compared by size.

What is checked now, on a skeleton of the tool (`spec/3.0/sketch/cargo-tauten`), by `spec/3.0/trace/check.sh`:

- One claim of the tool and one of a product are followed through facts, obligation, plan, key, record, verdict, manifest and comparison, at each tier, in five states of the working copy. `trace.tsv` has a line for each step, with the definition that it uses.
- What each run owed, planned, found and stored is written as values of Lean, and Lean computes the minimums, the plan, the colour, the end and the count again (row tie.conversion). Of a green run, each record that is lost on the way makes it red there.
- A valid record is refused by the verdict of another run. A file of records is never read at tier d.

What will be checked on the crate and the built tool:

- The Rust function equals the Lean one, through the translation. Whether it can be done is measured first, in step 0 of [the build order](13-frame.md). If the proof takes more than about 1,000 lines, or the translator cannot read the crate, the law in Rust becomes the source and the Lean definitions are generated from it.
- Entry tests for each row of the table of faults: an empty set of claims; a wrong directory; a fact file from another run; a log that contains a quoted summary line; output with an invalid byte; a missing shard; a script that prints success; an engine that ends with 0 and writes no record. Each is red.
- On the built program: take any one record, fact file or law away from a green run. The run is not green any more, unless nothing owed it.
- Tests that must not compile: status 0 without a green value; the verdict function on a record that was not admitted.
- The facts of the command-line crate show one place that ends the process with status 0 after a check.

## What is open

- **Equality with the Rust function** (row verdict-in-rust), as above.
- **What is never derived.** The test from the files to the result starts at the list of claims that the tool derived. A claim that is missing in that list is missing on both sides.
- **The engines.** In the skeleton the verifier and the proof kernel are stand-ins that try every value of a small type.

## Cost

Tier a. Comparing each record with each other one for the same job is done by sorting them by job. The rest is linear in obligations, jobs and records, apart from the comparison of coverages.

## Limits

It is as good as the derivation of what is owed. It says "shown at this strength, under these assumptions" and no more. An engine with the pinned digest, its adapter and the table of what a job can show are trusted. Wiki page, 6.10.

## If the author does not use it

There is no way not to: every command that checks ends in this function.
