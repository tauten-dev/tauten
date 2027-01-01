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
/// A job with what its record may say: the hash of the engine's whole input, the one base, and a coverage that the record
/// may not exceed.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Planned { pub job: Job, pub key: Hash256, pub base: Base, pub most: Coverage }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Plan -->

```rust
/// Fixed before any engine starts.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Plan { pub header: Header, pub jobs: Vec<Planned> }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Record -->

```rust
/// What an adapter read from an engine, or what a file held. It counts for nothing.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Record { pub job: Job, pub key: Hash256, pub header: Header, pub evidence: Evidence }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#ValidRecord -->

```rust
/// A record that fits a job of this run. Only [`validate`] makes one.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct ValidRecord(Record);
```

<!-- end -->

The function takes the plan, what is owed, the valid records and the errors, and gives a green value or a list of reasons.


| In the Lean file | In the crate | What the Rust type adds |
|---|---|---|
| `Cov` | coverage | a description in place of a list of points: a generator, a seed and a count; a bound and the representatives of each scalar type; a selection of runs; or all. It cannot be empty |
| `Ev` | evidence | there is no third case for "unchecked" or "stated" |
| `Min` | minimum | a refutation cannot be written as a minimum |
| `Strength`, `Ev.label` | strength, label | the table of admitted bases is the whole policy about engines |
| `Job`, `plan` | job, plan | the plan is made by one function that is given no record |
| `Found`, `Run.admit` | a record as read, and a valid record | the constructor of a valid record is private to the function that admits it |
| `judge` | the verdict function | it returns a green value, whose constructor is private, or a list of reasons. It takes valid records only |
| `finish` | the end of a run | "over budget" is neither green nor red |

**Where the compiled form still differs from the definition.** Four points, each to be closed before the crate is shown equal to the Lean function:

- It drops every record of another run. The definition also admits one from a cache, at a tier that reads a cache, unless the job is a fresh draw. Without that, nothing is ever reused.
- It does not look whether a record names the assumptions that come with its job. The definition drops a record that leaves one out.
- A selection of no runs is a coverage there, and meets a minimum that asks for no runs. In the definition no coverage is empty.
- It has no base for the replay of runs on the artifact.

**Comparing descriptions.** The definition compares sets of points, and the crate compares descriptions. It may say "at least as large" only in the cases that wiki 6.2 shows to be sound: the same sequence and no fewer draws; no smaller bound and no fewer representatives, both; a selection of runs that contains the other; or all inputs. For a sample within an explored domain the adapter looks up each draw and writes down that it did. In every other case the answer is no. A wrong no costs a job. A wrong yes is a false green.

**What a job can show** is a table in the policy from the configuration of an engine to a base, a coverage and the assumptions that come with it. It is small, it is read by people, and it is trusted (row grant-true). An adapter cannot widen it.

**The exit status.** The status of a run is a type of tauten with two ways to end with 0. One takes the green value. The other is for help and version, and can be reached only before a check was asked for. Which request is a check is decided apart from the start of the program, and the green value carries the number of its run, so that one from elsewhere does not fit.

**The result** is one file, `target/tauten/result.json`, with a schema generated from the types. The printed summary is rendered from it by one function. Records are binary files in a directory made for the run and named by its number.

**Tests are subjects.** The list of tests (each test, whether it is ignored, which feature guards it) is read from the facts. An ignored test is a relaxation, and needs a reason.

## Tested against itself

What is checked now, in Lean:

- the function meets its specification, and no other function does (row verdict);
- every wrong judge on the list is rejected, and so is every record that is wrong in one way (rows verdict-wrong and valid-wrong);
- the countermodels to earlier forms still hold of those forms. Two of them are easy to fall into again: a job that is only a claim and an engine, and a coverage that is compared by size.

What will be checked on the crate and the built tool:

- The Rust function equals the Lean one, through the translation. This is the first measurement of milestone 1. If the proof takes more than about 1,000 lines, or the translator cannot read the crate, the law in Rust becomes the source and the Lean definitions are generated from it.
- Entry tests for each row of the table of faults: an empty set of claims; a wrong directory; a fact file from another run; a log that contains a quoted summary line; output with an invalid byte; a missing shard; a script that prints success; an engine that ends with 0 and writes no record. Each is red.
- On the built program: take any one record, fact file or law away from a green run. The run is not green any more, unless nothing owed it.
- Tests that must not compile: status 0 without a green value; the verdict function on a record that was not admitted.
- The facts of the command-line crate show one place that ends the process with status 0 after a check.

## What is open

- **Equality with the Rust function** (row verdict-in-rust), as above.
- **The exit status** (row exit-status), until the skeleton of the tool runs.
- **The conversion of the program's data** into the four arguments. A caller that loses a record or an obligation on the way feeds a right function a wrong question. The conversion has to be part of what is tested, from files to result.

## Cost

Tier a. Comparing each record with each other one for the same job is done by sorting them by job. The rest is linear in obligations, jobs and records, apart from the comparison of coverages.

## Limits

It is as good as the derivation of what is owed. It says "shown at this strength, under these assumptions" and no more. An engine with the pinned digest, its adapter and the table of what a job can show are trusted. Wiki page, 6.10.

## If the author does not use it

There is no way not to: every command that checks ends in this function.
