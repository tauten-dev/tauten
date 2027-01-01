<!-- converted -->
# 9 The trusted base

Map: [3.0](../3.0.md). Exact definitions and statements: [wiki page 9](../../wiki/3.0/3.0-09-Trusted-base.md).

**In short.** Twenty-two named assumptions, on which every green rests, each with what fails if it is false and what would notice. What green means is two statements: one about the run, one about the product where the assumptions hold. The table is generated into every result.

## What 2.x has, and what failed

2.x names its trusted base in prose in several documents, which disagree. The table "what a green result does not cover" had to be put together by reading issues. [#306](https://github.com/tauten-dev/tauten/issues/306): the proof toolchain is part of the base and could not be rebuilt. [#343](https://github.com/tauten-dev/tauten/issues/343): the build server is part of the base, and tauten was not enrolled in it.

The first draft of 3.0 had a list too, and it was too short twice. Each row that was added is a condition of a statement on another page. That is the test: every condition is a claim that a run owes, or a row here.

## Interface

<!-- code sketch/iface/src/lib.rs#page09::Assumption -->

```rust
pub struct Assumption { pub id: &'static str, pub text: &'static str, pub if_false: &'static str,
                        pub guard: Option<&'static str> }
```

<!-- end -->

Every adapter of an engine and every rule declares the rows that its evidence rests on, and the result prints their ids with each claim. "Not covered by this result" at the end is made from this table and from the relaxations in force.

Pins: the compiler, each engine and each container image, by digest, in the manifest. The images are built from definitions in the repository, and the build must reproduce the digest ([#306](https://github.com/tauten-dev/tauten/issues/306)).

## Tested against itself

What is checked now: the two statements of wiki 9.2, in Lean, with two green runs as controls. In one the claim is false where it was checked, because an assumption is false. In the other the claim holds at one point and at no other.

What will be checked on the built tool:

- A result without the table, or with a claim that lists no row: the schema of the result refuses it.
- Effects of listed functions: each is run under a tracer of system calls.
- Answers of listed functions: each is run twice, with other addresses, other seeds, and equal arguments that were built in another way.
- Engines: cases and witnesses are evaluated inside each engine and compared with the compiled answer. A planted adapter that evaluates one case wrongly writes no record and gives the error "engine and compiled code disagree".
- Steady engines: a planted engine that reads the clock, or a file outside its directory, is refused ([#439](https://github.com/tauten-dev/tauten/issues/439)).
- World models and the instruments of replay: replay against a real file system; a model with one outcome removed must fail ([#454](https://github.com/tauten-dev/tauten/issues/454)).
- Explorer: a world whose number of configurations is known by counting, and two configurations whose hashes are made equal on purpose.
- What is linked: a build script that links a library which nothing declares is refused ([#444](https://github.com/tauten-dev/tauten/issues/444)).
- Build server: the hash of its job; a planted change on the server shows in every product as an entry that cannot be compared. That the server keeps its ledger has no test inside a product: a run is stopped after it found a counterexample, and the next run on the server has to ask for it again.

## Cost

None beyond the guards, which are counted in their own parts.

## The three joins

Where the whole can be wrong though each part is right, with what closes it and what is left: [wiki 9.4](../../wiki/3.0/3.0-09-Trusted-base.md#94-three-places-where-the-whole-can-be-wrong-though-each-part-is-right).

## What is open

Four statements about the built artifact: effects, constructs, the world, and the loop ([#460](https://github.com/tauten-dev/tauten/issues/460)). Until they are settled, a green result speaks of records and not of the program that ships.

## Limits

The table can be incomplete. Wiki page, 9.6.
