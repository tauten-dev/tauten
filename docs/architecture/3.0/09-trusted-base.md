# 9 The trusted base

Map: [3.0](../3.0.md). Exact definitions: [wiki page 9](../../wiki/3.0/3.0-09-Trusted-base.md).

**Defined as.** Fourteen named assumptions, T1 to T14, on which every green rests; each with what fails if it is false and what partly guards it. Theorem G says what green asserts given them. The table is generated into every result.

## What 2.x has, and what failed

2.x names its trusted base in prose in several documents, which disagree. The inventory's table "what a green result does not cover" had to be assembled by reading issues. [#306](https://github.com/tauten-dev/tauten/issues/306): the proof toolchain is part of the base and could not be rebuilt. [#343](https://github.com/tauten-dev/tauten/issues/343): the build server is part of the base and tauten was not enrolled in it.

Change to the draft spine: the draft's list (compiler, translator and prover, solver, build server, world assumptions) is **incomplete**. Added: tauten's reader (T2), Cargo's unit list (T3), the catalog (T4), `unsafe` in trusted crates (T5), the rule engine (T7), tauten's other code (T8), the capability models as distinct from product assumptions (T9), hashes (T11), allocation (T13), lifetimes for brands (T14). Each was found as a hypothesis of a theorem on another page. The test of completeness is that rule: every hypothesis is an obligation or a row here.

## Interface

```rust
pub struct Assumption { pub id: &'static str, pub text: &'static str, pub if_false: &'static str,
                        pub guard: Option<&'static str> }
pub const TRUSTED_BASE: &[Assumption] = &[ /* T1 … T14 */ ];
```

Every engine adapter and every rule declares which assumptions its evidence depends on; the result prints, for each claim, the ids. "Not covered by this result" at the end of a result is rendered from this table and the relaxations in force.

Pins: the compiler, each engine, each container image, by digest, in the manifest. The images are built from definitions in the repository, and the build must reproduce the digest ([#306](https://github.com/tauten-dev/tauten/issues/306)).

## Tested against itself

- A result without the table, or with a claim that lists no assumption ids: the result's schema rejects it.
- T4: each catalog entry run under a system-call tracer.
- T6: cases and witnesses evaluated inside each engine and compared with the compiled result; a planted engine adapter that evaluates a case wrongly must write no record and give the error "engine and compiled code disagree".
- T9: replay against a real file system; a planted wrong model must fail.
- T12: the job definition's hash; a planted change on the server shows as an incomparable entry in every product. That the server keeps its ledger has no test inside a product: a run is stopped after it found a counterexample, and the next run on the server has to ask for it again.

## Cost

None beyond the guards, which are costed in their own parts.

## Limits

The table can be incomplete. Wiki page, 9.5.

## The three joins

Where the whole can be unsound though each part is right, with the closing check and the limit of each: [wiki 9.3](../../wiki/3.0/3.0-09-Trusted-base.md#93-three-places-where-the-whole-can-be-unsound-though-each-part-is-right).

1. **Facts and engines read different programs.** Closed by key equality on every record, no engine-dependent configuration in kernel crates, and witnesses evaluated on both sides. Limit: an engine on another compiler version.
2. **The explored system is not the shipped program.** Closed by Rule I (the order of effects is kernel; the loop and interpreter are tauten's; `main` only makes capabilities and runs), reachability from the artifact's roots, and replay in the same run. Limit: the model's truth off the replayed traces; power loss.
3. **tauten judges itself, and a gate its own definition.** Closed by the base's tool and the server's job, the entry tests, and stage agreement. Limit: no base at the first release; a shared blind spot.
