# 10 Nothing is opt-in

Map: [3.0](../3.0.md). Exact definitions: [wiki page 10](../../wiki/3.0/3.0-10-Nothing-is-opt-in.md).

**Defined as.** What is owed is a function of the compiled program and the relaxations alone (Principle N). Statements and evidence are supplied by the author; the only way to owe less is a relaxation, which is counted. The check is the compiler. Theorem N: an edit that turns red into green is a fix, new evidence, a changed statement or a relaxation; the last two are in the count.

This part was not in the draft spine. It is added because every part of the spine can be built as something an author turns on, and 2.x built most of them that way: a component had a budget if the configuration listed it, a function owed a theorem if a hand-written list named it, a type was refined if the attribute was there.

## What 2.x has, and what failed

| In 2.x | Consequence |
|---|---|
| components and their budgets are declared in a configuration file | a crate nobody listed has no budget |
| kernel functions and their claims are two hand-written lists | an unlisted function owes nothing ([#301](https://github.com/tauten-dev/tauten/issues/301)); a trial found the fixed-shape recogniser matched none of the existing theorems |
| constructs are attributes | code that does not use them is unchecked |
| the check is a command | a runner that leaves it out passes ([#307](https://github.com/tauten-dev/tauten/issues/307)) |
| the agent guide is written by hand | it describes checks that do not exist and misses ones that do ([#305](https://github.com/tauten-dev/tauten/issues/305)) |

## Judgement of the candidate mechanisms

| Candidate | Position |
|---|---|
| empty effect budget per crate by default | **Kept, and sharpened**: no product function performs an effect at all; an effect is a request the kernel returns; a non-empty budget exists only for a capability the product defines itself |
| boundary types | **Kept, and made structural**: three sources of "boundary" read from the facts (wiki 3.4), collections included, with `plain` as the counted way out |
| required laws computed from structure | **Kept**: decision, step function, public function with a branch, a loop or a call. Any other function with none of the three owes only "returns" |
| law adequacy by mutation | **Changed**: the claim is determination; mutation is its sampled strength; determination shown for all inputs needs no mutant; witnesses are committed and replayed. Cost and fallback: [part 12](12-tiers-and-cost.md) |
| a world required for step machines, every effect taken, crash at every boundary | **Kept, and moved into tauten**: the composition and the default world are tauten's, so "every effect" and "every crash point" are not the product's to remember; and the order of effects is kernel by Rule I, so what is explored is the real order |
| charter to code | **Kept for promise-level claims only**: invariants, progress, budgets and closure name an objective; function laws are lemmas and do not. Forcing every law to name an objective would produce noise that trains authors to write any id |
| tauten as the compiler wrapper | **Kept**: facts and every crate-local rule at `cargo check`; the library does not compile without it |
| guidance in every diagnostic | **Kept, and enforced by type**: a rule definition without a correction does not compile; the agent guide is generated from the same table |

## Interface

```toml
# .cargo/config.toml, written by the project template
[build]
rustc-workspace-wrapper = "tauten-rustc"
```

```rust
// in the library `tauten`
#[cfg(not(tauten_reader))]
compile_error!("tauten must be built through its reader: add `rustc-workspace-wrapper = \"tauten-rustc\"` to .cargo/config.toml");
```

A diagnostic, as the compiler's machine-readable format carries it:

```text
error[TAU-B001]: `u64` crosses a boundary without a domain type
  --> kernel/src/lib.rs:12:34
   |
12 | pub fn next(after: u64) -> u64 {
   |                    ^^^ public signature of a crate that may perform no effects
   = construct: refined value
help: state what is true of it
   |
   | #[tauten::refined(|v: &u64| /* what must hold */)]
   | pub struct Generation(u64);
help: or say that nothing is (counted as a relaxation)
   |
   | #[tauten::plain("…reason…")]
   | pub struct Generation(u64);
```

## Tested against itself

- One planted crate per row of the table in wiki 10.2; each must be red at `cargo check` with the rule id and a correction that compiles when applied.
- Principle N, by metamorphic test: from a green corpus delete, one at a time, every law, case, witness, proof and non-relaxation attribute; the verdict must not improve and the count must not fall.
- The guide: generated; a planted rule without a correction fails to compile.
- The wrapper: the corpus built without it fails to compile; built with the flag set by hand it compiles locally and fails on the server's job.

## Cost

Tier a; this part adds the derivation of what is owed to each crate's check.

## Limits: what cannot be forced

An unstated invariant; a good law rather than a copy of the code; the right observation or goal; the truth of an assumption; a tauten construct where a product's own type plays the role; the owner's signature; code that is not built. Each with what is done instead: wiki 10.6. The chain from objective to program, link by link, and the nine moves left to an author who wants green cheaply: wiki 10.7. The first of those, restating the code as its law, is not counted, and is the weakest point of the design.
