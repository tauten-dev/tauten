# 5 World as code

Map: [3.0](../3.0.md). Exact definitions: [wiki page 5](../../wiki/3.0/3.0-05-World.md), on the model of [page 0](../../wiki/3.0/3.0-00-Model.md).

**Defined as.** The world is Rust. Its default is assembled from tauten's models of the capabilities a product mints, as hostile as their types allow, and the product's real adapter runs against it under a composition that tauten fixes: others may move between any two operations, a crash may fall at every operation boundary. A product narrows the world only by counted assumptions. Every step machine owes an invariant and a quiet-progress claim. The built artifact is tied to the explored system by replay.

## What 2.x has, and what failed

2.x has `Machine` and `WorldDriver` traits with no check behind them, failure points for tests of the staged write, and a Lean library in which each product writes its world by hand (136 rows of hand-written model across seven products).

| Fault | Cause |
|---|---|
| [#372](https://github.com/tauten-dev/tauten/issues/372) | the hand-written world was stricter than the code: a guard in the world's interpreter hid a dependency of the kernel |
| a planted race found by no tool | the composition joined "deliver, decide, act" in one step, so nothing could fall between decision and act |
| a false assumption makes every tool green | an assumption was a line inside a model, not a counted thing |
| [#373](https://github.com/tauten-dev/tauten/issues/373) | safety without progress is satisfied by refusing |
| an error in the world survived 5 million random runs | found only when the invariant was written |

Changes to the draft spine:

1. **The composition rule is tauten's.** A product does not write the interleaving; it cannot omit the race or the crash.
2. **The default world is derived**, from capability models, and the adapter explored is the shipped source. The owner's rule against hand-written models is met for the common case; a hand-written abstract world is an optimisation that must be tied.
3. **An assumption is a relaxation**: named, counted, checked not to be contradictory, and run once without it so that what it excludes is on record.
4. **Acceptance is by construction** (W3). The 2.x trial proved it per world in 269 lines; here it follows from "returns" and the type of the model.
5. **Progress is required beside safety**, in the one form that needs no fairness.

## Interface

```rust
pub trait Kernel {
    type State: Data; type Input: Data; type Effect: Data;       // `Data`: kernel shape, checked by rule
    fn init() -> Self::State;
    fn step(state: &Self::State, input: Self::Input) -> (Self::State, Vec<Self::Effect>);
}
pub trait Adapter<K: Kernel> {
    type Caps;                                                    // built in `main` from minted capabilities
    fn perform(caps: &mut Self::Caps, effect: K::Effect) -> Vec<K::Input>;
}
pub fn run<K: Kernel, A: Adapter<K>>(caps: A::Caps, first: K::Input) -> K::State;   // the only caller of `step`

#[tauten::invariant(of = Store, serves = "O2")]
fn destination_is_old_or_new(c: &Config<Store, StoreAdapter>) -> bool { .. }

#[tauten::progress(of = Store, within = 8, serves = "O3")]
fn published_or_reported(c: &Config<Store, StoreAdapter>) -> bool { .. }

#[tauten::assume(of = Store, reason = "the store directory is private to the product")]
fn no_other_writer(world: &World, mv: &OthersMove) -> bool { .. }
```

`Config` gives the predicate the kernel state, the model state (through typed views per capability), the pending work and the queue. `restart` is a variant that every `Input` type must have; the rule names it if it is missing.

Each capability type in the library has three parts kept together: the real implementation, the model (`sem`, `crash`, the moves of others), and the reading function used by replay. A capability without all three does not compile into the library.

The explorer is tauten's. Replay runs the built artifact in a sandbox with a directory tree prepared from a trace.

## Tested against itself

- The staged write, with the mutant that omits the file sync: red at the crash after the rename (worked example of the wiki page). The mutants that omit the directory sync and that rename before writing: each red or shown equivalent.
- The planted race of the tool comparison, on the default world: red with no assumption; with the assumption "no edit between decision and act" the result counts it and records the excluded run.
- A kernel that does nothing: red by progress.
- A contradictory assumption; an unused assumption: each an error.
- An adapter that calls `step`; a `main` that does more than mint and call `run`; a shell function that performs an effect outside an adapter: each red.
- Replay: a model that allows less than the real file system does (a planted wrong `sem`) must fail conformance on the replayed trace.

## Cost

Sampled exploration: tier b. Bounded: tier c. The inductive proof: tier c, at the author's cost in invariant text. Replay: smoke set at c, a kill at every door at d. The decisive figure, how far exhaustive exploration of the default world reaches in the budget, is **not measured**; [part 12](12-tiers-and-cost.md) and [open measurements](15-open-measurements.md).

## Limits

The model's truth, and each assumption's; power loss is never exercised; quiet progress only; one process. Wiki page, 5.7.

## If the author does not use it

A type with a `step` that is not a `Kernel` run by `tauten::run` cannot be driven: its effects would have to be performed somewhere, and doors are callable only from an adapter or `main`. A `Kernel` without an invariant and a progress claim is red at the first build.
