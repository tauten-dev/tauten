# 5 World as code

Map: [3.0](../3.0.md). Exact definitions: [wiki page 5](../../wiki/3.0/3.0-05-World.md), on the model of [page 0](../../wiki/3.0/3.0-00-Model.md).

**Defined as.** The kernel decides the order of all effects: it returns one request at a time and receives the answer. The shell is tauten's interpreter of a fixed request vocabulary, plus a `main` that makes capabilities. The world is Rust, assembled from tauten's models of those capabilities, hostile by default, with durability in its vocabulary. The composition is fixed: others may move between any two requests; a kill or a power loss may fall at every boundary; any command may follow. A product narrows the world only by counted assumptions. Every kernel owes an invariant and a quiet-progress claim, explored at least over "command, crash, any command, crash, any command". A world claim counts only when the same run replayed it on the built program.

## What 2.x has, and what failed

2.x has `Machine` and `WorldDriver` traits with no check behind them, failure points for tests of the staged write, and a Lean library in which each product writes its world by hand (136 rows of hand-written model across seven products).

| Fault or finding | Cause |
|---|---|
| [#372](https://github.com/tauten-dev/tauten/issues/372) | the hand-written world was stricter than the code |
| a planted race found by no tool | the composition joined "deliver, decide, act" in one step |
| a false assumption makes every tool green | an assumption was a line inside a model, not a counted thing |
| [#373](https://github.com/tauten-dev/tauten/issues/373) | safety without progress is satisfied by refusing |
| exploring the kernel needed a 268-line hand copy of the order of effects, wrong where the product was | the shell held the order (world trial of 1 January 2027) |
| a power-loss theorem true because of how the world was written | the hand-written world made several writes durable in one step |
| crash tests reached none of the runs in which exploring and replay found disagreements | they cut one command, starting from a fully durable state |
| the harness tying world to program was 383 lines, mostly specific to the product | no fixed vocabulary of effects |

The trial's verdict on "can the world be code" was "partly", because of the copy. The first change below removes the copy.

## Changes to the draft spine

1. **The order of effects is kernel, by rule (Rule I).** `step` returns one action: a request, wait, or exit. No product function performs an effect. Doors are called only by tauten's interpreter. Stated as four conditions over the facts in wiki 5.1; the one about control flow is: in a function allowed to perform effects, no effectful call site is reachable from the return of an effectful call site.
2. **The composition rule is tauten's.** Six rules; a product cannot omit the race, the kill or the power loss.
3. **The default world is derived** from capability models. A hand-written abstract world is an optimisation that must be tied.
4. **Durability is the world's vocabulary.** Every change is pending until a sync of its object; a power loss keeps any set of pending changes that is closed under "earlier change to the same object"; a kill keeps everything pending. The product has no say.
5. **Any command can follow a crash**, and the required shape of exploration is three commands with two crashes.
6. **An assumption is a relaxation**, checked not to be contradictory and run once without it.
7. **Acceptance is by construction** (W3). The 2.x trial proved it per world in 269 lines.
8. **Progress is required beside safety**, from every reachable state, crashed ones included.
9. **Tied only when replayed in the same run**, and the result names the bound and what the world leaves out.

## Interface

```rust
pub trait Kernel {
    type State: Data; type Command: Data; type Event: Data;      // `Data`: kernel shape, checked by rule
    fn init() -> Self::State;
    fn step(state: &Self::State, input: Input<Self>) -> (Self::State, Action);
}
pub enum Input<K: Kernel + ?Sized> { Start(K::Command), Answer(cap::Answer), Event(K::Event) }
pub enum Action { Do(cap::Request), Wait, Exit(ExitCode) }

// a product's whole shell
fn main() -> ExitCode {
    // three calls: a minting function, the table, the loop; the source (the first argument) is a value, not a call
    let caps = tauten::Caps::new([(Slot::Store, cap::WriteDir::open_ambient(Ambient::Arg(1)))]);
    tauten::run::<Store>(caps)            // the only caller of `step`; reads the command; interprets requests;
                                          // a capability that could not be opened ends here with a failure code
}

#[tauten::invariant(of = Store, serves = "O2")]
fn destination_is_old_or_new(c: &Config<Store>) -> bool { .. }

#[tauten::progress(of = Store, within = 12, serves = "O3")]
fn ends_published_or_reported(c: &Config<Store>) -> bool { .. }

#[tauten::assume(of = Store, reason = "the store directory is private to the product")]
fn no_other_writer(world: &World, mv: &OthersMove) -> bool { .. }
```

`cap::Request` and `cap::Answer` are the sums of the vocabularies of the library's capabilities. A composite request such as `Publish` is handled by a library kernel that emits primitives; the explorer sees the primitives.

Each capability in the library has four parts, kept together; one without all four does not compile into the library:

```rust
pub trait Capability {
    type Request: Data; type Answer: Data; type Model: Data;
    fn perform(&self, request: Self::Request) -> Self::Answer;                       // real: one operation on the system
    fn sem(model: &Self::Model, request: &Self::Request) -> NonEmpty<(Self::Model, Self::Answer)>;
    fn power(model: &Self::Model) -> NonEmpty<Self::Model>;                          // what a power loss may keep
    fn others(model: &Self::Model) -> Vec<Self::Model>;
    fn read(host: &Sandbox) -> Self::Model;                                          // for replay
    fn write(host: &Sandbox, model: &Self::Model);                                   // for replay
    const LEAVES_OUT: &'static [&'static str];                                       // printed with every world claim
}
```

The explorer and the replay harness are tauten's and are the same for every product. A product supplies nothing to either beyond its kernel.

## What a product's own capability is

A product that needs something tauten lacks (a foreign library) writes a `Capability` itself. It is a counted relaxation; its `perform` must satisfy Rule I4 (one effect per request); its model is a hand-written piece of world and is tied only by replay.

## What this costs an adopter

A shell that sequences effects today is rewritten: each position in a sequence becomes a value of the kernel's state, each reaction to a failed request a branch of `step`. For the protocol of the trial that is on the order of the 268 lines the copy took. Effects run one at a time. The state space the explorer covers grows by the positions. [Open measurements](15-open-measurements.md) names the query that sizes this for each adopter before it moves.

## Tested against itself

- The library kernel for publication, with the mutant that omits the sync of the data: red at a power loss after the rename. The mutants that omit the directory sync and that rename before writing: each red or shown equivalent.
- The five planted kernel faults and the two planted order faults of the trial, with the order now in the kernel: all seven red by exploring.
- The planted race of the bake-off: red with no assumption; with the assumption, counted, and the excluded run recorded.
- A kernel that does nothing: red by progress. A kernel that cannot be got going after some pair of crashes: red by progress from that state.
- A bound of one command, or of one crash: an error.
- A product function that calls a door; a `main` with a loop or a second effect; a product capability whose `perform` makes two calls in sequence or retries: each red by Rule I.
- A contradictory assumption; an unused assumption: each an error.
- The weakened property of the bake-off (one disjunct that makes it true of every state, one conjunct taken from the invariant, a fault planted in a decision): red twice, because the invariant has no configuration in which it fails and because no mutant of the decision breaks any claim.
- A hand-written model that joins two real operations into one step: red in replay at the first injected move between them ([#407](https://github.com/tauten-dev/tauten/issues/407) is this fault in the machine library of 2.x).
- Replay: a model that allows less than the real file system does must fail conformance. A world claim with no replay record in the run: not tied, so not satisfied at tiers c and d.

## Cost

Measured in the trial, on a reduced world (one link, no kept files): every sequence to depth 8, 1.48 million states, 7.4 s, by breadth-first search with hashing; each planted kernel fault found within 1.2 s. Replay: 0.2 to 0.6 s per sequence. So exploring at the required shape is tier b; a replay smoke set is tier c; the full replay set is tier d, spread over jobs. **Not measured:** how far exploring reaches on the full default world, in which other programs may change any entry. [Part 12](12-tiers-and-cost.md).

## Limits

The model's truth, and each assumption's; a rewritten directory is not a power loss; failures cannot be forced in replay; quiet progress only; one request at a time; one process. Wiki page, 5.8.

## If the author does not use it

There is no other way to perform an effect. A function that calls the file system is red. A kernel without an invariant and a progress claim is red at the first build.
