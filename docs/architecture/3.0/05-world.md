<!-- converted -->
# 5 World as code

Map: [3.0](../3.0.md). Exact definitions: [wiki page 5](../../wiki/3.0/3.0-05-World.md), on the model of [page 0](../../wiki/3.0/3.0-00-Model.md). The status of each statement is at the end of those pages.

**Defined as.** The kernel decides the order of all effects: it returns one request at a time and receives the answer. The shell is tauten's interpreter of a fixed vocabulary, and the main function is one call. The world is Rust, assembled from tauten's models of those requests, hostile by default, with durability in its vocabulary. The composition is fixed: others may move between any two requests, a kill or a power loss may fall anywhere, and any command may follow. A product narrows the world only by counted assumptions. Every kernel owes an invariant, that it comes to rest, and a goal. They are explored at least over "command, crash, any command, crash, any command". A claim counts only when the same run replayed it on the built program.

## What 2.x has, and what failed

2.x has `Machine` and `WorldDriver` traits with no check behind them, failure points for tests of the staged write, and a Lean library in which each product writes its world by hand (136 rows of hand-written model across seven products).

| Fault or finding | Cause |
|---|---|
| [#372](https://github.com/tauten-dev/tauten/issues/372) | the hand-written world was stricter than the code |
| a planted race found by no tool | the composition joined "deliver, decide, act" in one step |
| a false assumption makes every tool green | an assumption was a line inside a model, not a counted thing |
| [#373](https://github.com/tauten-dev/tauten/issues/373) | safety without progress is satisfied by refusing |
| exploring the kernel needed a 268-line hand copy of the order of effects, wrong where the product was | the shell held the order (world trial of 1 January 2027) |
| a statement about power loss that was true because of how the world was written | the hand-written world made several writes durable in one step |
| crash tests reached none of the runs in which exploring and replay found disagreements | they cut one command, starting from a fully durable state |
| the harness tying world to program was 383 lines, mostly specific to the product | no fixed vocabulary of effects |

The trial's verdict on "can the world be code" was "partly", because of the copy. The first change below removes the copy.

## Changes to the draft spine

1. **The order of effects is kernel, by Rule I.** The step returns one action: a request, wait, or exit. No product function performs an effect.
2. **The composition is tauten's.** Six rules. A product cannot leave out the race, the kill or the power loss.
3. **A request can be several moves.** Writing bytes is one move for each part, so a crash can fall inside.
4. **The default world is derived** from the models of the requests. An abstract world, written by hand, is for cost only, and its reading is owed.
5. **Durability is the world's vocabulary.** Every change is pending until a sync of its object. The product has no say, and no assumption may touch it.
6. **Claims read a history**, folded over what the kernel was told and did.
7. **Progress is two claims**, coming to rest and a goal for each input, from every reachable configuration. A kernel that waits owes more, and above all that what is begun is carried to its end: every event that it needs is one that the wait asks for, and that it is finished rests on those events being delivered. The goals read what the caller sees, so the status at the end and not the state inside.
8. **An assumption has to be seen to matter**, by a committed run.
9. **Tied only when replayed in the same run**, against the harness's own log of what is pending.

## Interface

The interfaces compile in `spec/3.0/sketch/iface`. The vocabulary:

<!-- code sketch/iface/src/design/request.rs#Request -->

```rust
/// Each is answered before the kernel takes its next step, and none can take for ever: what has no bound is a start,
/// answered at once, and an event that may never come.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Request {
    Read { dir: Slot, path: RelPath },
    List { dir: Slot, path: RelPath },
    /// The file as a whole, durable once answered `Done`: `publication`, four requests. There is no request that
    /// writes a destination in place.
    Publish(Publish),
    /// Durable once answered, and also when the answer is `Exists`: `publication`, two requests.
    CreateDir { dir: Slot, path: RelPath },
    /// Adds to a file, which it makes if there is none. Visible to others once answered, and not durable.
    Append { dir: Slot, path: RelPath, bytes: Vec<u8> },
    /// Not durable.
    Remove { dir: Slot, path: RelPath },
    /// An empty directory only. Not durable.
    RemoveDir { dir: Slot, path: RelPath },
    /// A new root inside one that is open, with the same rights.
    OpenBelow { slot: Slot, dir: Slot, path: RelPath },
    Print { to: Stream, text: String },
    EnterRaw,
    LeaveRaw,
    Draw(String),
    /// Answered at once; its end is [`RawEvent::ChildEnded`].
    Spawn { program: Slot, args: Vec<String> },
    Send { child: Child, order: Order },
    /// Answered at once; each tick is an event.
    TickEvery(Ticks),
    Now,
    Random,
}
```

<!-- end -->

What each one may answer, and whether it has a model, is in the table on [wiki page 5](../../wiki/3.0/3.0-05-World.md) 5.2. A wait has a deadline unless it listens to the user:

<!-- code sketch/iface/src/design/request.rs#Wait -->

```rust
/// A wait names the events that end it. One that leaves out the user's input has a deadline, by construction.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Wait { events: BTreeSet<Kind>, deadline: Option<Ticks> }
```

<!-- end -->

The primitive requests of the library kernels are no part of the product's vocabulary:

<!-- code sketch/iface/src/design/publication.rs#Step -->

```rust
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Step {
    /// Makes a file that was not there and writes it. `Exists` when the name is taken, by a file of any kind, and then
    /// nothing was touched. So after `Done` the file is a new one: no name left by an earlier run, and no rename of it
    /// that is still pending, leads to it.
    WriteNew { dir: Slot, path: RelPath, bytes: Vec<u8> },
    SyncData { dir: Slot, path: RelPath },
    Rename { dir: Slot, from: RelPath, to: RelPath },
    MakeDir { dir: Slot, path: RelPath },
    /// The entries of one directory.
    SyncEntries { dir: Slot, path: RelPath },
}
```

<!-- end -->

`WriteNew` is the request that makes a file exclusively. Its meaning in the model:

- **Done**: the file did not exist before. It has the bytes, and nothing of it is durable yet.
- **Exists**: the name was taken, by an entry of any kind, and nothing was changed.
- **Failed**: the file may be there, with any first part of the bytes.

Each request of the library has these parts, kept together. One without all of them does not get into the library:

| Part | What it is |
|---|---|
| the real operation | one operation on the system, or several when the model has every state between them |
| the model | what each move may do, never nothing; for storage, which object each change belongs to |
| what others may do | every change that the types permit |
| the reading | from a sandbox and the harness's log to the set of model states that agree |
| the writing | from a model state to a sandbox |
| what it leaves out | a list that is printed with every claim |

A product supplies its kernel and its claims. The explorer and the harness are the same for all.

## How the explorer works

The sketch `spec/3.0/sketch/publish` is a small one. What it taught:

1. Keep the history beside the configuration, and make both part of what is hashed. Then a claim about the past is a plain check.
2. Count commands, crashes and moves of others. Follow the kernel without counting.
3. A failure has two forms: nothing happened, or it happened and was reported as failed. Explore both.
4. Report the kinds of point at which a crash fell, out of all there are, and the number of runs cut short. That is how the required shape is checked.
5. Compute what a power loss leaves once for each world and not for each configuration. In the sketch this took the run from minutes to about 20 s.

<!-- out sketch/expected/publish.txt#now: the kernel -->

```text
now: the kernel                  P1 holds       P2 holds       P3 holds       P4 holds  configurations 554518, worlds 12991
```

<!-- end -->

<!-- out sketch/expected/publish.txt#now: required shape: -->

```text
now: required shape: a crash at 20 of 20 kinds of point in the first command, at 20 in the second; a third command ran to its end: true; runs cut short: 0
```

<!-- end -->

<!-- out sketch/expected/publish.txt#now: rest: -->

```text
now: rest: from each of 554518 configurations the longest quiet run has 16 transitions
```

<!-- end -->

## What a product's own capability is

A product that needs something tauten lacks, such as a foreign library, writes the parts of the table above itself. It is a counted relaxation. Its real operation must satisfy I4. Its model is a piece of world written by hand, and only replay ties it.

## What this costs an adopter

A shell that sequences effects today is rewritten. Each position in a sequence becomes a value of the kernel's state, each reaction to a failed request a branch of the step. For the protocol of the trial that is about the 268 lines that the copy took. Effects run one at a time. [Open measurements](15-open-measurements.md) names the query that sizes this for each adopter before it moves.

## Tested against itself

What runs today, in `spec/3.0`:

- the publishing kernel over the required shape, with ten wrong versions, each rejected by the claims named for it;
- the first design of that kernel and of its claim, kept as controls: "old or new" breaks after 9 moves, and after 11 without a crash;
- a start with the pending rename of something else, in both directions, and a start in which both names are one file;
- in Lean: a kernel that reads for ever after one disturbance, one that ignores everything, one that gives its command up, one that hands an obligation back for ever. Each passes the older claims and fails the present one.

What the implementation has to add:

- the five planted kernel faults and the two planted order faults of the trial, with the order now in the kernel: all seven red by exploring;
- the planted race of the bake-off: red with no assumption; with it, counted, and the excluded run recorded;
- a bound of one command or of one crash, and a run that was cut short: each an error;
- a product function that calls a door; a main function with a second call; a capability of a product that makes two calls in a row, or tries again: each red by Rule I;
- an assumption that leaves no start or no answer, one that touches the power loss, one that is unused: each an error;
- the weakened property of the bake-off: red twice, because it has no configuration in which it fails, and because no mutant of the decision breaks it;
- a model that joins two real operations in one step: red in replay at the first move injected between them ([#407](https://github.com/tauten-dev/tauten/issues/407) is this fault in 2.x);
- a model that allows less than the real file system does: it must fail to conform;
- a claim with no replay record in the run: not tied, so not satisfied at tiers c and d.

## Cost

Measured in the trial, on a reduced world with one link and no kept files: every sequence to depth 8, 1.48 million states, 7.4 s. Each planted kernel fault was found within 1.2 s. Replay: 0.2 to 0.6 s for a sequence. Measured in the sketch, with failures on and two names in one directory: 554,518 configurations, the whole run about 20 s. So exploring at the required shape is tier b, a small replay set tier c, and the full one tier d, spread over jobs ([part 12](12-tiers-and-cost.md)).

## Open

| Question | What would settle it |
|---|---|
| the requests and events without a model | a model for each, and runs on a real host that it allows |
| whether Rule I sees every effect | the four programs that break it, stopped by the rules for effects |
| how far the explorer reaches when other programs may change any entry | measuring it on that world |
| a failed sync that drops what was pending | adding that outcome to the model, and the kernels that sync twice as controls |
| a file left by a killed publication | a rule that tells it from the file of a publisher at work |
| promises about real time | a form of claim in which only the tick moves the clock |
| how large the set of states becomes that the harness holds in replay | the first harness, on the runs of the sketch |

## Limits

The model's truth, and each assumption's. A rewritten directory is not a power loss. Failures cannot be forced in replay. Progress is claimed only for a world that leaves the product in peace. A failed publication does not say which content is there. One request at a time, one process. Wiki page, 5.8.

## If the author does not use it

There is no other way to perform an effect. A function that calls the file system is red. A kernel without an invariant and a goal is red at the first build.
