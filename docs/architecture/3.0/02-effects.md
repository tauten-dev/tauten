<!-- converted -->
# 2 Effects and the fragment

Map: [3.0](../3.0.md). Definitions and statements: [wiki page 2](../../wiki/3.0/3.0-02-Effects.md). This page says how they will be built, what it costs, and what is open.

**In short.** Each function instance gets the set of effect kinds it can cause, as the smallest solution over the graph of instances. Each crate has a budget, empty by default. Four lists say what the rules can judge. Everything else is `unknown`, a kind that no budget can hold.

## What 2.x has, and what failed

2.x has a bit mask for each function, a kernel function `propagate`, a catalog, and budgets in a configuration file.

| Fault | Cause | In 3.0 |
|---|---|---|
| [#300](https://github.com/tauten-dev/tauten/issues/300) | the shipped statement said only "no own effect is lost" | the law asks for equality (E1), and wrong algorithms are kept with it |
| [#318](https://github.com/tauten-dev/tauten/issues/318) | effects through a function passed by name, a trait object, a type argument, a drop or a static initializer were not followed | each is an edge |
| [#276](https://github.com/tauten-dev/tauten/issues/276), [#304](https://github.com/tauten-dev/tauten/issues/304) | an unknown callee counted as "no effect" | `unknown`, in no budget |
| [#364](https://github.com/tauten-dev/tauten/issues/364) | a write through a capability was not the caller's effect | a write is a request that the kernel returns |
| [#340](https://github.com/tauten-dev/tauten/issues/340), [#341](https://github.com/tauten-dev/tauten/issues/341) | panics were a separate rule over the source text | `panic` is a kind like the others |
| [#354](https://github.com/tauten-dev/tauten/issues/354) | cells in code that was treated as pure | `state`, and kernel shape |
| [#348](https://github.com/tauten-dev/tauten/issues/348) | a finding labelled "enforced" on evidence that was a guess | a rule's evidence is printed as `analysed`, with what it rests on |

Decisions, with reasons:

1. **Instances, and not functions.** What a generic function does depends on what fills its parameters.
2. **Lists of what is allowed.** The first version listed dangers, and 29 programs of the families `e4`, `i` and `l` broke it. A list of what is allowed fails on the safe side when the language grows.
3. **The kinds `state`, `panic` and `loops`.** Without `state`, a global counter is pure. With `panic`, six rules of 2.x become one. With `loops`, "returns" goes through every call.
4. **No function of a product performs an effect.** A shell that may perform effects also holds their order, and that order would have to be copied by hand to be explored ([part 5](05-world.md)).
5. **Purity needs more than an empty set.** It needs kernel shape and equal options as well. The corpus has a program for each condition.
6. **The library's own bodies are not judged.** Reading them construct by construct would call all of them `unknown`. The list of entries is trusted in their place, and its length is a number that we watch.

## What a kernel is

Decided on [#567](https://github.com/tauten-dev/tauten/issues/567), and checked by `cargo tauten check`. Each is red with the name.

- **A leaf.** It depends on the standard library and on other kernels of the same workspace that are judged in the same run, and on nothing else. It has no procedural macro and no build script, and neither has what it depends on.
- **Nothing of the place where it is built.** No call of `file!`, `line!`, `column!`, `module_path!`, `env!`, `option_env!`, `include!`, `include_str!` or `include_bytes!`, whatever macro wrote it and whatever name it has there. The compiler's table of expansions says which there were. `type_name` is on the list of functions as refused.
- **No open parameter**, neither on a function nor on a constant whose value depends on it. So a method that a trait gives by default, a method with a type parameter, and one of a type with a number are refused by name ([#608](https://github.com/tauten-dev/tauten/issues/608), [#609](https://github.com/tauten-dev/tauten/issues/609)). A constant that a trait declares and an implementation gives is the one of the implementation.

## The four lists

| List | File | Lines |
|---|---|---|
| constructs | `spec/3.0/fragment/constructs.tsv` | 122, of which 78 are allowed, some under a condition |
| types | `spec/3.0/fragment/types.tsv` | 29 kinds of the compiler, and 23 types of the standard library |
| entries | `spec/3.0/fragment/entries.tsv` | 196: 184 listed and 12 refused by name |
| items | `spec/3.0/fragment/items.tsv` | 12 |

`attacks/run.sh` compares the first two with the pinned compiler and fails when the compiler has a variant without a line, or a line has no variant. A control removes one line, and the comparison has to notice.

Beside them stands `spec/3.0/fragment/traits.tsv`: every trait whose implementation by a product the tool relies on, and how each is treated. A line that is checked elsewhere names the condition, the line, the run or the row that does it, and `attacks/lines.sh` is red when that is not there.

The last columns of the first, second and fourth list, and of the table of traits, say which program checks a line. `attacks/lines.sh` writes them, and `attacks/run.sh` compares them in every run. The probe turns the lines round while it compiles a program, so nothing is built again for a line. These are the counts; the two answers of a type count as two lines:

<!-- out fragment/lines.txt -->

```text
constructs: 58 tried, 28 shadowed, 36 untried
types: 79 tried, 2 shadowed, 23 untried
items: 7 tried, 0 shadowed, 5 untried
traits: 24 tried, 0 shadowed, 0 untried, 21 checked elsewhere
entries: 54 of 187 used by a program
```

<!-- end -->

An entry is keyed by the printed path of the function in this prototype. One path can stand for several definitions, as `std::cmp::impls::cmp` does for each number type. In the tool the path is resolved by the compiler when the list is loaded, a path that does not resolve is an error, and the key is the identity.

`attacks/reached.sh` measures what the kernels of the three example products use. This is its record:

<!-- out fragment/reached.txt#entries -->

```text
entries listed            187
entries refused by name   12
```

<!-- end -->

<!-- out fragment/reached.txt#reached -->

```text
reached by a kernel       226
```

<!-- end -->

<!-- out fragment/reached.txt#and not on the list -->

```text
  and not on the list     79
```

<!-- end -->

<!-- out fragment/reached.txt#tried -->

```text
tried by a program        54
```

<!-- end -->

<!-- out fragment/reached.txt#constructs -->

```text
constructs allowed        78
```

<!-- end -->

<!-- out fragment/reached.txt#used -->

```text
used by a kernel          59
used by a program         49
```

<!-- end -->

A product may add entries for its own foreign functions. Each is a relaxation of its policy.

## Interface

<!-- code sketch/iface/src/lib.rs#page02::Kinds -->

```rust
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Kinds(u16);
```

<!-- end -->

<!-- code sketch/iface/src/lib.rs#page02::Edge -->

```rust
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Edge { pub from: u32, pub to: u32 }
```

<!-- end -->

<!-- code sketch/iface/src/lib.rs#page02::propagate -->

```rust
pub fn propagate(own: &[Kinds], edges: &[Edge]) -> Vec<Kinds> { todo!() }
```

<!-- end -->

<!-- code sketch/iface/src/lib.rs#page02::over_budget -->

```rust
pub fn over_budget(eff: Kinds, budget: Kinds) -> Kinds { todo!() }
```

<!-- end -->

They are in `tauten-effects`, a kernel crate with an empty budget. `over_budget` gives the kinds outside the budget.

A product's policy file, `tauten.toml`, holds relaxations, minimums with the engines that each admits, bounds, and the file registrations of [part 8](08-derive-and-compare.md). Only a relaxation can remove an obligation:

```toml
[[relax.budget]]
crate = "archive-sys"
allow = ["fs_read"]
reason = "own capability: wraps a foreign archive library"
```

The list of kinds has the version of the schema. Splitting terminal control from `process` ([#275](https://github.com/tauten-dev/tauten/issues/275)) is one more kind.

## Tested against itself

- `propagate`: its law, and the wrong algorithms on the input with three functions.
- One planted crate for each kind and each way to reach it: a direct call, a generic argument, a closure, a function pointer, a function pointer in a constant, a trait object, a drop, a static initializer, a re-export, a callback handed to an entry. Each is red with the kind named, and has a control.
- `unknown`: a foreign call without an entry, inline assembly, a raw pointer, a transmute. Each is red with an empty budget and with a wide one.
- Entries: each function is called under a tracer of system calls, and the calls seen have to be within its line.
- `attacks/purity.sh`: each function of the family `e4` runs in two processes, with other addresses, other seeds, and equal inputs that were built in another way. It is red when a function that the rules accept gives two answers. Under the first rules it has to find `e4-hashmap-order` and `e4-ptr-order`, or it is red itself.

## Cost

Tier a. The passes are linear in the edges times the number of kinds. 2.x runs this inside a gate of 54 to 62 s in total. For functions of kernel shape the check runs when the crate is compiled. For others, the targets of calls through values are complete only at the binary, which is the last unit that Cargo compiles.

## Open

| What | What would settle it |
|---|---|
| lines that no program tries, and entries that are only read | a program for each line that Rust lets one write, a program for each entry, and the tracer |
| two of the three example kernels are not inside the fragment | the rule over the options of all units; a rule for `Box`; and a review of the functions that the kernel of the tool calls and the list does not have, or a kernel that does without them |
| floats as data | a decision on NaN and the two zeros, in a later version |

## Limits

An upper bound, by kind and not by argument. Code that uses `unsafe` is `unknown` or trusted. Wiki page, 2.9.

## If the author does not use it

A direct call to the file system in a crate that nobody configured is red at the function, and the message shows the request to return from `step` instead.
