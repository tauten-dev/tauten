# 2 Effects as a lattice

Map: [3.0](../3.0.md). Exact definitions: [wiki page 2](../../wiki/3.0/3.0-02-Effects.md).

**Defined as.** Each function instance gets the set of effect kinds it can cause, as the least fixed point over the instance graph. Each crate has a budget, empty by default. `unknown` is a kind that no budget can contain.

## What 2.x has, and what failed

2.x has a bit mask per function, a proved kernel function `propagate`, a catalog, and budgets per component in a configuration file. What failed:

| Fault | Cause | In 3.0 |
|---|---|---|
| [#300](https://github.com/tauten-dev/tauten/issues/300) | the shipped theorem said only "no own effect is lost" | the law is exactness (E1); five wrong algorithms are its killing witnesses |
| [#318](https://github.com/tauten-dev/tauten/issues/318) | effects through a function passed by name, a trait object, a type argument, `Drop`, a static initializer were not followed | instances, drop calls, `reify`/`indirect`, `static` edges |
| [#276](https://github.com/tauten-dev/tauten/issues/276), [#304](https://github.com/tauten-dev/tauten/issues/304) | an unknown callee counted as "no effect" | `unknown`, in no budget |
| [#364](https://github.com/tauten-dev/tauten/issues/364) | a write through a capability was not the caller's effect | a write is a request the kernel returns; no product function performs it |
| [#340](https://github.com/tauten-dev/tauten/issues/340), [#341](https://github.com/tauten-dev/tauten/issues/341) | panics were a separate syntactic rule | `panic` is a kind; arithmetic, division, standard functions and functions passed by name go through the same fixed point |
| [#354](https://github.com/tauten-dev/tauten/issues/354) | interior mutability in code treated as pure | `state`, and kernel shape |
| [#348](https://github.com/tauten-dev/tauten/issues/348) | a finding labelled "enforced" on evidence that was a heuristic | a rule's evidence is `analysed`, printed with E3's hypotheses |

Changes to the draft spine, with reasons:

1. **Instances, not functions.** A generic function has no effect set until its type arguments are known; `fn apply<F: Fn()>(f: F)` does whatever `F` does. The compiler resolves this, so the graph is over instances.
2. **Two more kinds, `state` and `panic`.** Without `state`, "pure" would admit a global counter. With `panic`, six separate 2.x rules become one.
3. **No product function performs an effect.** The draft had a budget per layer, with a shell layer allowed its effects. A trial showed that a shell which holds the order of effects needs a hand copy of that order to be explored ([part 5](05-world.md)). So an effect is a request the kernel returns, doors are called only by tauten's interpreter, and a non-empty budget exists only for a capability a product defines itself. `panic` is not a budget matter; it is the claim "returns".
4. **Purity needs kernel shape and checked overflow**, not only an empty set (E4). Each condition has a counterexample without it.
5. **The fixed point's theorem is exactness**, and it is proved; soundness against running code (E3) is an argument with named hypotheses, and is printed as such.

## Interface

```rust
// tauten-effects (a kernel crate: empty budget)
pub struct Kinds(u16);                                        // a set of the kinds of the wiki page, 2.1
pub struct Edge { pub from: u32, pub to: u32 }
pub fn propagate(own: &[Kinds], edges: &[Edge]) -> Vec<Kinds>;   // carried from 2.x with its exactness proof
pub fn over_budget(eff: Kinds, budget: Kinds) -> Kinds;          // the kinds outside the budget
```

The catalog lives in tauten's repository, one entry per function:

```toml
[[function]]
path = "std::fs::read_to_string"     # resolved by the compiler when loaded; unresolved is an error
effects = ["fs_read"]
calls_back = false
audited = "reads the file at the path; no other effect"
```

A product's policy file, `tauten.toml`, holds relaxations, the minimums and bounds, the ranking of the labels, and the file registrations of [part 8](08-derive-and-compare.md). Nothing in it can remove an obligation from code except a relaxation:

```toml
[[relax.budget]]
crate = "archive-sys"
allow = ["fs_read"]
reason = "own capability: wraps a foreign archive library"
```

A product may add catalog entries for its own foreign functions; each is a relaxation entry of its manifest.

The kind list is versioned with the schema. Splitting terminal control from `process` ([#275](https://github.com/tauten-dev/tauten/issues/275)) is one added kind.

## Tested against itself

- `propagate`: the proof; and the five wrong algorithms on the three-node input as committed witnesses.
- One planted crate per kind and per way of reaching it: direct call; through a generic argument; a closure; a function pointer; a trait object; a drop; a static initializer; a re-export; a callback handed to a catalogued function. Each must be red with the kind named; each has a control.
- `unknown`: an uncatalogued foreign call, inline assembly, a raw pointer read, a transmute; each red in a crate with the empty budget and in a crate with a widened budget.
- Catalog entries: each entry's function is called under a system-call tracer in tauten's own gate, and the calls seen must be within the entry's kinds.
- Purity: two planted kernel functions that differ on equal data (one through a global, one through a closure in an argument) must both be red.

## Cost

Tier a. The fixed point is linear in edges times the number of kinds per pass; 2.x runs it inside a gate of 54 to 62 s in total. For kernel-shape functions the closed world is the crate and its dependencies (lemma of wiki 10.4), so the check runs when the crate is compiled. For other functions the indirect-call targets are complete only at the binary, which is the last unit Cargo compiles.

## Limits

An upper bound, by kind and not by argument; `unsafe` is `unknown` or trusted; termination and allocation failure are outside. Wiki page, 2.9.

## If the author does not use it

A direct call to the file system in a crate nobody configured is red at the function, and the message shows the request to return from `step` instead.
