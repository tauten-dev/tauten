<!-- converted -->
# 3 Constructs

Map: [3.0](../3.0.md). Definitions and statements: [wiki page 3](../../wiki/3.0/3.0-03-Constructs.md). This page says how they will be built, what it costs, and what is open.

**In short.** A construct is a type with an invariant and a few functions of its own that make or change a value. One rule over the facts looks for any other way, and it is the same rule for every construct. The macros do no checking that the rule could do.

## What 2.x has, and what failed

2.x has all six constructs: the refined type, the capabilities, the obligation, the brand, the pool, and the staged write. Several had a type and no check (brand, staged write), and two had a proof and no rule (pool, cell).

| Fault | What was open | In 3.0 |
|---|---|---|
| [#333](https://github.com/tauten-dev/tauten/issues/333), [#387](https://github.com/tauten-dev/tauten/issues/387), [#389](https://github.com/tauten-dev/tauten/issues/389) | a derive, a false clone, a dropped `pub`: a macro sees only its own tokens | the rule reads what was compiled, whoever wrote it |
| [#368](https://github.com/tauten-dev/tauten/issues/368) | a value made or changed beside the constructor | refused in every body of the crate, constants included |
| [#336](https://github.com/tauten-dev/tauten/issues/336) | a cell inside a refined value | every part is data |
| [#388](https://github.com/tauten-dev/tauten/issues/388), [#369](https://github.com/tauten-dev/tauten/issues/369) | what the predicate means depended on the names in scope and on the build | functions are known by identity, and the predicate may only compute |
| [#379](https://github.com/tauten-dev/tauten/issues/379) | a crate that takes the name of tauten | the library is known by its package |
| [#367](https://github.com/tauten-dev/tauten/issues/367) | two vectors with one brand | the vector holds its token |
| [#273](https://github.com/tauten-dev/tauten/issues/273), [#339](https://github.com/tauten-dev/tauten/issues/339) | a handle or a stamp accepted by an issuer that did not issue it | [part 4](04-laws.md) |
| [#361](https://github.com/tauten-dev/tauten/issues/361) | production code that makes a fake of a test | the fakes are in a crate of their own, and a unit that is no test may not depend on it |

Decisions, with reasons:

1. **Everything that is not the construct's own is refused.** The first rule listed the ways to make a value, and the traits that are allowed. Programs found a way beside each list. Now there is one question for every body of the crate.
2. **Origin, and not a name or an attribute.** The compiler records which macro wrote a function. Names and the mark for derived code can be written by anybody.
3. **No analysis of borrows.** Whether a loan gets out is decided from the types of a function. Whether an obligation ends is read from the drops that the compiler itself places. Where neither gives an answer, the rule refuses.
4. **Losing an obligation is the default.** The rule asks for a place that has it next, and does not list ways to lose it.
5. **Rule B only where values enter.** Measured on one honest tool, the wide rule forced ten wrapper types, and eight of them said nothing.

## Interface

A refined type, as a product writes it:

<!-- code sketch/batch/src/types.rs#KeyId -->

```rust
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
#[tauten::refined(is_key)]
pub struct KeyId(String);
```

<!-- end -->

The macro writes `try_new`, `get` and `into_inner`. For numbers, truth values and characters it also writes `lit`, which tries the predicate while the product compiles. For text, `text!` does the same.

The brand and the obligation exist as programs of the corpus so far, `c-brand-kept` and `c-oblig-kept`. They have the shape that the macros have to produce:

<!-- code attacks/corpus/c-brand-kept/src/main.rs#BrandedVec -->

```rust
pub struct BrandedVec<'b, X> {
    items: Vec<X>,
    _brand: Brand<'b>,
}
```

<!-- end -->

<!-- code attacks/corpus/c-brand-kept/src/main.rs#BrandedVec::push -->

```rust
pub fn push(&mut self, x: X) -> Id<'b> {
    let id = Id(self.items.len(), PhantomData);
    self.items.push(x);
    id
}
```

<!-- end -->

The index is computed before the vector is changed. Written the other way round, the subtraction could panic while the vector is open, and the rule refuses it.

For an obligation the macro writes the `Drop`, and takes the names of the finishers. The `Drop` may be empty. It is there so that the compiler keeps the places where a value ends.

The library has one table for all constructs: the type, its introduction forms, its operations, and which of its parameters the invariant does not speak about. The rule, its messages and the documentation are made from this table.

## The rule

| Question | Read from |
|---|---|
| who makes or changes a value | the compiled form of every body of the crate, before any type argument is filled in, with the values that the compiler computes ahead |
| who wrote a function | the record of macro expansion that the compiler keeps with every token |
| can it be seen or stopped while it is open | the blocks after the first change, and the effects of page 2 for each call in them |
| can a loan get out | the types of the signature, and list 2 |
| can drop code look at it while it is open | the drops after the first change, and whether the type that ends there has drop code |
| where does an obligation end | the drops in the compiled form after the compiler has worked out what was moved |
| what does a generic function hold | the same form with the type arguments filled in, for every use; an associated type is then the type it stands for |
| does a finisher finish | nothing in the types. It is an assumption with the name of the finisher, and is counted (T23), until evidence shows what the finisher has to establish. A law about its answer does not remove it |
| can a panic pass there | the edges for panics in the compiled form, each kept only if what stands before it can panic |
| does a panic end the program | the options of the unit |
| may one lifetime stand for another | the variance that the compiler computes for each parameter |
| where do values enter | the associated types of the library's traits, the type arguments of its reading function, and what the crate exports |

The prototype is in `attacks/probe/src/rules/`: `constructs/closure.rs`, `obligations/loss.rs`, `boundary/enters.rs`. It reads the form before optimisation.

Two facts are missing for a wider rule, and the rule is strict in their place. Which borrow is live where is known inside the compiler, and the form that the reader gets no longer has it. And a list of obligations that is empty has the same type as a full one.

## Tested against itself

- Each condition is a line of `attacks/conditions.tsv`. `attacks/conditions.sh` turns each round alone, and writes which program notices. `attacks/run.sh` compares this in every run.

<!-- stmt conditions.tried -->

**conditions.tried** (open). 3.5: that every condition of this page, and of the form of a law on page 4, matters, as far as `attacks/conditions.sh` can show. conditions: 50 tried, 4 shadowed, 0 untried. standard library: 16 tried, 0 shadowed, 0 untried. Settled by a program for each shadowed condition that only this condition refuses. [#445](https://github.com/tauten-dev/tauten/issues/445).

<!-- end -->

- The programs are in the families `b`, `c` and `s` of `attacks/`. Each breaks the promise in a run that can be watched, or is code that has to pass. Of the second kind are `c-closed-operation`, `c-kept-in-a-list`, `c-brand-kept`, `c-oblig-kept`, `b-named-everywhere`, `s-mem-swap`.
- Planned with the tool: a crate that is called tauten and is not, and a dependency under another name in the manifest. The first is not recognised, and the second works.
- Planned: add any implementation that makes a value to a construct. The run has to go red.

## Cost

Tier a. Each body of a crate is read once for each construct that the crate defines. The effects of the calls are those of page 2, and are there already. Time was not measured.

## The library under its own rule

`spec/3.0/sketch/closed/check.sh` asks the rule about what the library writes, and about what it wrote before:

<!-- out sketch/closed/expected.txt -->

```text
may anything but a type's own functions make or change a value, and can one of these stop half way:
  the vector with a brand, before: not closed: stops-while-open
  the vector with a brand, now: closed
  a refined type that is data, before: not closed: made
  a refined type that is data, now: closed
```

<!-- end -->

The vector counted after the change, where a subtraction can stop. Now it counts first. The derive of `Data` built the copy of a refined type itself. Now the copy goes through the constructor, so no line for it is needed in the table of constructs, and no condition on the parts: a part whose copy is another value is refused by the predicate. The copy can then stop with a panic. Only the explorer copies, and no product does.

## Open

| What | What would settle it |
|---|---|
| each function of a construct keeps the invariant | a law for each, shown by an engine |
| the table of constructs, and the macros for the obligation and the brand | the library crate |
| how a list of obligations ends, and a rollback | a collection of the library, and a declaration on the type |
| obligations across crates | the same question in every crate that is given one |
| whether a crate is published | the reader takes it from `cargo metadata` |
| a raw value that has nothing to be said about it | a type of the library, or a count in place of a refusal |
| how many right programs are refused | run the rule over the first products, and count |

## Limits

One build configuration. Trusted dependencies. The invariant is the author's. Wiki page, 3.6.

## If the author does not use it

A bare number, text or collection in a command, an event or an answer is red, and the message shows the refined type with the type of the field filled in.
