# 8 Derive and compare

Map: [3.0](../3.0.md). Exact definitions: [wiki page 8](../../wiki/3.0/3.0-08-Derive-and-compare.md).

**Defined as.** Every tracked file that is not compiled Rust is generated from the Rust, or tied to it by a check that is also run on a parted copy and must fail there, or counted as not tied. The charter's objectives are a machine-readable file; every objective has a promise-level claim that names it.

## What 2.x has, and what failed

2.x has documents, rule lists, skill texts, a relational model, Lean models and build definitions written by hand beside the code, and a few checks that compare some of them.

| Fault | Cause |
|---|---|
| [#363](https://github.com/tauten-dev/tauten/issues/363), [#305](https://github.com/tauten-dev/tauten/issues/305) | nine documents disagree with the code on lists, counts, versions, names |
| [#302](https://github.com/tauten-dev/tauten/issues/302) | no single list of rules |
| [#306](https://github.com/tauten-dev/tauten/issues/306) | the proof toolchain could not be rebuilt from the repository; named by tag in places |
| [#397](https://github.com/tauten-dev/tauten/issues/397) | derived files deleted before their replacement was complete |
| hand-written Lean models in seven products | a second source, tied to the Rust by nothing |
| a check of the build definition returned success when disabled | a tie never seen to fail |

Change to the draft spine: **a tie must be seen to fail.** The draft had "tied by a check". A check that passes says nothing until the same check has failed on a copy where the two were parted; that is run every time.

## Interface

```toml
# tauten.toml — each entry moves a file out of the default state "not tied"
[[generated]]
file = "docs/RULES.md"
by = "rules-table"                       # a generator registered in tauten or in a kernel crate of the product

[[tied]]
file = "models/charter.als"
check = "replay-model-instances"         # a check registered the same way
parting = { negate_fact = "<the name of one fact of the model>" }
```

```rust
pub trait Generator { fn id(&self) -> &'static str; fn generate(&self, tree: &TreeView) -> Vec<u8>; }
pub trait Tie       { fn id(&self) -> &'static str; fn holds(&self, tree: &TreeView) -> bool;
                      fn part(&self, tree: &TreeView, how: &Parting) -> TreeView; }
```

Generated blocks inside a document are delimited by a marker line naming the generator. Derived files are written to a temporary name and renamed ([#397](https://github.com/tauten-dev/tauten/issues/397)), through tauten's own staged write.

The charter:

```toml
# charter.toml
[[objective]]
id = "O1"
text = "A green result means every claim it lists was checked at the strength it prints."
```

## Tested against itself

- Each generator: change its input; the committed output must be reported stale.
- Each tie: a tie whose parted copy still passes is an error (planted: a tie with an empty check).
- A new file of each kind added with no entry: listed as not tied, count + 1.
- An objective with no claim: red. A changed sentence: incomparable.
- tauten's own documents contain no list, count, version or name outside a generated block: a rule over tauten's own tree, with planted text.

## Cost

Tier a for generated files (the generators are pure functions of the facts and the manifest). Ties run at the tier of their check: replaying a model's instances is tier d.

## Limits

Prose is not tied; a tie detects its parting only; the meaning of an objective against its claim is read by the owner. Wiki page, 8.6.

## If the author does not use it

A new document, script or model is "not tied" and raises the count by one. Nothing is red, and nothing is silent.
