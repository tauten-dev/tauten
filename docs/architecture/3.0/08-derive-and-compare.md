<!-- converted -->
# 8 Derive and compare

Map: [3.0](../3.0.md). Exact definitions and statements: [wiki page 8](../../wiki/3.0/3.0-08-Derive-and-compare.md).

**In short.** Every tracked file that is not compiled Rust is in one of three states. It is generated from the Rust; or it is tied to it by a check that is also run on parted copies and has to fail there; or it is counted as not tied. The objectives of the charter are a file that a program reads, and each has a promise-level claim that names it.

## What 2.x has, and what failed

2.x has documents, lists of rules, texts for agents, a relational model, Lean models and build definitions, all written by hand beside the code. A few checks compare some of them.

| Fault | Cause |
|---|---|
| [#363](https://github.com/tauten-dev/tauten/issues/363), [#305](https://github.com/tauten-dev/tauten/issues/305) | nine documents disagree with the code on lists, counts, versions, names |
| [#302](https://github.com/tauten-dev/tauten/issues/302) | no single list of rules |
| [#306](https://github.com/tauten-dev/tauten/issues/306) | the proof toolchain could not be rebuilt from the repository; named by tag in places |
| [#397](https://github.com/tauten-dev/tauten/issues/397) | derived files deleted before their replacement was complete |
| hand-written Lean models in seven products | a second source, tied to the Rust by nothing |
| a check of the build definition returned success when disabled | a tie never seen to fail |

## How it will be built

Two lists in `tauten.toml` move a file out of the default state:

```toml
[[generated]]
file = "docs/RULES.md"
by = "rules-table"                 # a generator registered in tauten, or in a kernel crate of the product

[[tied]]
file = "models/charter.als"
check = "replay-model-instances"   # a tie registered the same way
```

A tie does not name its parting here. An earlier form had such a field, and then the author of a tie could choose the one change that it sees.

**A generator** is a pure function from a view of the tree to bytes. The view holds the Rust and the files that were generated before it, in the order of the list. If it asks for any other file, the run has an error. So two files cannot generate each other.

**A tie** is a kernel. It has three parts: a reader of the Rust, a reader of the file, and the comparison, which is equality and is written once, in tauten. A tie that has to run a program, such as a build of an image, returns a request for it, as every kernel does. It starts nothing itself. So its runs can be replayed and explored like those of any other kernel.

**Partings** are made by tauten from a fixed list of operators. Some work on lines of text. Others work on what a reader took out: drop an item, exchange two, change a number, rename. The same operator applied to both sides gives the coordinated change that a tie has to accept. For a tie whose two sides have no common operator, the author gives one pair of trees that were changed together. That pair is committed, and read by a person. The result prints the operators tried, those seen, and the survivors by name.

**Generated blocks** in a document stand between two marker lines that name the generator. Derived files are published by the library's own request for it, so a stopped run leaves the old file or the new one ([#397](https://github.com/tauten-dev/tauten/issues/397)).

**Definitions in Lean.** The statement is written by hand and committed. The Lean form of the Rust function is generated in each run, by the translator, from the same features, target and options as the shipped unit. The record names them. The function that makes the arguments from files is in the kernel crate too. It is tried from files to result, and not only from values to result.

The charter:

```toml
[[objective]]
id = "O1"
text = "A green result means every claim it lists was checked at the strength it prints."
```

**The word of a result.** The adapter of an engine lists the files that its input was made from. The program that prints the result takes the word from the evidence and from that list together, by the function of wiki 8.5. No other place prints "verified".

## Tested against itself

What is checked now, in Lean:

- a tie of the form "two readers and equality" passes exactly when the two agree (row tie.exact);
- a check that is seen to do all four things does not look at each side by itself (row tie.both-sides);
- the checks that got through the earlier forms: two copies that generate each other, a file compared with itself, two saved copies, and a parting chosen by the author;
- a label stands only over files that are tied (row word.tied), and the label of the evidence alone, which says "verified" over any text, is kept as the control.

What will be checked on the built tool:

- For each generator, change its input. The committed output is reported as stale.
- Planted ties, each of which must be refused: one with an empty check; one that compares the file with a saved copy; one with two saved copies; one that sees a single line only, whose strength has to show it.
- A generator that reads a file which comes after it: an error.
- A new file of each kind with no entry: not tied, and the count rises by 1.
- A claim shown against a world whose tie was taken away: the word "verified" goes, and the file is named.
- An objective without a claim is red. A changed sentence is incomparable.
- tauten's own documents hold no list, count, version or name outside a generated block: a rule over tauten's own tree, with planted text.

## What is open

- **The list of operators** (row partings-on-a-list). It decides what the strength of a tie is worth.
- **That the shipped function is the one that was translated** (row extraction-bound).

## Cost

Tier a for generated files, since generators are pure functions of the facts and the manifest. A tie runs at the tier of its check, and once more for each parting. For text that is cheap. For a tie that builds an image or replays a model it is not, and it runs at tier d with few partings. The number is printed.

## Limits

Prose is not tied. A tie is known to see what it was tried on and no more. Two readers that are wrong in the same way are not found. The meaning of an objective against its claim is read by the owner. Wiki page, 8.7.

## If the author does not use it

A new document, script or model is "not tied" and raises the count by 1. Nothing is red, and nothing is silent.
