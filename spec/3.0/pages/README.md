# The pages and their sources

A page of the 3.0 design is words around blocks. `build.sh` fills the blocks from the sources and writes
[`STATUS.md`](../STATUS.md); `build.sh --check` writes nothing and fails when a file is not what it would write, when a
page says more than its status row, or when a row below is not right. Why, and what it does not see, is on
[wiki page 13](../../../docs/wiki/3.0/3.0-13-The-design-under-its-own-rules.md).

After two branches changed tables, `STATUS.md` and the pages that count statuses can conflict. They are generated: take
either side and run `build.sh`.

## Blocks

Each stands alone on its line. `build.sh` writes what belongs between it and `<!-- end -->`, and adds the end if it is missing.

| Block | Filled with |
|---|---|
| `<!-- stmt LABEL -->` | the statement: what a page may call it, its note, and the text of its sources |
| `<!-- code PATH#ITEM -->` | an item of a file that the checks compile, below `sketch/<member>/` or `attacks/corpus/<id>/`. `ITEM` is `Name`, `module::Name`, `Type::method`, `Trait::method` or `impl Trait for Type` |
| `<!-- out FILE#KEY -->` | the lines of a recorded output that begin with `KEY`, spaces counted as one; a line that ends in a colon brings its indented lines. Without `#KEY`, the whole file |
| `<!-- table FILE.tsv column, column -->` | the table, with those columns or all; `status/PNN.tsv` is shown as in `STATUS.md` |
| `<!-- table status/ -->` | the number of statements of each page by status |

Paths are below `spec/3.0/`.

A page that has the line `<!-- converted -->` obeys the rules below; any other page is listed as "not converted", and its
blocks are filled and compared all the same.

- No code block, formula, HTML or mathematical sign outside a block. On a page below `docs/architecture/`, fences of
  `text`, `toml` and `sh` are allowed.
- A sentence (or a row of a table) that says theorem, lemma, corollary or proposition names at least one label, and
  every label it names is `proved`. With "proved", "proven" or "proves", every label it names is `proved`; with
  "argued", `proved` or `argued`. `V1 to V6` names all six. A word in quotes or in code is no claim.
- A block of a `refuted` statement is an error.
- A sentence that says every, all, no, never, always or only carries one tag, inside the sentence:

  | Tag | Means |
  |---|---|
  | `<!-- on V3, V4 -->` | it rests on these rows. None may be `refuted`. If one is `open`, the sentence says "open"; if one is `assumed`, it says assume, assumed, assumes, assumption or trusted |
  | `<!-- aside -->` | it promises nothing of the design: an example, a measurement, a reason, what a word means, or how the pages are made |
  | `<!-- owed #12 -->` | it promises something that no row carries. `--check` lists it, and it is no error |

  A row of a table is read as its sentences, and the head of the table speaks for each of them. Words in quotes or code do
  not count, nor do "not every" and "at all", nor a section whose title has the word "limits". On a page below
  `docs/architecture/` a sentence without a tag is counted in `STATUS.md` and is no error. **This compares words with a
  status, and not meanings**: a tag that names the wrong row, or `aside` on a promise, passes.

A Rust snippet typed by hand on a page that is not converted is checked by `../sketch/check.sh`. Under `--strict` it
compiles as printed, or its fence says `rust,elided` and every place where something is left out shows `..` or `...`;
and it uses no name that only `../sketch/iface/src/named_only.rs` guesses.

## `status/PNN.tsv`

One file for each wiki page, columns separated by tabs, the header in the last comment line.

| Column | Holds |
|---|---|
| label | letters, digits, `.`, `-`, `'`; one row in all files together |
| status | `proved`, `refuted`, `argued`, `assumed`, `defined` or `open` |
| source | `-`, or a list separated by `; ` of `lean:NAME`, `attack:FAMILY=COUNT`, `attack:ID`, `run:FILE#KEY`, `code:PATH#ITEM`, `table:FILE`, `trusted:LABEL` (a row of `P09.tsv`) |
| statement | a hash of what the Lean names of the row say, or `-` when it has none |
| note | the section, a colon, the statement in words, and what there is to know |

| Status | Its sources |
|---|---|
| `proved` | Lean theorems only |
| `refuted` | a Lean theorem, an attack that broke it under the old rules, or a run |
| `argued` | attacks or runs; no named attack breaks it under the new rules, unless an `open` row names that attack by its id |
| `assumed` | a row of the trusted base |
| `defined` | a Lean definition, an item or a table |
| `open` | any, or none |

An attack that breaks a statement under the new rules is named, by id or by family, in a `refuted` or `open` row.

**The hash.** Lean computes it from the elaborated statement and every definition of the project that the statement
reaches; a proof, a comment or the name of a bound variable does not change it. When it changes, the row is red. Read the
statement, correct the row, then accept it: `./build.sh --pin V3`. It takes labels, ids and whole tables such as `P06`.

**An open row has an issue.** The note of an `open` row says what would settle it and names the issue, as `#12`; so does a
line of `../sketch/stops/decisions.tsv` that begins with `open:`. `--check --strict` lists those that do not, and is red.

## `witness/PNN.tsv`

A theorem says nothing where its hypotheses cannot hold together, and a goal that doing nothing meets is no goal. This
table names, for the rows of `status/PNN.tsv`, what shows that they are not empty. Columns: `label`, and `by`, a list
separated by `; `.

| Row | Needs | `by` |
|---|---|---|
| `proved`, and one of its theorems says "if" somewhere | a case for each such place | `case:THEOREM` |
| `defined`, and one of its definitions is a predicate | a wrong implementation that one of the predicates rejects, or the word that none is a goal | `rejects:IMPLEMENTATION=THEOREM`, or `no-goal` |

Lean says which rows these are: `../lean/check.sh` writes the shape of each statement to `lean/shapes/`, and nobody types it.

- **A place** is a "for all" with a premise, or over a type of which no value was found: before the conclusion, or inside
  it under `∧`, `↔`, `∀`, `∃`, `let`, the fields of a structure, and in one definition, of the project or of a library,
  that the conclusion uses. A place in a definition inside that definition is not asked for; `STATUS.md` counts the rows
  that have one.
- **What the reader cannot open is owed**, and never fine: a proposition with several constructors, or a definition by cases
  that says more in one case than in another. So is a theorem whose shape was not written down.
- **A case** is a theorem stated by `theorem t.case : case% t covering E`, or `case% t at 2 covering E` for the second
  place, in a module `PNNCases.lean` that imports `Shape`. Lean computes its statement from `t`: all hypotheses hold in one
  case, and there `E` holds too; and the conclusion of `t` fails in some other. Where a hypothesis is itself a "for all" or
  an "if", the case has to have something that it speaks of, so a list without members is none. `E` may use the names of the
  variables of `t`, and has to use one: it says what the case covers. An `E` that holds of every value covers nothing. `case% t fully covering E` is the same, and
  its statement also has what `covering E` leaves out: each hypothesis that stands inside a structure or a library's definition.
- **A rejection** is a theorem without hypotheses that says `¬ G ..`, alone, beside other things, or for all values, where
  `G` itself is a predicate of the row, and the named implementation is an argument of it: one that does nothing, always
  refuses, always accepts, or always fails. `¬ (G .. ∧ X)` is none. An implementation inside a pair or under another
  function gets a name of its own first.

A name that does not exist, and a case of another theorem, are errors. A row that is missing, or whose witness shows too
little, is counted in `STATUS.md`, listed with the reason by `--check --strict`, and red only there. What this does not see:
a place two definitions deep, whether `E` says enough, whether a case is a usual one, which arguments the named
implementation was given, and whether a row that says `no-goal` is right.

## `regress/PNN.tsv`

Everything that was ever shown against a statement, an interface or a program. No row is ever removed.

| kind | name | old | new, as required | the new outcome is observed when |
|---|---|---|---|---|
| `lean` | a theorem | `breaks` (it is a countermodel) or `rejected` (it rejects a wrong implementation) | `excluded` or `rejected` | it says who excludes it: `excluded by lean:NAME`, or `by run:FILE#KEY` |
| `attack` | an id | the column *old* of `attacks.d/` | an outcome of `attacks.d/`; `not-BREAKS`; or `stopped`: caught, refused or unknown | the column *new* agrees |
| `sketch` | a stop | `stuck` | `decided` | `sketch/stops/decisions.tsv` (columns `id`, `decision`) has a line for it that does not begin with `open:` |
| `run` | `FILE#KEY` | what the first such line says after the key | `kept` | always: the old outcome is the control |

The old outcome is checked in every run. A new outcome that nothing shows yet is counted, listed by `--check --strict`, and
red only there. The sixth column, `statement`, is the hash of the Lean names, as above. Every attack, every stop and every
Lean source of a `refuted` row needs a row here.

## Tests

`cargo test` here plants each fault in a small copy of the layout, `tests/fixture/`, and in a copy of the real files, and
expects red. `tests/lean.sh` plants faults in the Lean sources themselves and runs Lean.
