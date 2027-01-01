---
rfc: "2027-01-01-referee-reads-models-through-alloys-parser"
title: "The Alloy referee reads models through Alloy's own parser"
status: accepted
implementation: partial
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/296"
milestone: "4 · World model and Alloy tooling"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: The Alloy referee reads models through Alloy's own parser

## Summary

`tools/alloy-referee/referee.py` measures whether the `check` commands of an
Alloy 6 model test anything. Everything it measures rests on how it reads
the model, and it reads the model with a tokenizer and a line and precedence
splitter written in Python. A review found that reader wrong in five ways,
a fix corrected those by hand, and the fix found more of the same kind.

This RFC replaces the reader, not the measurements:

1. A small Java program, `AlsTree.java`, runs against the same Alloy JAR
   that solves the commands. It calls Alloy's own lexer, parser and type
   checker and writes what they produced as one JSON document, the **tree
   file**: paragraphs, commands, every formula as a tree with exact
   character ranges, and what every name refers to.
2. The Python referee takes its clause inventory, its reference graph and
   its command list from the tree file. The tokenizer and splitter are
   deleted.
3. Mutants stay text. The referee replaces exact character ranges and
   leaves every other byte of the model as it was. Nothing is printed back
   from a tree.
4. Before the solver sees a generated file, the same program reads it back
   and the referee compares its tree with the tree it intended: the base
   tree with exactly the chosen clauses replaced. A file that differs is a
   tool error and is not run. This **tree check** replaces the
   parenthesised self-check, which costs solver runs and detects only splits
   that change a result.
5. On a machine where the program cannot run, the referee stops with a
   message that says what is missing. There is no fallback to the tokenizer.

tauten borrows rustc, Lean, Charon and Aeneas instead of rewriting them.
This does the same for Alloy's syntax.

## Motivation

The review of the first version found these wrong readings, each confirmed
by a run against Alloy:

- a comment inside a command's scope changed the scope that was run, so a
  falsifiable assert was reported as holding;
- the sequence operator `;` had the wrong precedence and was not counted as
  temporal;
- a quantifier whose body starts on the next line, and `not in` after a line
  break, were cut in two;
- a predicate that shares its name with a field, or with a library function
  called as `ord/next`, was renamed wrongly in the frozen copy of an assert;
- `always a => b` was read as `always (a => b)`.

All five are fixed on `main`. The fix added more rules of the same kind
(which word may end a line, which may start one, which operators bind
looser than `and`) and the README's "Limits" section lists what is still
not read: `and` beside `or` or an implication, `implies ... else`, a `let`
body without a bar, two formulas on one line, names resolved "by name and
scope, not by type". Each entry is a place where the reader guesses or
stays coarse, and a coarse clause hides a dead guard inside it.

Alloy already decides all of this. Its lexer and grammar are generated from
`Alloy.lex` and `Alloy.cup`, and its type checker resolves every name. The
open questions were whether that tree can be reached from a tool, whether
its source positions are good enough to edit text by, and what it costs.
A throwaway probe answered them (under "Evidence and tests").

## Behaviour

What a user of the referee notices:

- **A new requirement.** The referee needs the path of the Alloy JAR and a
  Java 17 or later runtime, and finds both beside the launcher it already
  uses. It also needs `AlsTree.java` compiled once: by a JDK if the machine
  has one, otherwise with `reader.py build --docker`. Without these it
  exits 2 and names what is missing. No JDK is needed at run time.
- **Finer clauses in three constructs.** Two formulas on one line, the
  operands of `;`, and the body of a `let` without a bar become clauses of
  their own, because Alloy's tree has them as separate conjuncts. Where
  this splits a paragraph, the ids of its clauses (`Paragraph#N`) change
  and allow-list entries for it must be renewed. On the probe's corpus
  this affects 7 of 1,550 clauses, which become 29. Everywhere else the
  clause boundaries are the same.
- **Names resolved by type.** A field and a predicate of one name, and
  overloaded predicates, are told apart as Alloy tells them apart.
- **The model's own commands are left in place.** The referee no longer
  blanks them; it appends its commands and selects them with
  `alloy exec -c 'referee_cmd_*'`.
- **Report.** `report.json` records, under `parser`, the JAR's SHA-256,
  Alloy's bundle version, the tree file's schema version and the number of
  names Alloy did not resolve. `tree_check` is `"ok"` in every report,
  because a failed check ends the run; the number of files goes to the log,
  since it depends on what was cached. `splitter_selfcheck` becomes
  `selfcheck`, with the frozen copies only. The tool `version` becomes
  `"4"` (`"3"` was used by a fix on `main` before this landed).
- **Exit codes** keep their meaning. Exit 2 now also covers a missing JVM,
  an unlisted JAR and a failed tree check.

What does not change: the kill matrix, the cores, the conjunct analysis,
the flags, the cache's key, the resource limits, and the rule that the referee
uses nothing the model's author supplies besides the model text.

## Proof obligations

None. The referee is a measurement aid outside the proved kernel; nothing in
`cargo tauten` calls it, and its flags are evidence for a reviewer, not
verdicts. No kernel function, theorem or mutant changes.

An RFC is still required: this adds a runtime component (a JVM program
against Alloy's internal classes), a file format (the tree file) and a
requirement an adopter can notice.

What stays tested and unproved, and how each part is tested:

| Part | Tested by |
|---|---|
| `AlsTree.java` writes what Alloy parsed | the tree check on every generated file of every run; inventory files committed for the test corpus and compared in CI |
| Exact character ranges | the tree check: a wrong range gives a different tree or a syntax error |
| Names joined to their declarations | test models for each kind (field and predicate of one name, overloads, `ord/next`, macro shadowed by a bound variable); the count of unjoined names in the report |
| Clause policy, polarity, reference graph (Python) | the existing tests, moved from token snippets to models |
| Old and new inventories agree | the differential run described under "Evidence and tests", kept until the tokenizer is deleted |

If issue #285 later puts a calibration verdict in the kernel, the tree file
is an input the kernel does not trust, like any tool output, and that RFC
states its own obligations.

## Design

### What the referee takes from the model text today

Each row names what `referee.py` derives from tokens, what Alloy's classes
give instead, and what stays the referee's own logic. Class names are from
`org.alloytools.alloy.core`, packages `edu.mit.csail.sdg.parser` and
`edu.mit.csail.sdg.ast`.

| Derived today | In `referee.py` | From Alloy | Still the referee's logic |
|---|---|---|---|
| Tokens, comments, strings, numbers | `TOKEN_RE`, `lex` | `CompLexer` (generated from `Alloy.lex`): Unicode identifiers, `0x` and `0b` numbers, `_` in numbers, `::`, typographic primes | none |
| Bracket matching | `_match_brackets`, `items` | the tree | none |
| Paragraphs, their kinds and names | `_paragraphs` | `CompModule.getAllFacts`, `getAllFunc`, `getAllAssertions`, `getAllSigs`, `getAllMacros`, `getOpens`; `Func.pos`, `labelPos`, `isPred`, `isPrivate`; `Assert.pos`, `labelPos`; `Macro.pos`, `namePos`; `Sig.getFields`, `getFacts` | the id scheme (`Name#N`, `fact@L<line>`, `sig:<Name>`) |
| Commands: kind, label, target, scope, `expect` | `_commands` | `Command.check`, `label`, `nameExpr`, `overall`, `bitwidth`, `maxseq`, `minprefix`, `maxprefix`, `scope` (`CommandScope`), `expects`, `parent`, `pos` | the scope text is copied: the characters from the end of the target to the end of `Command.pos`; "scope of 0" is read from the fields |
| Clause boundaries | `block_split`, `starts`, `is_end`, `is_start`, `and_split`, `prefix`, `leaves`, `header`, `decls`, `is_comprehension` | the parse-only tree: `ExprList` AND (written `and`, `&&`, and the implicit conjunction of a block, already one flat list), `ExprUnary` NOOP for a `{ }` block, `ExprQt`, `ExprLet`, `ExprBinary` IMPLIES, `ExprITE`, the temporal operators, and `;` as AND with AFTER at the position of the `;` | which positions are entered |
| Source range of a clause | token offsets | `Expr.span()` and `CompLexer` token positions | the extent rule below; the tree check verifies it |
| Polarity of a position | `calls`, `CONJ_KINDS`, `unclear` | the node kinds | the polarity table: NOT and `no` flip; the left of an implication flips; `<=>`, the condition of `=> else`, `one`, `lone` and anything inside an expression are unknown |
| Kind of a name: predicate, function, field, signature, bound variable, library function | `_scopes`, `sites`, `bound`, `fields` | the resolved tree: `ExprCall.fun` (a `Func`, distinct per module and per overload), and a NOOP over a `Sig`, a `Sig.Field` or an `ExprVar`; library means declared in a file read from the JAR | the join of the two trees by token position; the rule for macro references |
| Temporal classification | `is_temporal`, `TEMPORAL_KW`, `NEXT_STATE`, `transition_names` | the operators ALWAYS, EVENTUALLY, AFTER, BEFORE, HISTORICALLY, ONCE, UNTIL, SINCE, RELEASES, TRIGGERED, PRIME; the `;` marker; `isVariable` on signatures and fields | the closure over the call graph |
| Opened modules | `read_opens` (a regular expression), a second `Model` per module | `getOpens`, `getAllReachableModules`, and the `loaded` map that `parseEverything_fromFile` fills with the text of every file it read, library modules included | the role of a file (root, local, library); the cache key is the hash of that map |
| Normal form for alpha-equivalence | `alpha`, `canon`, `closed` | the tree and the resolved names | the form: the tree without positions, bound names numbered in order, other names replaced by their declarations |
| Frozen copies of assert-side predicates | `clones`, `render`, `frozen`, the field alias | `Func.pos` (the paragraph), `Func.labelPos` (the name in the declaration), `ExprCall.pos` (each call) | the copy is the paragraph's text with the suffix inserted at those positions; the tree check verifies it. The alias for a field that shares a predicate's name is no longer needed |
| "Wrapper" clause | `is_wrapper` | a call, possibly under `all`, of a function that has clauses | the same rule |
| Text of a clause for reports, `verbatim` restatement and allow-list entries | `norm`, `side_text`, `lex(entry["text"])` | token ranges from `CompLexer` | joining token texts with one space |
| Blanking the model's commands | `body0` | not needed: `alloy exec -c` selects commands by a name pattern | none |
| Module name and open paths | regular expressions in `main` | `CompModule.getModuleName`, `Open.filename` | where mutants are written |

Not part of this change: the two regular expressions that read Alloy's
progress log and error lines (`PROGRESS_RE`, `COMPILE_RE`). They parse tool
output, not the Alloy language. The base model's syntax and type errors
come from the tree file instead, with line and column.

### How Alloy's parser is reached

**What the Linux package of Alloy 6.2.0 contains.** `bin/alloy` is a native
launcher (built with the Conveyor packaging tool, per the distribution's
`conveyor.conf`) that starts a Java virtual machine in its own process.
Beside it are `lib/app/org.alloytools.alloy.dist.jar` (19.2 MB, manifest
`Bundle-Version: 6.2.0.202501090817`, `Git-SHA: 794226dd…`, SHA-256
`2a186ce5…00f1893`) and `lib/runtime/`, a reduced Java 17.0.11 runtime with
`libjvm.so` but no `java` command and no compiler module. The class path
and main class are fixed in the launcher, and it removes `JAVA_TOOL_OPTIONS`
from the environment (and, going by the names in the binary,
`JDK_JAVA_OPTIONS`). The JAR's classes are Java 17 class files. So the
package holds everything Alloy's parser needs, and offers no supported way
to run another main class.

Three facts about identity that matter for a pin:

- the source tag `v6.2.0` is 144 commits older than the commit the JAR's
  manifest names, so the source to read is the manifest's commit;
- the release page also offers a standalone `org.alloytools.alloy.dist.jar`
  (21.1 MB) whose bytes differ from the packaged one;
- "Alloy 6.2.0" is therefore identified here by the JAR's SHA-256.

**What the command line exposes.** The sub-commands are `exec`, `commands`,
`version`, `solvers`, `natives`, `prefs`, `gui`, `ls`, `lsp` and `help`.

- `commands FILE` parses with `CompUtil.parseEverything_fromFile` and
  prints each command as Alloy renders it. Useful as a second witness for
  the command list; it shows no formula.
- `ls` and `lsp` start a language server. Its capabilities are definition,
  references, hover, rename, code lenses, document links and symbols
  (`AlloyLanguageServer.java`). It answers "what does this name refer to"
  one position at a time and has no request for a syntax tree.
- `exec -t` offers `none`, `text`, `table`, `json`, `xml`; all describe
  solutions. `receipt.json` lists commands and results.
- There is no `parse`, `typecheck` or tree-dump mode. The dispatcher does
  load extra sub-commands from `Provide-Capability` manifest headers on the
  class path (`AlloyDispatcher.getMains`), but the packaged launcher's class
  path cannot be extended.

**Routes.**

| Route | Is it Alloy's parser? | Supply chain | Works offline | Upkeep |
|---|---|---|---|---|
| A. A Java program against Alloy's classes, writing JSON (recommended) | yes: the classes `alloy exec` runs | a JDK and the Alloy JAR, both pinned by checksum; no new third-party code | yes | compiled against Alloy's classes, so a changed class fails at start; one file |
| B. Load the package's own `libjvm.so` into Python through JNI and walk Alloy's objects from Python | yes | adds a third-party Python package with a native extension, tied to the Python version | yes | the walker reaches into Java objects by name at run time; the referee stops being standard library only |
| C. The language server | for names only | none | yes | one request per name; no formula structure |
| D. A third-party grammar (several community tree-sitter grammars and an ANTLR grammar exist) | no: another hand-written parser for the same language | a new dependency with few users | yes | must be tested against Alloy for every construct, which is the work this RFC removes |
| E. A parser written for tauten | no | none | yes | rejected by the owner |

Route A is recommended. Route B was used for the probe because it needs no
compiler, and it works on the package as installed; it is recorded as the
fallback if a JDK on developer machines is not wanted (unresolved
question 1). Route D is not "Alloy's parser" in any sense that helps: it
would agree with Alloy where its author tested it.

**Where the JVM and the JAR come from.**

- *JAR.* `--alloy-jar`, then `$ALLOY_JAR`, then the JAR beside the launcher
  in use (`../lib/app/org.alloytools.alloy.dist.jar` from the resolved
  launcher path). The referee computes its SHA-256 and compares it with
  `tools/alloy-referee/alloy-pin.json`, a list of accepted hashes with the
  bundle version and origin of each. An unlisted JAR is refused unless
  `--unpinned-alloy` is given; the hash is recorded in the report either
  way. The referee also compares the JAR's `Bundle-Version` with
  `alloy version -f` of the launcher that runs the commands and refuses a
  mismatch: the tree must come from the JAR that solves.
- *JVM.* `--java`, then `$JAVA_HOME/bin/java`, then `java` on `PATH`; it
  must report version 17 or later. Then the runtime bundled with Alloy.
- *The program.* One source file with no package and no dependency besides
  the Alloy JAR. It is compiled once into a directory that is stamped with a
  hash of the source and the JAR; a stale directory is refused. The `javac`
  is that of a JDK at hand, or, on the explicit command
  `reader.py build --docker`, that of a JDK image pinned by digest, without
  network. `ALS_TREE_CLASSES` names a directory compiled elsewhere. Compiled
  classes are never committed. At run time the runtime bundled with Alloy is
  enough: it has no `java` command, so a launcher of 80 lines
  (`jvm.py`, standard library `ctypes`) starts its `libjvm.so`.
- *CI.* The referee has no CI job today. This adds one: a pinned JDK 17,
  the JAR fetched and checked against the pin, then the reader tests and
  the tests that need no solver. Solver tests stay a local run, as now.
- *Container.* Issue #283 plans the Alloy JAR and a Java runtime in
  tauten's image, and the accepted toolchain-image RFC already plans a
  headless Java runtime for TLC. If either lands, the image compiles
  `AlsTree.java` at build time and `alloy-pin.json` is checked against the
  image's lock. Nothing here waits for that.

Almost every member the program uses is public and checked by `javac`.
Four are private and reached by reflection, because no public member gives
the same: `Macro.params` (the parameters of a `let` macro),
`Macro.isPrivate`, `CompModule.old2fields` (the declarations of fields as
written) and `CompModule.old2appendedfacts` (the facts after a signature as
written).

If Alloy renames one of them, the program still compiles and then stops on
the first model that reaches the lookup, with `NoSuchFieldException`: exit 2,
no tree, no number. If Alloy kept a name and changed its meaning, the
program would misread in silence. The pin is the protection against both: a
JAR whose hash is not in `alloy-pin.json` is refused, and an entry is added
only after `tests/test_reader.py` reproduces the committed trees with that
JAR. `--unpinned-alloy` gives that protection up.

### What Alloy's tree is, and is not

These are findings of the probe. An implementer must know them. Each was
seen on a model unless it is marked as read in Alloy's source.

**There are two trees, and both are needed.**
`CompUtil.parseOneModule(text)` returns the tree as the grammar built it:
names are unresolved `ExprVar` nodes and a macro call is still a call.
`CompUtil.parseEverything_fromFile` also runs the type checker: names
become calls, fields, signatures and variables. But in the resolved tree a
`let` macro call is replaced by the macro's body with the *macro's*
positions, so the call site is gone, and the span of a call ends before its
closing `]`. So structure and positions come from the parse-only tree,
meanings come from the resolved tree, and the program joins them by token
position: a name at a position in the first tree refers to what the node
at the same position in the second tree refers to. On eight real models,
four test models and one toy model with macros, 10,288 of 10,302 names
joined; the rest were 3 macro references and 11 uses of the constant
`iden`. A name with no partner whose
text is a macro's name is a macro reference. Any other name without a
partner is listed in the tree file as unresolved, and the referee treats it
as unknown (never as "not a predicate").

**`Expr.span()` is not the text of the node.** It is the box around the
tokens that the node and its children remember, and brackets are not
remembered. In `(a or b) and c` the conjunction's span starts after the
`(`. In `always (p or q[x])` the span ends before `])`. An `ExprLet` starts
at the bound name, after the word `let`. Replacing such a span with a
constant produces a syntax error or, worse, a different formula. Of 1,477
clause-sized nodes in the probe's corpus, the raw span was wrong for 158.

**Some constructs are rewritten by the grammar itself:**

- `a ; b` becomes AND(a, AFTER(b)), both at the position of the `;`, and
  the AND is merged into the surrounding conjunction. The AFTER node starts
  at the `;` and is not a formula one can cut out. The program marks it
  (`"seq": true`); its operand is a formula.
- `( … )` leaves no node. `{ … }` leaves a NOOP node with the braces'
  positions, whose child is the implicit conjunction of the items.
- Nested conjunctions are one flat list, including those written in
  brackets: `(a or b) and c` inside a block contributes two items.
- `!=` is two of the lexer's tokens (`!` and `=`), and a qualified name such
  as `a/b` is one.
- `x not in y` is one comparison, across a line break. (Read in source:
  a filter between lexer and parser merges `not` or `!` with the comparison
  that follows, for `in`, `=`, `<`, `>`, `=<` and `>=`.)
- `a => b else c` is one `ExprITE`; `a => b` is an `ExprBinary`.
- `let a = x, b = y | f` is two nested `ExprLet`; only the outer one, with
  the word `let`, is a formula one can replace.
- A command with a block (`run { … }`) creates a function named `run$N`
  or an assert named `check$N`. A model without commands gets a default
  `run` with no position. `util/integer` is opened implicitly.
- `Sig.pos` starts at the signature's name, not at `sig` or its
  qualifiers.

**Positions are lines and columns.** Both are 1-based and a tab is one
column. Read in source, not yet tested: columns count UTF-16 units; Alloy
decodes the file as UTF-8 (falling back to other charsets), turns `\r\n`
and `\r` into `\n`, and replaces other control characters by spaces
(`Util.readAll`, `Util.convertLineBreak`).
The program converts positions to half-open offsets counted in Unicode code
points into that text, and writes the SHA-256 of the text. The referee
reads the file as UTF-8 with universal newlines, checks the hash and
refuses a mismatch. Models embedded in Markdown (which Alloy strips before
parsing) are refused.

### Exact ranges: the extent rule

The **extent** of a node is the character range that is its text. The
program computes it from Alloy's span and Alloy's tokens:

1. take the first and last token inside the span;
2. where a call ends in empty brackets (`p[]`), include them: Alloy keeps no
   child there, so its span stops at the name;
3. while the brackets `( ) [ ] { }` among the tokens of the range are not
   balanced, extend the range by one token: to the right for an unclosed
   opening bracket, to the left for an unopened closing one;
4. for an `ExprLet` whose preceding token is `let`, include it.

Synthetic nodes (the AFTER of a `;`, an inner `ExprLet`, the implicit
conjunction of a block) get no extent. In the probe this rule gave a
correct range for all 1,477 nodes.

The rule is short, but it is still a rule written for tauten, and the
design does not trust it. The tree check below is what makes a wrong extent
harmless.

### Mutants are spliced text, checked as trees

Two ways to make a mutant were considered.

*Rewrite the tree and print it.* Alloy has no printer that returns source:
`Expr.toString` is a debugging rendering. A printer written for tauten
would be a second translator of Alloy, the mirror image of the tokenizer
this RFC removes, with the same failure mode: it prints something slightly
different from what was parsed and nobody notices. A variant avoids
printing by mutating Alloy's objects in the JVM and solving there. That is
exact and fast, but it moves the runner into Java, and a mutant is then no
longer a file a reviewer can open and run with stock Alloy.

*Replace character ranges (recommended).* A mutant is the model's text with
the extents of the chosen clauses replaced by `(no none)` or `(some none)`
and padded with the line breaks they contained, as today. Text outside the
extents is byte-identical. Frozen copies are paragraphs copied as text with
a suffix inserted at known positions. The referee's own commands are
appended as `referee_cmd_N: check … <scope text>`, with the scope text
copied byte for byte, comments and line breaks included.

**The tree check.** Every generated file goes through the program before
the solver. The referee then requires:

1. the file parses and type-checks;
2. each paragraph of the base model has the same *shape* as in the base
   tree, except that each replaced node is the constant that was put there.
   The shape of a tree is the tree without positions: class, operator,
   names, numbers and children in order, with every name compared by the
   declaration it refers to;
3. each frozen paragraph has the shape of its original with the frozen
   names renamed, each renamed site refers to a frozen copy, and every other
   site refers to what it referred to before;
4. each appended command has the kind, the target, `expect` and the parsed
   scope (`overall`, `bitwidth`, `maxseq`, steps, and each signature's bounds
   and `exactly`) of the command it re-issues;
5. the model's own commands are unchanged, and every opened file has the
   hash it had.

One exception: Alloy gives the names in a `let` macro's body a meaning only
where the macro is used. In a file without the last use they refer to
nothing, so there a missing reference is accepted; another one is not.

So a mutant that does not compile is a tool error too. Before, it was the
finding "unmeasured clause".

A file that fails is a tool error: exit 2, naming the file and the node,
and nothing is run. Requirement 4 is the first of the review's defects
stated as a check: a comment can no longer change a scope unnoticed.

This is stricter than the parenthesised self-check and cheaper. That
self-check wraps every clause in brackets and reruns the commands; it
costs solver time and cannot see a range that is too wide, because
`(a and b) and c` is the same formula as `a and b and c`. The tree check
sees it: the replaced node must be exactly the intended one. In the probe,
2,954 mutants were parsed and compared in 25 seconds in one JVM, start-up
included, about 8 ms each. The program therefore has a serving mode (one
request per line on standard input, one JSON document per line on standard
output), so a referee run starts one JVM.

The self-check's other two parts stay, because they are about meaning, not
text: the frozen copy of an assert must hold in the unchanged model, and
each conjunct of a holding assert must hold.

### The tree file

Schema `tauten.alloy-tree/1`. A reader that sees another major version
refuses. All offsets are half-open `[start, end)` in Unicode code points
into the file's text as Alloy read it.

```text
document   = { schema, alloy: { bundle_version, git_sha, jar_sha256 },
               files: [file], paragraphs: [paragraph], commands: [command],
               targets: [target], unresolved: [{ file, at, n }],
               warnings: [{ file, line, column, message }] }
           | { schema, error: { kind: "syntax" | "type" | "fatal", file, line, column, message } }

file       = { path, role: "root" | "local" | "library", module, text_sha256,
               tokens: [[start, end]] }              # tokens for root and local files only

paragraph  = { id, file, kind: "sig" | "sigfact" | "fact" | "pred" | "fun"
                             | "assert" | "macro" | "enum" | "open",
               name, at, name_at,                    # name_at: the name, where at does not start with it
               private, params: [{ n, at, bound }],  # pred, fun, macro (a macro's have no bound)
               returns: node,                        # fun
               fields: [{ name, at, var, bound }], var,   # sig; at is the field's name
               sig,                                  # sigfact: id of its signature
               module, alias, opens,                 # open: opens is a file index; module of a file is null without a module line
               body: node }                          # fact, sigfact, pred, fun, assert, macro

node       = { c,                                    # Alloy's class: "ExprQt", "ExprList", ...
               op,                                   # Alloy's operator name: "ALL", "AND", "NOT_IN", ...
               at,                                   # extent; absent on a synthetic node
               raw,                                  # Alloy's own span, only where it differs from at
               block: true,                          # a NOOP that stands for { }
               implicit: true,                       # the conjunction of a block's items
               seq: true,                            # the AFTER that a `;` produced
               n,                                    # the name, on ExprVar
               to: [target index],                   # what the name refers to; more than one if ambiguous
               v, s,                                 # the number, or the string, on a constant
               decls: [{ names: [{ n, at }], disj, bound: node }],   # ExprQt
               let: { n, at },                       # ExprLet
               kids: [node] }

command    = { index, file, kind: "check" | "run", label, labelled,
               target: { para } | { block: true },   # a named assert or predicate, or the command's own block
               body: node,                           # the block, when the command has one
               at, target_at,
               scope_at,                             # from the end of the target to the end of Alloy's command position
               scope: { overall, bitwidth, maxseq, steps: [min, max],
                        sigs: [{ sig, exact, from, to }] },
               expect,                               # 0, 1 or null
               follows }                             # index of the command before `=>`, or null

target     = { kind: "pred" | "fun" | "field" | "sig" | "var" | "macro" | "builtin",
               name, file, para, decl, var }         # decl: offsets of the declaration
```

The program contains no referee policy. It does not decide what a clause
is, what is positive, or what is temporal. It serialises Alloy's
structures, converts positions, computes extents and joins the two trees.
That keeps it small enough to review (about 500 lines) and keeps every
judgement in one language.

Example. The model:

```alloy
sig Node { next: lone Node }
pred acyclic { no n: Node | n in n.^next }
fact Shape {
  acyclic
  all n: Node | lone next.n -- at most one predecessor
}
assert NoSelfLoop { all n: Node | n.next != n }
check NoSelfLoop for 3 -- raised below
  but 4 Node expect 0
run {} for 3
```

Its tree file, with the token list, the assert's body and a few keys left
out (offsets are those the probe computed):

```json
{"schema": "tauten.alloy-tree/1",
 "alloy": {"bundle_version": "6.2.0.202501090817", "git_sha": "794226dd…", "jar_sha256": "2a186ce5…"},
 "files": [
  {"path": "ring.als", "role": "root", "module": "ring", "text_sha256": "5c9f3ae6…", "tokens": "66 pairs"},
  {"path": "util/integer.als", "role": "library"}],
 "paragraphs": [
  {"id": 0, "file": 0, "kind": "sig", "name": "this/Node", "at": [4, 28],
   "fields": [{"name": "next", "at": [11, 26], "var": false}]},
  {"id": 1, "file": 0, "kind": "pred", "name": "acyclic", "at": [29, 71], "name_at": [34, 41], "body":
   {"c": "ExprUnary", "op": "NOOP", "at": [42, 71], "block": true, "kids": [
    {"c": "ExprQt", "op": "NO", "at": [44, 69],
     "decls": [{"names": [{"n": "n", "at": [47, 48]}], "bound": {"c": "ExprVar", "at": [50, 54], "n": "Node", "to": [1]}}],
     "kids": [
      {"c": "ExprBinary", "op": "IN", "at": [57, 69], "kids": [
       {"c": "ExprVar", "at": [57, 58], "n": "n", "to": [5]},
       {"c": "ExprBadJoin", "at": [62, 69], "kids": [
        {"c": "ExprVar", "at": [62, 63], "n": "n", "to": [5]},
        {"c": "ExprUnary", "op": "CLOSURE", "at": [64, 69], "kids": [
         {"c": "ExprVar", "at": [65, 69], "n": "next", "to": [2]}]}]}]}]}]}},
  {"id": 2, "file": 0, "kind": "fact", "name": "Shape", "at": [72, 151], "body":
   {"c": "ExprUnary", "op": "NOOP", "at": [83, 151], "block": true, "kids": [
    {"c": "ExprList", "op": "AND", "implicit": true, "kids": [
     {"c": "ExprVar", "at": [87, 94], "n": "acyclic", "to": [0]},
     {"c": "ExprQt", "op": "ALL", "at": [97, 122],
      "decls": [{"names": [{"n": "n", "at": [101, 102]}], "bound": {"c": "ExprVar", "at": [104, 108], "n": "Node", "to": [1]}}],
      "kids": [
       {"c": "ExprUnary", "op": "LONE", "at": [111, 122], "kids": [
        {"c": "ExprBadJoin", "at": [116, 122], "kids": [
         {"c": "ExprVar", "at": [116, 120], "n": "next", "to": [2]},
         {"c": "ExprVar", "at": [121, 122], "n": "n", "to": [3]}]}]}]}]}]}},
  {"id": 3, "file": 0, "kind": "assert", "name": "NoSelfLoop", "at": [152, 199], "name_at": [159, 169], "body": "…"}],
 "commands": [
  {"index": 0, "file": 0, "kind": "check", "label": "NoSelfLoop", "labelled": false, "target": {"para": 3},
   "at": [200, 251], "target_at": [206, 216], "scope_at": [216, 251],
   "scope": {"overall": 3, "bitwidth": -1, "maxseq": -1, "steps": [-1, -1],
             "sigs": [{"sig": "this/Node", "exact": false, "from": 4, "to": 4}]},
   "expect": 0, "follows": null},
  {"index": 1, "file": 0, "kind": "run", "label": "run$2", "labelled": false, "target": {"block": true},
   "body": {"c": "ExprConstant", "op": "TRUE", "at": [265, 267]},
   "at": [261, 273], "target_at": [265, 267], "scope_at": [267, 273],
   "scope": {"overall": 3, "bitwidth": -1, "maxseq": -1, "steps": [-1, -1], "sigs": []},
   "expect": null, "follows": null}],
 "targets": [
  {"kind": "pred", "name": "this/acyclic", "file": 0, "para": 1, "decl": [34, 41]},
  {"kind": "sig", "name": "this/Node", "file": 0, "para": 0, "decl": [4, 28], "var": false},
  {"kind": "field", "name": "next", "file": 0, "para": 0, "decl": [11, 26], "var": false},
  {"kind": "var", "name": "n", "file": 0, "decl": [101, 102]},
  {"kind": "var", "name": "n", "file": 0, "decl": [176, 177]},
  {"kind": "var", "name": "n", "file": 0, "decl": [47, 48]}],
 "unresolved": [], "warnings": []}
```

What the example shows: `acyclic` in the fact is a name that refers to the
predicate (target 0), decided by Alloy; the two clauses of `Shape` are the
two items of the implicit conjunction, with ranges `[87, 94]` and
`[97, 122]`, and the comment after the second is outside its range; the
scope of the first command is the 35 characters at `[216, 251]`, which
contain a comment and a line break and are copied as they are, while the
parsed scope says `3 but 4 Node`; `expect 0` lies outside Alloy's command
position and is carried as a field.

### What Python keeps and what is deleted

*Kept unchanged:* `Runner` (processes, time and memory limits, the cache),
the phases of `Referee` (base, no-facts, conjuncts, cores, kill matrix,
redundancy), the verdicts, the report, the allow-list, `main`'s options.

*Changed:* the runner passes `-c 'referee_cmd_*'` and no longer blanks
commands; `phase_selfcheck` loses its parenthesised run; the report gains
the `parser` and `tree_check` entries.

*New, about 400 lines:* loading a tree file; the clause policy as a walk
over nodes; polarity; the reference graph and its closures; the normal
form; frozen copies by position; the tree check; starting and talking to
the program.

*Deleted, about 780 lines:* `TOKEN_RE`, `Tok`, `lex`, `is_end`, `is_start`,
the keyword tables, `alpha` over token strings, and from `Model`:
`_match_brackets`, `items`, `_paragraphs`, `decls`, `header`, `_scopes`,
`_commands`, `block_split`, `starts`, `and_split`, `is_comprehension`,
`prefix`, `leaves`, `closed`, `canon`, `calls`, `is_temporal`, `render`,
`frozen`, `body0`; and `read_opens`. The README's "Limits" entries that
describe the tokenizer go with them.

The first clause policy enters exactly what the tree makes unambiguous and
the old policy already entered: blocks, conjunctions, brackets, the bodies
of `all`, `some` and `let`, the consequent of an implication, unary
temporal operators. It also enters the operands of `;`, because the tree
has them as conjuncts of the surrounding block and joining them back would
need extra code whose only purpose is to be coarser.

### On a machine without the JVM side

The referee refuses: exit 2, with a message that names what was looked for
and not found (a Java 17 runtime, the compiled reader, the Alloy JAR) and
how to provide each.

A fallback to the tokenizer with a loud label was weighed and is not
recommended:

- it keeps the 780 lines the owner wants gone, and their tests, for as
  long as any machine lacks a JVM;
- the two readers give different clause ids in the constructs where the
  tokenizer is coarse, so allow-lists and cached results made under one are
  wrong under the other;
- a labelled result that is known to be wrong in listed ways is still the
  number people will quote.

The cost of refusing is real and bounded. A machine that can run Alloy
already holds a Java runtime, because every Alloy distribution bundles
one, and the program runs on it; what may be missing is the compiled
program, which one command provides. Today "no Alloy" is already exit 2
with a message; "no compiled reader" joins it. The tokenizer stays in the repository's
history, and until the deletion step it stays in the tree for the
differential run only, never as a user option.

## Compatibility and reversibility

- Clause ids change in paragraphs where the inventory gets finer; allow-list
  entries there become stale and are reported as such, which is the existing
  behaviour for an edited paragraph. The `text` field of an entry guards
  against an entry silently moving to another clause.
- A cache of version 3 is refused with a message, not reused. Commands are no
  longer blanked, so every mutant text differs and no old entry would match.
- An `--allow` file now has the form `{"version": 4, "allow": [...]}`. A
  plain list is still accepted when none of its entries can have moved to
  another clause, that is when each one that names a clause number or a
  conjunct also has a `text`; otherwise it is refused and the entries are
  listed. Texts are compared without white space.
- Restatement findings can increase, because two spellings of one formula now
  count as the same.
- Adopters call `referee.py` with the same options. They compile the
  reader once, or let a JDK do it on first use.
- Reverting is reverting the commits: nothing outside `tools/alloy-referee/`
  and one CI job is touched, and no file format outside that directory
  changes.
- An Alloy upgrade is a deliberate act: a new entry in `alloy-pin.json`,
  after the reader tests pass against the new JAR.

## Alternatives

- **Keep the tokenizer and fix defects as they are found.** Each fix has
  found more. The self-check catches only the wrong readings that change a
  result at the model's scopes.
- **Route B as the main route** (Python loads the package's JVM). It needs
  no JDK and was enough for the probe. Against it: a native third-party
  package inside a tool that is otherwise standard library only; a JVM
  inside the referee's own process; and a walker that finds Java members by
  name at run time. The probe met one such trap three times: a class with
  a field `pos` and a method `pos()` yields the method.
- **A third-party grammar, or a parser written for tauten.** See routes D
  and E.
- **Mutate and solve inside the JVM.** See "Mutants are spliced text". It
  could later speed up runs behind the same report; it is not part of this
  RFC.
- **A Rust front end in `cargo tauten`.** The tree file is what such a
  front end would read. Whether `cargo tauten` should own Alloy runs is the
  subject of issues #283 to #286 and is not decided here.

## Evidence and tests

**The probe.** A throwaway script, not committed, loaded the JVM of an
installed Alloy 6.2.0 Linux package and called Alloy's classes on 38 files:
the 24 test models under `tools/alloy-referee/tests/models/` and their
library file, 5 models written for the review, and the 8 models under
`models/relational/` of tauten and its adopters (2,700 to 7,000 tokens
each). Verified by running:

- all 38 files parse through `CompUtil.parseOneModule`; the 13 that were
  also type-checked through `parseEverything_fromFile` had their names
  joined as reported above, and `does_not_compile.als` is refused at that
  stage, as intended;
- replacing each of 1,477 clause-sized nodes by a constant and parsing the
  result: with Alloy's raw span, 158 mutants had the wrong tree or did not
  parse; with the extent rule, none;
- comparing clause ranges with the current splitter's, ignoring brackets
  around a whole clause (which the splitter includes and the tree does
  not): 1,543 of its 1,550 clauses have identical ranges. The other 7 are
  in four files, in three constructs the README lists as limits (two
  formulas on one line; `;`; a `let` body without a bar), and the tree has
  29 clauses there;
- `alloy exec -c 'referee_cmd_*'` runs only the appended commands, and a
  scope copied with its comment and line break is the scope Alloy runs;
- the tree says `all x: S | p ; q` is `(all x: S | p) ; q` and
  `always a => b` is `(always a) => b`, the readings the current tests
  establish by solving.

The probe's clause policy was an approximation written in an afternoon, and
it left out signature facts. Its numbers size the work; they are not the
acceptance evidence.

**Acceptance evidence for the swap.**

1. *Same inventory where the old splitter was right.* A differential run
   over the three corpora (the test models, the review's probe models, every
   `models/relational/*.als` in the workspace) compares, per clause, the
   range (ignoring brackets around the whole clause), the paragraph, the
   chain of enclosing binders and guards, the kind, the role and the
   references. Every difference is entered in a committed table with one
   of a closed list of reasons, and each reason names a test model:
   `old-coarse` (the old splitter kept one clause where the tree has
   several: `;`, bar-less `let`, two formulas on a line, `and` beside a
   looser operator), `old-name` (a reference the old reader resolved by
   name and Alloy resolves otherwise), `old-spelling` (two texts that the old
   reader held apart and that are one tree, such as `implies` and `=>`, so
   that only the normal form differs), `old-wrong` (the old range fails the
   tree check). A difference with no reason fails the step. There must be
   no clause the old splitter had and the tree lost.
2. *Same measurements.* On the test corpus, `report.json` under the new
   reader equals the report under the old one except in the clauses named
   in that table and in the `parser` and `tree_check` entries. Cached
   solver results make this cheap where mutant texts are unchanged.
3. *The tree check passes for every generated file* of those runs, and
   fails for planted faults: a range one token short, one token long, a
   renamed site that is a field, a scope with a dropped `but`.
4. *Reader tests in CI:* for each test model a committed inventory file
   (clause ids, line spans, token text, kind, role), regenerated and
   compared; three full tree files as examples of the schema.
5. *The five defects of the review stay fixed,* each by its existing test
   model, now without a splitter rule behind it.

**The review's blind spots, with a real tree.**

| Blind spot | After the swap |
|---|---|
| Two formulas on one line | free: they are two items |
| `;` held as one clause | free: the operands are conjuncts; the right one is under "after" |
| `let` body without a bar | free |
| Quantifier declarations that contain braces; `and` beside `or`, `=>`, `<=>` | free: the tree has the grouping |
| Field and predicate of one name; overloads; `ord/next` | free: resolved by type |
| Hash of opened modules; parametrised modules; opens outside the model's directory | free: Alloy's own list of the files it read |
| Both branches of `=> … else` | the tree gives them and both are positive positions; entering them is one line of policy and changes ids, so it is its own step |
| Operands of `or` | same for deletion; for splitting an assert into conjuncts the closed form must carry the other operand, which needs a decision |
| Bodies under `not`, `no` | visible with their polarity; whether "dead" there means "falsifying changes nothing" needs a decision |
| Bodies under `one`, `lone`, `<=>` | not monotone; stay closed |
| `let` macros | references are exact; splitting a macro body that is a block is possible, a macro that is an expression needs mutation operators the referee does not have |
| `fun` bodies | reachability is exact; mutating an expression is a separate design |
| Locally opened modules | Alloy parses them with their own file names, so their facts can be inventoried; mutants then rewrite the copy of that file. Whether they are part of the model under test needs a decision |
| A restatement hidden behind a `fun` or a rewording | not a parsing matter; needs the semantic test being added separately |

## Rollout

Each step leaves the tool working and is one reviewable change. The
measurement work in progress on the current tokenizer lands first; it has
been asked to keep its measurements on the clause inventory as data and to
list every place outside the lexer and splitter that depends on token
positions. That list is the checklist for step 1.

1. **Inventory as data.** `Model` produces one plain structure
   (paragraphs, clauses with ranges and chains, commands, graph sets, normal
   forms, frozen texts) and `Referee` reads only that. No behaviour change.
   *Evidence:* byte-identical `report.json` on the test corpus.
   *Files:* `referee.py`. About 150 lines moved.
2. **The program and the pin.** `AlsTree.java` with both modes,
   `alloy-pin.json`, finding `java` and the JAR, the schema in the README,
   the CI job. Not yet used by the referee. *Evidence:* the three example
   tree files reproduce in CI; an unlisted JAR is refused.
   *Files:* `tools/alloy-referee/AlsTree.java` (about 500 lines), the pin,
   `README.md`, `.github/workflows/ci.yml`, tests.
3. **Inventory from the tree, beside the old one.** The new loader builds
   the structure of step 1 from a tree file; a hidden test option selects
   it. The differential run and its table. *Evidence:* items 1 and 2
   above. *Files:* a new `tree.py` (about 400 lines), tests, the table.
4. **Tree check and command selection.** Every generated file is checked;
   `-c` selection replaces blanking; frozen copies by position.
   *Evidence:* item 3 above; the parenthesised run still passes beside it.
   *Files:* `referee.py`, `tree.py`, tests.
5. **Switch and delete.** The tree is the only reader; the tokenizer, the
   splitter, the hidden option and the parenthesised run are removed;
   version `"4"`; README "Limits" rewritten. *Evidence:* items 4 and 5;
   the full test suite with Alloy. *Files:* `referee.py` (about 780 lines
   deleted), `README.md`, tests.
6. **Blind spots, one at a time,** each under its own issue with a test
   model and an explained change of inventory, in the order of the table
   above.

Size: about 1,300 new lines (500 Java, 400 Python, 400 tests and data) and
about 800 deleted. Steps 2 and 3 are the bulk.

Relation to issue #283: independent. If the image gains the Alloy JAR and a
Java runtime, step 2's CI job can use the image and the pin is checked
against the image's lock. If #283 to #286 are dropped, nothing here
changes.

## Risks

- **Alloy's internal classes are not a supported interface.** The JAR
  exports only `org.alloytools.alloy.*`; the parser and tree classes are
  private packages. They date from Alloy 4 and change rarely, but nothing
  promises it. Mitigation: the pin, the reader tests, and a source file
  that fails to compile against a changed class instead of misreading it.
- **The join of the two trees by position** is this design's own rule, as
  is the extent rule. Mitigation: the tree check for extents and frozen
  copies; unresolved names are listed and treated as unknown; test models
  per kind of name.
- **More rewriting in the grammar than the list above.** An unknown
  rewrite shows as a failed tree check, which stops the run: a refusal, not
  a wrong number.
- **The reader must be compiled once on every machine that runs the
  referee.** See questions 1 and 7 in the decision log.
- **Licences and distribution.** Alloy's manifest and distribution state
  MIT; the repository's `LICENSE` file carries an Apache-2.0 text under a
  note that the code is currently MIT. The JAR bundles third-party code
  under its own licences: its `LICENSES` directory has files for Kodkod,
  SAT4J (LGPL 2.1), MiniSat, Glucose, Lingeling, Gini and Electrod, and
  lsp4j, Gson, JLine, SLF4J and Apache Commons are bundled as well. The
  source tree also carries a zChaff licence that allows research use
  only. This RFC redistributes nothing: `AlsTree.java` is tauten's own
  source, compiled and run against a JAR the user already has, and the
  committed test data derives from tauten's own models. Putting the JAR
  and a Java runtime into a published image (issue #283) is a
  redistribution: that issue must read each licence, carry the notices
  and decide which native solvers ship. An OpenJDK build is GPLv2 with the
  Classpath Exception.
- **Two artefacts called 6.2.0.** The packaged JAR and the standalone
  release JAR differ in bytes, and the `v6.2.0` tag is not the commit either
  names. The pin lists hashes; whether the two JARs' parser classes are
  identical was not checked.
- **Cost.** One JVM per referee run. Reading a generated file back and
  comparing it takes 25 to 50 ms for a model of 100 to 400 clauses.

## Unresolved questions

For the owner: none. The seven questions were answered on 1 January 2027 and are in the
[decision log](#decision-log).

For the implementer, to settle in step 2: whether the committed inventory
files are enough or full tree files are needed for more models; the exact
wording of the serving protocol.

## Decision log

- 2027-01-01: drafted after the review of the referee and the owner's
  decision to borrow Alloy's parser. Probe run the same day against the
  Alloy 6.2.0 Linux package; its scripts were not committed.
- 2027-01-01: amended while steps 2 to 5 were implemented. No JDK at run
  time; four private members by reflection; fields added to the tree file;
  empty brackets in the extent rule; the reason `old-spelling`; version
  `"4"`; more compared in the tree check; refused caches and allow files.
  Recommendations written beside each open question. Status unchanged.
- **2027-01-01: accepted by the owner**, who was given the questions below with their
  recommendations and answered in two messages:

> love all the tauten recommendations

> everything else as recommended, you are unblocked from my side, well done <3

  Steps 1 to 5 are on `main` (#314 to #317, #320). Step 6, the blind spots, is open
  (#325 to #330), so `implementation` is `partial`.

### The questions and the owner's answers

1. **A JDK on machines that run the referee,** or route B (no JDK, a
   third-party Python package, the packaged JVM loaded in process)?
   *Recommendation, as put to the owner:* neither. The
   program runs on the runtime bundled with Alloy, and compiling it once
   needs a JDK only for that moment (question 7). This keeps the referee
   free of third-party packages and asks nobody to install a JDK.
   **Answer (owner, 2027-01-01):** as recommended. It runs on the Java bundled with Alloy.
2. **Refuse without the JVM side,** as proposed, or keep the tokenizer as a
   labelled fallback for a period?
   *Recommendation, as put to the owner:* refuse. Since
   question 1 needs no JDK, a machine that can solve a model can also read
   it, and a fallback would keep 940 lines for no one.
   **Answer (owner, 2027-01-01):** as recommended. No tokenizer fallback.
3. **An unlisted Alloy JAR** is refused unless `--unpinned-alloy` is given.
   Or is recording its hash enough?
   *Recommendation, as put to the owner:* refuse. Four members
   are reached by reflection, and only the pin with its tests says that they
   still mean the same. A recorded hash is read after the numbers were used.
   **Answer (owner, 2027-01-01):** as recommended. Refused without the flag.
4. **Step 5 makes the inventory finer** in three constructs and so changes
   some clause ids. Accept that with the swap, or hold the old boundaries
   there for one release?
   *Recommendation, as put to the owner:* accept it. It
   concerned 7 of 2,799 clauses on 49 models. An allow file that could now
   cover another clause is refused, so nothing moves in silence.
   **Answer (owner, 2027-01-01):** as recommended. The finer inventory is accepted.
5. **Which blind spots to open after the swap, and are locally opened
   modules part of the model under test?**
   *Recommendation, as put to the owner:* yes, they are part
   of it: a fact in an opened file supports the asserts as much as one in
   the root file, and moving a fact there should not hide it. Order: opened
   modules, then both branches of `=> … else`, then facts of signatures in
   the semantic test, then overloads. Leave macros, `fun` bodies and
   operands of `or` until a model needs them.
   **Answer (owner, 2027-01-01):** as recommended. Opened modules are part of the model, and
   that blind spot comes first: [#325](https://github.com/tauten-dev/tauten/issues/325).
6. **Milestone.** This issue sits with #283 to #286. If those are dropped,
   it needs another home.
   *Recommendation, as put to the owner:* detach it from them
   now. Nothing here waits for them, and the work is done without them.
   **Answer (owner, 2027-01-01):** as recommended. It is detached from #283 to #286 and waits for none
   of them. The `milestone` above is the current one and still lists those issues too.
7. **How does a user without a JDK get the compiled reader?** Found while
   implementing step 2: only the compiler is missing. The choices are to
   compile once in a JDK container pinned by digest, on an explicit
   command; to publish the classes with each release, with a checksum and
   the JAR hash they were built for; to commit them; or to require a JDK.
   *Recommendation, as put to the owner:* the container
   command, which is what step 2 implements (`reader.py build --docker`),
   with `$ALS_TREE_CLASSES` for classes built elsewhere. It adds no artefact
   that must be trusted. Publish classes only if users without both a JDK
   and Docker turn up.
   **Answer (owner, 2027-01-01):** as recommended. The container command compiles the reader.
