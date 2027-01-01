# alloy-referee

Measures whether the `check` commands of an Alloy 6 model test anything.

The referee reads one `.als` file (and the local modules it `open`s) with Alloy's own parser,
splits its facts and predicates into clauses, generates every mutant itself, checks that Alloy
reads each one as it was meant, and runs the Alloy CLI on them. It uses nothing else the model's
author supplies: no hand-written mutants, no calibration scripts, no sibling files.

Python 3.10+, standard library only. Needs the Alloy 6 command-line launcher, and a small Java
program that is compiled once: with a JDK 17 this happens by itself, without one run
`python3 reader.py build --docker` ([details](#reading-a-model-with-alloys-own-parser)).

Status in tauten: a measurement aid, outside the proved kernel. Its flags are evidence
for a reviewer, not verdicts. No gate calls this tool. It is the reference measurement for a
model's calibration, here and in adopter repositories. The
[objective-check](../../skills/objective-check/SKILL.md) skill says when to use it.

```
python3 referee.py MODEL.als --out DIR
        [--alloy PATH] [--solver NAME] [--jobs N] [--force] [--heap-gb G] [--timeout SECS]
        [--only-assert NAME] [--only-clause REGEX]
        [--skip-core] [--skip-kill] [--skip-conjuncts] [--skip-semantic] [--skip-selfcheck]
        [--max-core N] [--allow FILE] [--allow-tmpfs] [--quiet]
python3 tests/run_tests.py [--alloy PATH] [--no-alloy]
python3 tests/test_turns.py [--only NAME]
python3 tests/compare_reports.py OLD NEW MODEL.als...
python3 reader.py read MODEL.als... [--pretty]
python3 reader.py build [--docker] [--to DIR]
python3 tests/test_reader.py [--java PATH] [--update]
python3 tests/test_tree.py [--java PATH] [--update]
python3 tests/test_treecheck.py [--java PATH]
python3 tests/check_trees.py MODEL.als... [--out DIR] [--seeds N]
```

Reading the model and measuring it are separate. `tree.py` turns what Alloy's parser says into one
`Inventory`: strings, numbers, sets of names and character offsets. The runner, the measurements
and the report read only that. `tests/inventories.txt` has the clauses of every test model.
`tests/compare_reports.py` runs two versions of `referee.py` (files or git revisions) with a
stand-in for the solver and compares every generated file, every request and every report byte by
byte; use it for a change that must not alter a result.

The Alloy binary is `--alloy`, then `$ALLOY`, then `alloy-capped` next to `referee.py`, then
`alloy` on `PATH`; the start-up log names the choice and says whether a cgroup cap is in
force. Everything is written under `DIR`: `report.json`, `report.md`, `cache.jsonl` and
`mutants/`. Nothing is written next to the model. `DIR` must be on disk: a `tmpfs` or
`ramfs` mount is refused (exit 2) unless `--allow-tmpfs` is given.

## Running Alloy on a shared machine

Use `tools/alloy-referee/alloy-capped` for every Alloy invocation, not only through the
referee. It takes the arguments of `alloy` and passes the streams and the exit status
through:

```
tools/alloy-referee/alloy-capped exec -f -t none -o DIR MODEL.als
```

It runs Alloy under `nice -n 19` and `ionice -c3` in a systemd user slice. All runs in the
slice share one set of caps, however many are started and by whom:

| Variable | Meaning | Default |
| --- | --- | --- |
| `ALLOY_MEM_MAX` | memory for all runs together, e.g. `8G` (no swap) | a quarter of RAM, at most `12G` |
| `ALLOY_CPU_QUOTA` | CPU for all runs together; `100%` is one core | a quarter of the cores |
| `ALLOY_RUNS_MAX` | runs at once | one per 5 GB of the memory limit, at least one |
| `ALLOY_CAPPED_WAIT` | seconds to wait for a turn, then give up with status 75 | `3600` |
| `ALLOY_SLICE` | slice name | `alloy-capped.slice` |
| `ALLOY_BIN` | the real Alloy CLI | the first other `alloy` on `PATH` |
| `ALLOY_CAPPED_STRICT` | `1`: fail when the memory cap cannot be set | unset |

**The limits are set once.** The first caller gives the slice its memory, CPU and number of runs, and
they stay until the user's systemd manager ends, normally at a restart of the machine. A later caller
whose variable says something else gets a warning on stderr, and runs under the limits that are there:
they are shared, and lowering them could kill the runs of others. To see them, or to change them for
all callers while runs are going on:

```
tools/alloy-referee/alloy-capped --limits
ALLOY_MEM_MAX=16G tools/alloy-referee/alloy-capped --limits     # also ALLOY_CPU_QUOTA, ALLOY_RUNS_MAX
```

A memory limit below what the runs use at that moment is refused.

**Runs take turns.** At most the set number solve at once, and the next one also waits while the
slice is stalled: while the kernel reports that all its tasks stood still for lack of memory for 10%
or more of the last 10 seconds (`full avg10` in `memory.pressure`). A caller that has to wait says so
on stderr, and again when its turn has come. Passing a turn on takes up to a second. `alloy version`,
`solvers` and `help` do not wait.

Nobody waits for ever:

- Turns are given in the order of arrival. One solve is one turn, so a referee with hundreds
  of them cannot keep out a caller with one.
- A caller that is suspended while it waits (Ctrl-Z) is passed after at most 5 seconds, and looks for a
  turn again when it is continued. One that is suspended while it solves keeps its turn.
- A stalled slice holds the next run back only while another run has a turn. When none has, the next
  goes on alone, whatever the pressure is.
- Places and turns are file locks, which the kernel drops when their process ends in any way.
- After `ALLOY_CAPPED_WAIT` seconds the caller gives up with status 75, and Alloy was not started.

- **Why a cgroup.** Many Alloy processes at once exhaust memory, not CPU, and `nice` does
  not limit memory. The Alloy 6.2 native launcher ignores `-Xmx` in `JAVA_TOOL_OPTIONS`,
  and a limit per process does not bound their number.
- **At most two Alloy processes per agent**, so `--jobs` at most 2 on a shared machine. The cap
  protects the machine, not the other runs in the slice: when it is reached, any of them may be
  slowed or killed.
- **Keep output on disk.** `/tmp` is RAM-backed on many systems. The referee writes one
  mutant file and one Alloy output directory per clause, and refuses such a directory; with
  direct runs, choose `-o` yourself. Alloy also unpacks its solvers into the system
  temporary directory (about 16 MB per process, whatever `TMPDIR` says) and leaves them
  there when it is killed: delete stale `alloy-*` entries after killed runs.
- **Recognising a capped kill.** At the cap the kernel kills a run with SIGKILL, all its processes
  together. A direct run ends with status 137 and an incomplete or missing `receipt.json`; that is no
  result, neither SAT nor UNSAT. What the referee does is under [Solves without a
  result](#solves-without-a-result).
- **A direct run has no watchdog.** The referee kills a run that passes 4 GB; nothing does that for a
  direct one, and one was measured at 5.4 GB. It can push the slice over its limit, and then the kernel
  may kill the run of somebody else.
- **A lock file that cannot be opened** ends the wrapper with status 2, before Alloy starts. It lies in
  `$XDG_RUNTIME_DIR/alloy-capped/`. A lock that somebody holds for a minute ends it with status 75.
- **CI, containers, macOS.** Without a systemd user manager (or without `flock`) the wrapper prints one warning
  line on stderr and runs Alloy at once with `nice`/`ionice` only. The result is as valid as any
  other; only the memory cap is missing, so the job's own container limit has to bound it.
  Set `ALLOY_CAPPED_STRICT=1` where an uncapped run is not acceptable.

To see what each command of a direct run found:

```
jq '.commands | map_values({type, expects, found: ((.solution // []) | length)})' DIR/receipt.json
```

`found: 0` means UNSAT only if Alloy exited with 0 and printed a line for the command that ends in `UNSAT`.
The receipt lists a command that was not solved in the same way.

## What is measured

**Base run.** Every command with its kind, result and `expect`. A model that does not
compile is an error (exit 2). For each scope used by a check, `run {}` is added: if it is
UNSAT the facts have no instance at that scope and every check there is vacuous.

**Clause inventory.** A clause is a conjunct of a `fact`, of a sig-appended fact or of a
`pred` body: the formulas of a block, and operands of `and`, `&&` and `;`. The
referee enters the bodies of `all`, `some` and `let`, the consequent of an implication,
unary temporal operators, parentheses and nested blocks, so a guard line inside
`all x | { ... }` is its own clause. `assert` bodies, `fun` bodies and command blocks are
not clauses. What the operands are is Alloy's answer: `all x: S | p ; q` is
`(all x: S | p) ; q`, two clauses. `tests/models/precedence.als` records such readings as
commands that Alloy decides. The id is `Paragraph#N` (N counts clauses in source order inside the
paragraph; an anonymous fact is `fact@L<line>`, a sig-appended fact `sig:<Name>`, a
second predicate of the same name `Name@L<line>`), with a line span. Each clause has a `role`:

- `mechanism`: in a fact, or in a predicate the facts reach;
- `property`: in a predicate only asserts reach;
- `run-only`: in a predicate only `run` commands reach;
- `unused`: in a predicate nothing reaches.

and a `kind`: `transition` (mentions `'` or `after`, stands after a `;`, calls a predicate that
speaks of the next state, or sits in one), `temporal` (another temporal operator) or `static`.

**Kill matrix.** For each mechanism or property clause, one mutant with the clause
replaced by `(no none)` (true), run against every check the clause can influence. `kills`
records the result per check. The clause `status` is:

- `critical`: some check flipped from UNSAT to SAT;
- `dead`: no check flipped, and none flipped when the clause was replaced by `(some none)`
  (false) either;
- `negative-position`: only the false replacement flipped a check, so the clause is used
  under a negation and deleting it strengthens the model;
- `premise`, `obligation`, `inert`: for property clauses, deleting it flips a check (it is
  a hypothesis of the assert), only falsifying it does (the assert checks it), or neither;
- `uncompilable`, `inconclusive`, `skipped` (`--only-clause`), `not-relevant`.

A dead clause can still sit in a core. Dead says the clause is deletable on its own; the
core is what is left after other clauses were deleted first, and the clause may be needed
once those are gone (two clauses that each imply the same thing: either can go, not both).
For every such clause the referee searches the clauses the core dropped for a smallest set
that makes the assert fail when deleted together with it, each step checked by the solver.
The clause gets `"redundant": {assert: [partners]}` and the report line reads
`redundant: in the core of A; deletable alone, not together with X`. It stays a finding:
one of the two is unnecessary.

A clause in a predicate that both the facts and the assert reach changes both sides at
once. Its entry has `"side": "both"` and two results: `delete` (both sides changed) and
`mechanism_only` (the assert runs against frozen copies of its predicates, suffix
`__frz`, so only the facts see the deletion). Either flip makes the clause critical; read
the pair to see which side the evidence comes from.

**Minimal sufficient core.** Per assert, a greedy deletion: empty whole facts, then whole
predicates, then top-level clauses, then inner clauses, keeping a removal when the assert
is still UNSAT and `run {}` is still SAT. What cannot be removed is the core. The assert
itself is held fixed (frozen copies, as above), so the core is a set of mechanism clauses
from which the unchanged assert follows. Each core clause is marked `restates`:
`verbatim` (its tokens occur in the assert or in a predicate the assert reaches),
`alpha-equivalent` (wrapped in its quantifiers and guards it equals a conjunct of the
assert up to layout, redundant brackets, bound names, the order of the sides of `=`, and
`no X` for `X = none`), `shared-pred` (it lives in a
predicate the assert reaches), `calls-assert-pred` (it calls a predicate the assert calls
directly) or `no`. A clause that only calls a predicate with clauses of its own
(`fact F { Gate }`) is marked `wrapper`. The core `size` counts clauses without wrappers. A
clause is the smallest piece the tool deletes, so four lines inside one `all x | { ... }`
count as four. Flags use this number and ignore wrappers. Deletions are tried in halves, and
a clause whose single deletion flipped the assert in the kill matrix is kept without a
solver call; every accepted removal is verified by the solver.

Deleting a clause weakens the model only where the facts use it positively. Under a
negation, `<=>`, the guard of an implication or in an expression, deletion can strengthen it:
with `accepted <=> gate`, an empty `gate` accepts everything, and an assert that says
"accepted" holds for the wrong reason. So a predicate that is not provably used positively
(through `and`, `or`, `;`, quantifier, `let` and temporal bodies and consequents only), or a
clause of one, is left out only if the assert also holds with it made false: on its own, and
together with every other such unit left out so far. At the end each one left out is tested
once more against the final core, and put back if it now matters. A clause that stays only
because of these runs is marked `kept: falsify-flips`.

What this establishes: the assert follows from the core with the left-out clauses made
true, with each doubtful one made false, and with all doubtful ones made false. It is better
evidence that the assert does not depend on them than deletion alone, not a proof. Other
combinations of truth values are not tried, and a clause under a quantifier can matter for
some values of the bound variable only, which neither constant shows. A core is then not
always minimal.

**Assert conjuncts.** A restated conjunct hides inside an assert whose other conjuncts
need many clauses. So each assert body is split into conjuncts in the same way,
entering only what distributes over `and` (`all`, `let`, the consequent of an implication,
`always`, `after`, `before`, `historically`), and each piece is wrapped back in its
quantifiers and guards. Every conjunct is checked as its own command at the scope of the
check: in the model (it must be UNSAT, since the assert is; otherwise the tool exits 2),
with every fact removed, and for its own core, reduced further from the core of the whole
assert. An assert with one conjunct is not analysed twice. `--skip-conjuncts` turns this
off.

**Does the assert imply its core?** The marks above compare texts and are easy to evade. So
the referee also asks the solver: in the core model, with every fact removed, does the
assert imply each fact statement that is left in the core, at the scope of the check? The
core implies the assert. If the assert implies all of the core too, the two say the same
thing, however each is worded, and the assert is flagged. The report gives `implied/testable`.
A statement of a sig-appended fact is not testable, because it speaks of `this`; then the
total is shown as well and the flag is not raised. The same is done per conjunct. It costs
one Alloy process per assert and per conjunct, which checks all statements. A single implied
statement means little: `always P` implies the clause `P` of an honest initial state.
`--skip-semantic` turns the test off.

**Shared vocabulary.** Per assert, the predicates and functions it references directly
and transitively, and which of them the facts also reach. Reported as the note
`shared-vocabulary`; it is not a finding.

**No-facts diagnostic.** Every fact removed: the asserts that stay UNSAT.

**Command sanity.** A `run` that is UNSAT, a result that contradicts `expect`, a check
with a counterexample and no `expect 1`, a scope of `0`.

**Self-check.** Before each run, [the tree check](#the-tree-check) compares the generated file with
what was meant. In addition the frozen copy of each assert that has one must hold in the unchanged
model. If either fails, or a conjunct of a holding assert does not hold, the tool stops there and
exits 2.

## Reading the report

`report.md` has one table row per check: base result, no-facts result, core size, how many
core clauses are transition clauses, how many restate the assert, how many core statements
the assert implies back, how many clauses are
critical for it, and its flags. A second table has one row per conjunct: line span, base
and no-facts result, core size, restating clauses and flags. Then the dead clauses with
line numbers, the other clause lists, the cores (conjunct cores indented under their
assert) and the commands. `report.json` has the same and the full kill matrix.
It contains no timings or absolute paths, so two runs on the same model give the same file, unless
solves were [killed or ran out of time](#solves-without-a-result).

Flags on an assert (each is a finding):

- `holds-without-facts`: UNSAT with every fact removed;
- `core-empty`: no fact or mechanism predicate is needed;
- `core-size<=N`: the core has at most `--max-core` clauses (default 3);
- `core-restates-assert`: every core clause that is not a wrapper is marked as restating;
- `core-partly-restates-assert: K of N clauses`: some are, not all;
- `assert-implies-core`: the assert implies every fact statement of its core, so it is a
  restatement of them;
- `core-has-no-transition-clause`: the assert is temporal, the model has transition clauses
  and the core has none. An assert is temporal if it, or a predicate or function it reaches,
  uses a temporal operator, `'`, `;`, or a `var` signature or field;
- `vacuous-scope`: the facts are unsatisfiable at the check's scope.

Flags on a conjunct (each is a finding that names the conjunct and its lines):
`conjunct-holds-without-facts`, `conjunct-core-size<=N`, `conjunct-core-restates-assert` and
`conjunct-implies-core`, with the same meaning for that conjunct alone.

Further findings:

- `dead clause`: a dead or inert clause;
- `unmeasured clause`: its mutant does not compile, so nothing is known about it;
- `unused predicate`, `run-only predicate`: no fact and no assert depends on it, so its
  clauses constrain nothing that is checked. An adversary nobody wired in looks like this.

The flags are measurements, not verdicts. A small core is expected for a narrow lemma. It
stays a finding, to be justified with `--allow`, even when no clause is marked as restating.

## Reading a model with Alloy's own parser

`reader.py` prints what Alloy's lexer, parser and type checker make of a model, as one JSON
document: the *tree file*. `AlsTree.java` writes it; it calls the classes inside the Alloy JAR,
serialises their structures and decides nothing about clauses; that is the work of `tree.py`.
The design is in `docs/rfcs/2027-01-01-referee-reads-models-through-alloys-parser.md`.

What it needs, and where it looks:

| Need | Looked for, in this order |
|---|---|
| the Alloy JAR | `--alloy-jar`, `$ALLOY_JAR`, then `../lib/app/org.alloytools.alloy.dist.jar` beside the launcher (`--alloy`, or the one `alloy-capped` would start) |
| Java 17 or later | `--java`, `$JAVA_HOME/bin/java`, `java` on `PATH`, then the runtime bundled with Alloy (`../runtime` beside the JAR) |
| `AlsTree.java`, compiled | `$ALS_TREE_CLASSES`, then `build/` here, then compiled into `build/` with the `javac` of a JDK at hand |

- **The JAR is pinned.** Its SHA-256 must be in `alloy-pin.json`, because the classes used are
  Alloy's internals and "6.2.0" names more than one JAR. `--unpinned-alloy` reads with another
  one. The JAR must also be of the version that the launcher reports: what reads the model has
  to be what solves it. To list a new JAR, add its entry and run `tests/test_reader.py`.
- **With a JDK** there is nothing to do: the first `read` compiles the one source file.
- **Without a JDK**, run `python3 reader.py build --docker` once. It runs `javac` in a JDK image
  pinned by digest, without network, with this directory and the JAR mounted read-only, and
  leaves the image as the only trace. It is never started on its own. Without Docker either,
  run `build --to DIR` on another machine, copy `DIR`, and set `$ALS_TREE_CLASSES` to it.
  Compiled classes are not committed or released. They are stamped with a hash of the
  source and the JAR; a stale directory is refused.
- **The runtime bundled with Alloy** has no `java` command; `jvm.py` starts it through
  `libjvm.so` with Python's `ctypes`. So a machine that can run Alloy needs no other Java.
- `read` starts one JVM for all its models (`AlsTree --serve`: one path per line in, one document per
  line out). It starts in half a second and ends after 3 seconds without a request; the referee's next
  file starts another.
- It runs through `alloy-capped`, with at most 512 MB of heap, but in a slice of its own
  (`alloy-capped_readers.slice`, 3 GB for all readers together) and without turns, so readers take
  nothing from the solves. Measured with eight referees at once on a model of this repository, with a
  stand-in for the solver: before, the eight readers held 3.9 GB of the solves' slice, idle or not.
  Now they hold nothing there; in their own slice they use 2.3 GB (0.3 GB each) while they read one
  file after another, and nothing 3 seconds later.

Exit codes of `reader.py`: 0; 1 when Alloy refuses a model (the document then has an `error`);
2 when something is missing, unlisted or broken, with a message that says what to do.

### The tree file

Schema `tauten.alloy-tree/1`. `tests/trees/` has complete examples. Offsets are half-open
`[start, end)`, in Unicode code points into the file's text as Alloy read it (`\r\n` and `\r`
are `\n`, other control characters are spaces).

```text
document  = { schema, alloy: { bundle_version, git_sha, jar_sha256 },
              files: [file], paragraphs: [paragraph], commands: [command], targets: [target],
              unresolved: [{ file, at, n }], warnings: [{ file, line, column, message }] }
          | { schema, error: { kind: "syntax" | "type" | "fatal", file, line, column, message } }

file      = { path, role: "root" | "local" | "library", module, text_sha256,
              tokens: [[start, end]] }         # null for a library file
paragraph = { id, file, kind, name, at,        # in the order of the source; at of a sig starts at its name
              name_at,                         # pred, fun, macro, assert
              private, params: [{ n, at, bound }],  # pred, fun, macro (a macro's have no bound)
              returns: node,                   # fun
              fields: [{ name, at, var, bound }], var, private,   # sig, enum; at is the field's name
              sig,                             # sigfact: id of its signature
              module, alias, opens,            # open: opens is an index into files
              body: node }                     # fact, sigfact, pred, fun, assert, macro
kind      = "sig" | "sigfact" | "fact" | "pred" | "fun" | "assert" | "macro" | "enum" | "open"
node      = { c, op,                           # Alloy's class and operator
              at,                              # its text, with balanced brackets; absent if synthetic
              raw,                             # Alloy's own span, where it differs
              block: true,                     # { }
              implicit: true,                  # the conjunction of a block's items
              seq: true,                       # the AFTER that a `;` produced
              n, to: [target index],           # a name, and what it refers to
              v | s,                           # a number or a string
              decls: [{ names: [{ n, at }], disj, bound: node }],   # a quantifier
              let: { n, at },                  # kids are the value and the body
              kids: [node] }
command   = { index, file, kind: "check" | "run", label, labelled,
              target: { para } | { block: true }, body: node, at, target_at,
              scope_at,                        # the text after the target, without `expect`
              scope: { overall, bitwidth, maxseq, steps: [min, max], sigs: [{ sig, exact, from, to }] },
              expect, follows }                # follows: the command before `=>`
target    = { kind: "pred" | "fun" | "field" | "sig" | "var" | "macro" | "builtin",
              name, file, para, decl, var }    # decl: the declaration
```

An empty `to` means that Alloy's tree does not say what the name is; the name is then also in
`unresolved`. It happens where Alloy simplifies a formula while checking it (`Node <: next`
becomes `next`). Treat such a name as unknown.

### The tree check

Every file that the referee writes for Alloy (a mutant, a core, the model
without facts, the frozen copies and the appended commands) is read back by Alloy's parser before
it is solved, and its tree is compared with what the referee meant. `treecheck.py` states the
intention in nodes of the model's own tree: this clause is the constant `(no none)`, this paragraph
is gone, this paragraph is a copy in which these names refer to the copies, this command has the
parsed scope of that one. Everything else must be as it was, and every name must refer to the same
declaration. A difference is an error of the tool, not of the model: exit 2, with the file and the
first difference, and nothing is solved.

`tests/test_treecheck.py` plants faults that Alloy accepts (an edit one token off, an edit in a
comment, a frozen copy that reaches the original, a scope that lost a word) and expects each to be
caught. `tests/check_trees.py MODEL.als...` runs the check on every file generated for a model, with
the solver replaced, and prints the time it takes: 10 ms a file for a toy model, 25 to 50 ms for a
model of 100 to 400 clauses.

## From version 3 to version 4

Version 4 reads models through Alloy's parser; version 3 had a tokenizer. What changes for a user:

- **Clauses can be finer**, and then the numbers after them in the same paragraph move: at `;`, in
  a `let` without a bar, and for two formulas on one line.
- **Restatement findings can increase.** Two formulas now count as the same when Alloy reads the same
  tree: `implies` and `=>`, `s.held` and `held[s]`, `next[s]` and `this/next[s]`, an `else` with and
  without braces. An assert that copies a clause in another spelling was missed before.
- **A name is what Alloy says it is.** A field that shares its name with a predicate is no longer
  read as a call of it.
- **A cache of version 3 is refused** (exit 2): the generated files differ. Delete it or use another
  `--out`. An `--allow` file without a version may be refused, as described below.
- In `report.json`, `version` is `"4"`, `splitter_selfcheck` is now `selfcheck`, and `parser` (the
  Alloy JAR that read the model) and `tree_check` are new.

`tests/reader-differences.md` lists every difference between the two versions on 49 models.

## Exit codes

- `0`: no findings, or every one is allowed with a reason. This means no flag was found, not that
  the asserts test anything.
- `1`: findings exist; they are printed one per line on stdout.
- `2`: tool or parse error, the model does not compile, a part of the parser is missing or
  unlisted, the tree check or the self-check failed, or the cache or the `--allow` file is from
  another version.
- `3`: something was inconclusive: a solve has no result, because of a timeout, a kill, a crash or a turn
  that did not come. Also when a file could not be written, as on a full disk. This wins over 1: findings may be listed, but the run is not complete.

`--allow FILE` takes the findings that are accepted. Every entry has a mandatory `reason`, and is
one of:

```json
{"version": 4, "allow": [
 {"id": "Enter#1", "text": "World.pc[p] = Idle", "reason": "..."},
 {"id": "ScenarioPredicate", "reason": "..."},
 {"pattern": "World \\. lastStep ' = \\w+", "reason": "trace label, read by the run commands"},
 {"assert": "Mutex", "flag": "core-size<=3", "reason": "..."},
 {"assert": "Mutex", "conjunct": 2, "flag": "conjunct-core-size<=3", "reason": "..."}
]}
```

The version is that of the report. A plain list, as versions up to 3 took, is accepted when none of
its entries can have moved to another clause, that is when every entry with a clause number
(`Enter#1`) or a `conjunct` has a `text`. Otherwise it is refused, and the message lists the entries.


- `id`: a clause, or an unused or run-only predicate. `text`, if given,
  must match the clause (white space is ignored), so an entry does not silently move to another clause when the
  paragraph is edited.
- `pattern`: a Python regular expression for the whole text of a dead, inert or unmeasured
  clause, as the report prints it (tokens separated by single spaces). A pattern that
  matches any text is refused. The tool recognises no trace labels by itself: an author
  could call any dead clause one.
- `assert` and `flag`: one flag, without the part after a colon; with `conjunct`, a flag of
  that conjunct (`text` may pin its text).

What an entry covers is not a finding. It is listed with its reason in the report, under
"Allowed clauses and predicates", "Clauses allowed by pattern" or "Allowed assert
flags". An entry that covers nothing is stale, which is a finding. Command issues cannot be
allowed.

With `--only-assert` or `--only-clause` the verdicts cover only the selected part: a
clause is then dead with respect to the selected checks.

## Running it

Results are cached in `DIR/cache.jsonl`, keyed by a hash of the mutant text, the text of
every locally opened module, the command, the Alloy version and the solver, so an
interrupted run resumes and a second run costs nothing. A timeout is cached with its limit
and retried when the limit is raised, unless the shared slice was stalled on memory for more than a
tenth of that time; that one, a kill, a crash and a solve that never started are not cached.

**Caches from before the progress line was required are solved again, once.** Earlier versions of the
referee took a command without that line for UNSAT, and with `--solver CNF`, `KK` or `electrod.elo` they cached every
command that way. Nothing in those entries tells a good result from such a one. So each entry now names
the rule by which its result was accepted (`rule`), and one without it, or with an older one, is not used. The same holds
for old cached timeouts, which may have been spent waiting for memory. The log says how many entries are left
out. Nothing has to be deleted. Reports made by earlier versions with these three solvers are wrong; run
them again with a solver that solves. In old reports, `aborted` mostly means what is now `killed`.

The report is rewritten after each phase, in this order: base, no-facts, self-check and
conjunct base/no-facts, paragraph-level core, kill matrix, clause-level core, redundancy
of dead core clauses, conjunct cores, the semantic test.

Alloy runs under `nice -n 10` (19 through `alloy-capped`). `--jobs` defaults to 1 and is
refused above a quarter of the cores, or above 4, without `--force`; on a shared machine keep it
at 2 or less. `--solver NAME` is
passed to Alloy (`alloy solvers` lists the names); the default is Alloy's own. The 1-minute
load average is printed at start.

### Solves without a result

A result counts only when the Alloy process exits with 0, its `receipt.json` lists the command, and its
progress log has the line that Alloy prints after solving that command, with the same result. The receipt
alone is not enough: a command that was not solved stands in it like an UNSAT one. With `--solver CNF`,
`KK` or `electrod.elo`, which only write a file, Alloy exits with 0 and no command has a result. Anything else is never a pass or a killed mutant, and is called
what it is:

| `report.json` | What happened | What the referee does |
| --- | --- | --- |
| `killed` | a signal ended Alloy (named in the message), or the watchdog below did | after a signal, solves it again, up to twice, each time with a new turn |
| `timeout` | no result within `--timeout`; the message says if the slice was stalled on memory meanwhile | |
| `not-started` | no turn in `alloy-capped` | |
| `aborted` | Alloy ended by itself without a result | |

`no_result` in `report.json` counts them, with how many were `rerun_to_an_end`, and lists under
`unfinished` those that have no result in the end. While that list is not empty the exit status is 3,
also when the clause or assert was decided by another command. The same counts are in `report.md` and,
when they are not zero, on stderr, with the number of processes that the kernel killed in the
shared slice during the run.

To solve what is missing, run the referee again with the same `--out`. **For a `timeout`, also raise
`--timeout`**: it is cached, so the same limit gives the same answer and exit status 3 again. Only a
timeout in a slice that was stalled on memory is not cached. A slice that is short of CPU is not noticed, so a solve
that was only slow for that reason is cached as a timeout too.

The time limit applies per command, and the wait for a turn does not count: a batch whose results stop
arriving is killed and its commands are rerun one by one.

Memory: `--heap-gb G` (default 3) sets `JAVA_TOOL_OPTIONS=-Xmx<G>g` for the child, and the
referee kills any Alloy run whose processes together pass G + 1 GB resident, so a launcher
that waits for the JVM in a child process is covered. Some Alloy launchers
remove `JAVA_TOOL_OPTIONS` from the environment before starting the JVM (the Alloy 6.2
native launcher does); then `-Xmx` has no effect and the watchdog is the only limit per process;
`alloy-capped` limits all of them together. The start-up log says which case applies. The watchdog reads `/proc` and is absent elsewhere.

Cost: one Alloy process per clause for the kill matrix (two for a dead clause), with all
checks in the same process, plus roughly `2 x (core size) x log(clauses)` single-check
runs per assert for the core, and about `2 x (assert core size)` runs per conjunct. The
semantic test adds one run per assert and conjunct. Each
predicate not provably used positively adds a few falsification runs to every core. A model
with 150 clauses and a 60-second check takes hours. Use `--only-assert`, `--only-clause`,
`--skip-conjuncts` and `--skip-core` to cut a run down.

## Known limits

What deletion cannot see:

- **An adversary held back by a guard.** Take a system with a bug and an adversary with one
  guard too many, which forbids the very step that would expose the bug. Every check
  passes. Deleting the guard makes a check fail, so the guard is reported as `critical`,
  exactly like a guard the system needs. The tool cannot know which of the two it is. What
  catches this is a witness of the attack: a `run` with `expect 1` in which the adversary
  attempts the forbidden step in a state that matters (a crash inside the critical
  section), and the system refuses or survives it. Write one per adversary action, and read
  every critical guard of an adversary as a claim about the world.
- **What the model leaves out.** A missing adversary, state or assert has no clause to
  delete.
- **Partial restatement.** `assert-implies-core` needs every statement of the core to follow
  from the assert. Adding one honest premise to a restated assert clears the flag for the
  whole assert; only the conjunct analysis finds the restated part, if it is a conjunct.
- **Opened local modules.** Their text is part of every run, but their clauses are not
  deleted or listed, and their facts stay in the no-facts runs. So an assert that an opened fact
  supports is flagged `holds-without-facts`, and a transition system in an opened module does not
  count as one (`core-has-no-transition-clause` is not raised).
- **Guards inside coarse clauses.** A dead guard in a clause that is kept whole (see
  below) is hidden by its neighbours: the clause as a whole is critical.

Other limits:

- **How many runs can share one cap.** Any number may be started; they solve a few at a time, one per
  5 GB by default, so 2 in 12 GB, and the others wait. The number leaves room for runs that reach the
  watchdog's 4 GB; a larger `--heap-gb`, or direct runs, can still pass the cap. Measured with real solves of
  about 3 GB each, three referees in a slice of 6 GB: three at once, 3 solves killed in 97 s; two at once, 1
  killed in 74 s; one after another, which is now the default there, none killed in 78 s. The wait for
  the memory pressure to fall did not prevent those kills: without swap, the kill comes before the
  stall is long enough to be seen. It only helps against slow stalls. Eight referees on
  `TautenVerifier.als` (at most 0.8 GB a solve), two at once: no kill and no stall. Not measured: large
  models in 12 GB, and runs that are short of CPU.
- **A turn has no time limit of its own.** The referee ends its solves at `--timeout`, and when it is
  interrupted or terminated. A direct run, or one whose referee was killed with SIGKILL, keeps its turn
  until Alloy ends; `alloy-capped --limits` shows how many run. Start direct runs under `timeout`.
- Both branches of `implies ... else` are one clause with their condition, although each could be
  entered. A dead line in a branch is not reported.
- The operands of `or` are one clause, and so is what stands under `not`, `no`, `one`, `lone`, `<=>`
  or a binary temporal operator.
- A statement of a sig-appended fact speaks of `this` and has no form outside the signature, so the
  semantic test cannot ask whether the assert implies it, and `assert-implies-core` is never raised
  for a core that has one.
- Alloy drops some names while it simplifies a formula (`Node <: next` becomes `next`). Such a name
  is listed as unresolved in the tree file, counted in the report, and treated as no reference.
- A model inside a Markdown file is refused.
- An assert conjunct under `some`, `eventually` or `once` is not split further, and a
  conjunct core of size at most N is flagged even when the conjunct is a narrow lemma.
- `alpha-equivalent` compares trees after numbering bound names; of operands it reorders
  only the sides of `=` and `!=`. A reworded copy is caught by the semantic test.
- Deleting a conjunct under `some x | ...` leaves `some x`; deleting every clause of a
  block leaves the enclosing quantifier or guard in place.
- Guards (antecedents of implications), signature declarations, field multiplicities and
  `fun` bodies are not mutated. Only deletion and falsification are applied; there is no
  operator or constant mutation.
- References are resolved by Alloy, with types, so a field and a predicate of one name are told
  apart. Overloaded predicates still count as one in the reference graph and in the frozen copies: an
  overload that nothing calls is not reported as unused when another one is called.
- Top-level `let` macros are followed for reachability but their bodies are not split or mutated, so a dead line in a macro is not reported, and
  a macro or function shared by the facts and the assert is not marked as restating.
- A module declared with a path (`module a/b/C`) is written under `mutants/a/b/`, and
  locally opened modules are copied to `mutants/` by their open path; parametrised local
  modules and opens outside the model's root are not handled.
- `transition` is a syntactic notion (`'`, `after`, `;`). The tool does not know which
  transition is the adversary.
- Dead means dead at the scopes of the model's own commands.
