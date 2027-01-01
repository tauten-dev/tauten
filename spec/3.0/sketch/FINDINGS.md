# What the interfaces of 3.0 cannot carry

A dry run of the draft in `docs/architecture/3.0` and `docs/wiki/3.0`, at the commit this branch starts from. The interfaces were written down as Rust that type-checks, and the skeletons of three programs and the two worked examples were written against them. This page lists what did not go. It proposes the smallest addition at each point and redesigns nothing.

`./check.sh` repeats all of it and fails when an outcome changes. A citation `05:50` is line 50 of `docs/architecture/3.0/05-*.md`; `w05:129` is line 129 of `docs/wiki/3.0/3.0-05-*.md`.

| Crate | What it is |
|---|---|
| `iface`, `iface-macros` | every Rust item the pages show; compared with the pages by the tool |
| `proposed` | additions that no page has, kept apart, so that the skeletons could be finished |
| `batch`, `cargo-tauten`, `interactive` | the skeletons; `strict.rs` in each uses the pages' interfaces only, the rest uses the additions |
| `pool`, `publish` | the two worked examples, run |
| `tool` | compiles the pages' snippets, checks the evidence of each stop, checks Rule B, counts the cost |

## The short answer

1. **No product can be built with the configuration on page 10.** It wraps the compiler for workspace members only. The library is a dependency, so its own guard stops the build (A-01).
2. **None of the three programs can be written.** With the pages' interfaces alone, the batch tool stops at its arguments, at printing, and at the first sub-directory. The terminal tool can do nothing. tauten reaches its policy file and its result file, and nothing in between.
3. **tauten cannot be built under its own rules from the first commit.** Besides the stops marked T, all 10 public kernel functions that the pages show for tauten's own crates break Rule B.
4. **Both worked examples fail**, each in a worse way than one wrong line (section d).

## (a) Snippets

31 pages have 20 Rust blocks. 11 compile as printed, given imports. 19 compile after the page's own ellipses are filled in (a body `{ .. }`, a signature without a body, a value `= ..`, the imports of a nested module). One does not:

- **03:27**, the library's interface. It shows methods of `Pool`, `Handle`, `Brand`, `BrandedVec` and `Id` and never shows the types. It also uses `io` without an import.

All 5 TOML blocks parse. The 66 blocks of mathematics and plain text are not checked.

Compiling shows less than it seems to: **the blocks use 52 names that no page defines**, and they compile because `iface/src/named_only.rs` guesses them. Among them are `Slot`, `EntryName`, `Bytes`, `FsError`, `Caps`, `Config`, `World`, `Data`, `Policy`, `Coverage` and `RecordDir`. The full list is in `expected/pages.txt`.

Two places compile and do not mean what they say:

- 04:36, `#[tauten::impossible(..)]` stands on no item. Rust attaches it to the next one, the observation of another function.
- 03:34 shows the capabilities as unit structs. As printed, any module can write `cap::WriteDir` and hold one.

`check.sh --strict` is the check to switch on when the pages are repaired: it fails while any block does not compile.

## (b) Places where two pages disagree about one item

| Item | One place | Another |
|---|---|---|
| `Slot` | tauten's own type, in `fs::Request` (03:38) | has the product's `Store` as a member (05:50) |
| `Action::Exit` | carries an `ExitCode` (05:45) | carries nothing (w00:26, w00:86) |
| moves of others | `others` returns worlds (05:75) | returns worlds, each with an optional event (w00:62) |
| getting a capability | `open_ambient` on `WriteDir`, "the only way to get one" (03:36) | `ReadDir::open_ambient` and narrowing functions (w03:80) |
| writing in place | `Write { dir, name, bytes }` (03:39) | "no request that writes a destination in place" (w03:128) |
| a refined type's functions | `try_new`, `lit`, `get` (03:29) | also `into_inner` and, on request, deserialization (w03:68-69) |
| the pool | `new`, `insert`, `get` (03:48-49) | also `remove`, on which the whole example rests (w03:115) |
| a branded vector | `new`, `push` (03:47) | also `check(n)` (w03:103) |
| calls that `main` may make | mint, table, loop (w05:19) | also mint an `Issuer` (w03:114) |
| `Record` | claim, evidence, engine, header (06:34) | valid when its *key* equals this run's (w06:39) |
| who writes a `stated` record | no engine (w04:75) | valid only from a pinned engine (w06:39) |
| `tauten-verdict` | no dependencies (06:30, 13:25) | holds a `Header` of `tauten-facts` (01:29), which depends on it (13:26) |
| an engine adapter | runs the engine and writes into a directory (04:49) | its crate has the empty budget (11:24) |
| a bound | one size (w04:50) | three numbers: commands, crashes, depth (w05:107) |
| programs | `cargo-tauten` only (13:36) | also `tauten-rustc` (10:37) and `tauten qualify`, `tauten compare` (12:30, 07:45) |
| the pool kernel's signatures | `&[SlotMeta]`, with a bare index and generation (w00:149) | a collection or a scalar in a public signature is red (w03:155) |

## (c) Where each program stopped

The most ordinary thing first in each table. "Variant" names the one of section (e) that removes the stop. The addition is a **proposal**. "By reading" means that no run shows it.

### Any product
| | It must | What forbids it, or is missing | Smallest addition (proposed) | Variant | In the reviews | Evidence |
|---|---|---|---|---|---|---|
| A-01 | depend on the library and be built by `cargo check` | 10:37 wraps the compiler for members of the workspace only; the library is a dependency, so the flag is not set and its `compile_error!` (10:42) fires in every product | `rustc-wrapper`, which also covers dependencies; the reader then decides by package whether to write facts | - | **no** | output `expected/wrapper.txt` |
| A-02 | run `cargo doc` | the documentation tool is not the compiler and no wrapper of 10:37 covers it, so the same `compile_error!` fires | the error only outside documentation builds, or a flag for the documentation tool in the same file | - | **no** | output `expected/wrapper.txt` |

### `sketch-batch`: arguments, a policy, a tree of signed claims, a ledger file

| | It must | What forbids it, or is missing | Smallest addition (proposed) | Variant | In the reviews | Evidence |
|---|---|---|---|---|---|---|
| B-01 | answer `--help` and `--version`; take flags, subcommands, a file named by a flag | Rule I3 (w05:19): `main` may not look at arguments; `Ambient::Arg(1)` opens a directory called `--help` (05:50) | a pure phase before `step`, from arguments to a command and capabilities, or to an output and a status | configure | yes | by reading |
| B-02 | print a line to standard output or standard error | no request in the vocabulary (03:38-41); page 06 prints a summary and w05:164 compares "the output" | `Print { to, text }`, which can fail (a closed pipe) | - | yes | no-print.rs fails with E0599 |
| B-03 | turn `check --policy p` into the kernel's `Command` | 05:51 "reads the command" and 05:40 make the type the product's; no function on any page makes one from the arguments | the same phase; or a function of the `Kernel` trait from arguments to `Result<Command, Usage>` | configure | **no** | no-command-from-arguments.rs fails with E0271 |
| B-04 | name two places: the repository and the policy's directory | `Slot` is in tauten's own request type (03:38) and has a product's name as its member (05:50); it cannot be both | a slot type of the product: `Request<S>`, or a name made from a literal | configure | **no** | second-slot.rs fails with E0599 |
| B-05 | hold a directory to read and one to write, or a directory and a program | 05:50: the table is an array, and the elements of an array have one type | one sum type of capabilities, or a builder; or no table in `main` | configure | **no** | two-capabilities.rs fails with E0308 |
| B-06 | read a file in a sub-directory; walk a tree | every request names one entry of one slot (03:38-41); `List` takes no path | a path of several entries in every request | - | yes | by reading |
| B-07 | tell a file from a directory in a listing | `Names(Names)` (03:42) carries names only | a kind beside each name | - | **no** | by reading |
| B-08 | compare the exit status of a replayed run with the model's (w05:164), or print it | `Action::Exit(ExitCode)` (05:45): an `ExitCode` has equality, and neither a hash nor a number that can be read | tauten's own status type, turned into an `ExitCode` by the loop | - | **no** | compare-exit.rs fails with E0277 |
| B-09 | end within N steps when the number of files is not known | `within = 12` (05:58) is a constant; the steps of a batch tool grow with its input (24 + 2 a file here) | a bound that is a function of the starting configuration | - | **no** | test `the_number_of_steps_grows_with_the_tree` |
| B-10 | name a fixed file, `policy.txt` | `lit::<const V>()` (03:29) needs a constant parameter, which cannot be text on stable Rust; `try_new` can refuse, so the kernel has a branch that never runs | a macro that checks the literal while it expands | - | **no** | text-literal.rs fails with is forbidden as the type of a const generic parameter |
| B-11 | make or read a `plain` value in another module | `pub struct Raw(u64)` (03:30) has a private field, and the page says what `refined` generates and nothing for `plain`; a public constructor taking a `u64` is red by Rule B | generate `new` and `get` for `plain`, and exempt what a tauten macro generates | - | **no** | plain-elsewhere.rs fails with E0603 |
| B-12 | give a case for a decision that takes a name, a list, or anything else that owns memory | "a case is a committed input, written as a Rust constant" (w04:140); such a value cannot be built in a constant | let a case be a function without arguments | - | **no** | case-of-owned-text.rs fails with E0015 |
| B-13 | react to a missing file otherwise than to a forbidden one | `FsError` (03:42) is defined on no page | a closed list: not found, exists, denied, other | - | **no** | by reading |
| B-14 | learn that publishing failed | `publish` has a request and no answer (03:44) | `Answer::Failed` for every composite request | - | **no** | by reading |
| B-15 | have any refined type in a public place | Rule B (w03:155): the generated `try_new(u64)` and `get() -> &u64` are public functions over bare types | exempt the functions whose origin is a tauten macro | - | yes | output `expected/rule-b.txt` |
| B-16 | name `Action`, `Request`, a path or a text of tauten in a public signature | a domain type is "defined in the workspace" (w03:149) | count the library's own data types as domain types | - | yes | output `expected/rule-b.txt` |

### `sketch-cargo-tauten`: the tool itself

| | It must | What forbids it, or is missing | Smallest addition (proposed) | Variant | In the reviews | Evidence |
|---|---|---|---|---|---|---|
| T-01 | make the directory of a run | no request makes a directory (03:38-41); 13:69 writes `target/tauten/run/<nonce>/records/` | `CreateDir`, which fails when it exists | - | yes | create-dir.rs fails with E0599 |
| T-02 | start the compiler and the engines | `Subprocess` is a type (03:34) with no request and no answer on any page; the same holds for `Clock`, `Entropy` and `Environment` | `Run { program, args }`, answered with the status and the output | - | **no** | start-a-program.rs fails with E0599 |
| T-03 | make the run's nonce | `Entropy` has no request, as above | `Random`, answered with 16 bytes | - | **no** | by reading |
| T-04 | find the workspace above the working directory, and the target directory that Cargo chose | a capability is opened in `main` from an argument, a variable or a fixed path (03:35); neither is known before an effect | a root "nearest directory above that holds `Cargo.toml`", and a request that opens a directory below a slot | - | **no** | by reading |
| T-05 | end with 0 only through a `Green` | 06:40 has a function that consumes `Green`; the program ends by `Action::Exit(ExitCode)`, which any arm of `step` can build, and `--help` needs 0 as well | two ways to end with 0: one that carries a `Green`, one that is only reachable before a check is asked for | - | **no** | by reading |
| T-06 | record that a law is stated | w06:39 accepts a record only from a pinned engine; w04:75 says no engine writes this one | a second constructor of records, for the derivation | - | yes | test `a_stated_record_is_valid_only_if_it_names_an_engine_that_did_not_write_it` |
| T-07 | drop a record whose key is not this run's | w06:39 compares keys; `Record` (06:34) has no key, and `verdict` (06:36) is given neither the run's header nor its keys | a type `ValidRecord` that only the check of validity makes, and `verdict` over that | - | **no** | record-key.rs fails with E0609 |
| T-08 | compile `tauten-verdict` first, with no dependencies | its `Record` holds a `Header` (06:34), which is a type of `tauten-facts` (01:29), which depends on `tauten-verdict` (13:26) | move the header, the hash and the subject's key into `tauten-verdict` | - | **no** | by reading |
| T-09 | keep the engine adapters under the empty budget | `Engine::check` (04:49) runs the engine and writes into a `RecordDir`; 11:24 gives its crate no effects and Rule I4 one per path | an adapter is two pure functions: claim to program and arguments, output to record | - | **no** | by reading |
| T-10 | survive an engine that never ends | a request has no time limit, and a model whose every request is answered cannot show the hang (w00:66) | a limit in the request, and the answer `TimedOut` | - | yes | by reading |

### `sketch-interactive`: a terminal, a key loop, a timer, a child process, a history

| | It must | What forbids it, or is missing | Smallest addition (proposed) | Variant | In the reviews | Evidence |
|---|---|---|---|---|---|---|
| I-01 | put the terminal in raw mode, learn its size, draw | no capability for a terminal (03:34) and no request | `EnterRaw` (answered with the size), `Draw`, `LeaveRaw` | - | yes | raw-mode.rs fails with E0599 |
| I-02 | receive a key press | `Event` is the product's type (05:40) and the loop is tauten's: nothing makes one. And `others` (05:75) lost the event that w00:62 gives it, so no explorer can deliver one either | tauten's own event type, and `others` returning a world with an optional event | - | **no** | make-an-event.rs fails with E0271 |
| I-03 | wait for the next key | the progress claim (w05:129) wants every quiet run to end with no process | a second mode of the claim, and a stated quit event | modes | yes | test `a_kernel_that_waits_for_a_key_never_has_the_pages_progress` |
| I-04 | redraw a clock once a second | `Clock` has no request, and no event is a tick | `TickEvery`, answered at once; ticks are events | - | **no** | by reading |
| I-05 | read keys while a child runs, and stop the child | one request at a time, answered before the next input (w00:39); w05:232 states the limit | `Spawn`, answered at once with a name for the child; its end is an event; `SendSignal` | - | **no** | by reading |
| I-06 | give the terminal back when killed | the rule (kill) (w00:89) gives the kernel no input, and has one kind of kill; a signal that can be caught is not an event | catchable signals as events. For the other kind no kernel can do it: a second process must, and the claim has to say so | - | **no** | test `after_a_kill_the_terminal_stays_raw` |
| I-07 | add a line to a history file | no request adds to a file (03:38-41); writing it whole again loses what a second instance added | `Append` | - | **no** | append.rs fails with E0599 |
| I-08 | keep a pool, or an open obligation, in the state | `step(&State) -> State` (05:42) has to copy what it keeps; `Pool` has no clone (w03:116) and an obligation must not have one | `step(State, Input) -> (State, Action)` | - | **no** | pool-in-state.rs fails with E0507 |
| I-09 | make the first pool | `Pool::new` needs an `Issuer` made in `main` (w03:114); `init()` takes nothing (05:41), and Rule I3 does not list the issuer among the calls of `main` | `init(issuer)`, or an issuer that the loop hands in with `Start` | - | **no** | issuer-into-kernel.rs fails with E0050 |

### The two examples

| | It must | What forbids it, or is missing | Smallest addition (proposed) | Variant | In the reviews | Evidence |
|---|---|---|---|---|---|---|
| X-01 | write "the destination is old or new" over a configuration | `Config` is `(s, w, p, q)` (w00:75): `old` is in none of them, and `World` (05:62) has neither a parameter nor an operation | a history of publications beside the configuration, and a world type made from the kernel's capabilities | - | yes | ask-the-world.rs fails with E0609 |
| X-02 | state "a freed handle is never live again" | a law sees one call (w04:280), and the one on the page does not imply it | see the pool section | - | yes | output `expected/pool.txt` |
| X-03 | enumerate "every table of at most 4 slots" (w04:256) | size counts lengths and nesting (w04:50), so one slot already has 3 * 2^64 values | the generation's type as a parameter of the kernel, or a stated finite set of representatives, printed | - | **no** | by reading |
| X-04 | explore any product's kernel with tauten's one explorer | `Data` (05:40) is named and not defined; an explorer needs equality, hashing and a copy of every state | give `Data` those supertraits | - | **no** | explore-any-kernel.rs fails with E0599 |

With the additions, all three run to their end in tests. The batch tool also runs as a program, and its output, status and ledger equal those of a direct version in every case tried.

## (d) The two worked examples, run

### The pool (w04:230-273), on `crates/tauten-pool-kernel`

Every table of at most 2 slots and every handle, with generations 0, 1, MAX-1 and MAX. Full output: `expected/pool.txt`.

| Version of `free_slot` | The page's law | Dead after one more `alloc` | Spent handles only grow | Breaks the promise after |
|---|---|---|---|---|
| shipped | accepts | accepts | accepts | never |
| wraps the generation (the page's mutant) | **accepts** | **accepts** | rejects | `free`, `alloc`, from a slot at MAX |
| **leaves the generation alone** | **accepts** | rejects | rejects | `alloc`, `free`, `alloc`, from nothing |
| sets other free slots back to 0 | **accepts** | **accepts** | rejects | 5 operations from nothing, 2 from a prepared table |
| raises by two | accepts | accepts | accepts | never |
| never frees | rejects | rejects | rejects | never |

- **The page is wrong about its witness.** At the table with a slot at MAX, the mutant leaves the slot free at generation 0. No handle is live there, so the law holds.
- **The law does not need the edge case to fail.** It accepts a `free_slot` that never raises the generation, which is the one thing the function is for.
- **The grade is true and worthless.** The law does determine the function up to liveness. The observation is what is wrong: equal live sets now do not stay equal after the next `alloc`.
- **A law of two calls is not enough.** "Free, then allocate: the freed handle is dead" rejects the version that keeps the generation. It misses the page's mutant, because there the handle that comes back is an older one, `(0, 0)`, and not the one just freed.
- **What is enough, proposed:** a law of one call over a richer view. Call a handle spent when its generation is below the slot's, or its slot is retired. Then `free_slot` makes the freed handle spent, and no spent handle stops being spent. This rejects all three bad versions and still allows raising by two.
- **An observation that survives later operations** is "what is live, and what the next allocations will issue". The three bad versions differ from the shipped one under it, so the grade would have failed. It also tells raising by two apart, so it is finer than the promise.
- **Exploring sequences** finds the version that keeps the generation at depth 3 from an empty table. It cannot find the page's mutant from an empty table, since that takes 2^64 frees. It finds it at depth 2 when the start is a table at MAX that carries its history. So the explorer needs chosen starts, and the history has to be part of the promise.

### Atomic publication (w05:198-223)

The model of w05:44-66 as a state machine, and an explorer over at most 3 commands and 2 crashes, with failing requests and four starting directories. Full output: `expected/publish.txt`. Depth counts transitions of w00:83-92.

| Order of requests | Bound | Old (as seen at the start) or new | Whole | Acknowledged value, or a later one |
|---|---|---|---|---|
| the page's | 1 command, 1 crash | holds | holds | holds |
| the page's | 3 commands, 2 crashes | **broken at 9** | holds | holds |
| the page's | 3 commands, no crash | **broken at 11** | holds | holds |
| no sync of the data | 1 command, 1 crash | broken at 6 | broken at 6 | broken at 6 |
| no sync of the entries | 1 command, 1 crash | **holds** | holds | broken at 8 |
| no sync of the entries | 3 commands, 2 crashes | broken at 9 | holds | broken at 8 |
| sync of the entries first | 3 commands, 2 crashes | broken at 11 | holds | holds |

- **The reported run is there:** A durable; publish B; kill after the rename; begin to publish another value; power loss; a reader sees A.
- **It breaks earlier than that.** The page's claim is also about what is durable. It is false as soon as the second command *starts*, before its first request and before any power loss.
- **It needs no crash.** If the last sync fails, the first command ends with an error, and the second starts in the same state.
- **No order of requests repairs it**, because the claim breaks before the kernel has moved. Syncing the entries first does not help. Reading "old" as the durable value fails at the same depths.
- **The claim cannot be written down either.** `old` is in no field of a configuration (X-01).
- **It misses a mutant that 05:94 promises to catch.** Without the sync of the entries, one command and one crash pass. With more commands the mutant breaks at the same depth as the correct kernel, so the claim does not tell them apart.
- **What holds, proposed:** two claims with a history. The destination is always some requested value, whole. And it is the last acknowledged value or one requested since. Both hold for the page's order over 52,440 configurations, and the second catches the missing sync.
- **w05:223 is wrong twice.** It says that killing never finds the missing data sync. By the page's own invariant it is found at depth 7 with no crash at all. And it is found at depth 6 in transitions, not 4; the page does not say what a depth counts.
- **A start that w05:38 allows breaks the claim at depth 1:** a directory in which another program's rename is still pending.
- The page's table (w05:208-213) is right, row by row. Quiet progress holds: from 2,126 worlds, every command ends published within 9 transitions.

## (e) Three variants, tried

**1. A pure `configure(args, env)` before `step`.** In all three skeletons.
- Removes B-01, B-03, B-04 and B-05, so `--help` works, and `main` names the product and does nothing else.
- Does not remove the need to narrow at run time. A pure function cannot know where the workspace is or where Cargo puts its output. The tool needed two kinds of root that the shell resolves by looking (T-04), and it still makes the run's directory from `step`, since its name comes from entropy (T-01).
- Does not settle aliasing. Two slots overlap in both batch tools: by default the policy lies in the repository, and the output always lies below the tree. The model has to treat roots as nested; it cannot refuse the overlap.
- Costs: what a product can touch is no longer read off `main` (w03:85); it is the result of a function of the arguments, which needs its own laws.

**2. `stated` means that the statement exists, and nothing about witnesses or records.** As a table over five situations (`expected/tiers.txt`).
- Removes both faults it is for: a clean checkout of a qualified commit is green at the first tier, and `find` can compile a product whose body has just changed. By the page's rule both are red. Theorem Q1 is false for the page's rule on a tree with no cache, and holds for the variant.
- Costs: stale witnesses, and a law that says nothing, are green until the second tier.
- Does not touch T-06: a `stated` record still has no valid writer.

**3. A batch mode and a reactive mode of progress.** On the terminal skeleton and on two kernels that should not pass.
- Removes I-03.
- Costs: in the reactive mode, waiting counts as an end. A program that never draws and ignores every key but the quit key passes. A batch program that hangs on its child passes too, if it may call itself reactive and states no quit event.
- So it needs three conditions: the mode is counted as a relaxation, a quit event is required, and the goal says what has been shown by the time the program waits.
- Ticks and the end of a child are moves of others. A promise such as "a child that ignores the signal is killed after three ticks" stays outside both modes.

## (f) What the rules cost the author of the batch tool

One behaviour, written twice. Lines with code, no comments and no tests.

| | Direct | Under the rules |
|---|---|---|
| types | 2 | 43 |
| decisions | 27 | 49 |
| arguments, `--help`, `--version` | 23 | 27 |
| **order of effects** | **26** | **87** |
| together | 78 | 206 |

- **Rule I:** 5 effects in sequence become 7 positions in the state and 3.3 times the lines.
- **Rule B:** 10 wrapper types. Two state something (a key's name; keys sorted, none twice). **Eight are `plain`**, so a small honest tool starts with eight relaxations. The code unwraps them in 30 places. The 6 public functions that the macro generates for the other two are red by the rule.
- **A cost the design does not name: time.** `step` borrows the state and returns a new one, so each step copies every list in it. Measured once, whole program, by number of claims:

| Claims | Direct | Under the rules |
|---|---|---|
| 1,000 | 8 ms | 26 ms |
| 2,000 | 15 ms | 82 ms |
| 4,000 | 23 ms | 310 ms |
| 8,000 | 44 ms | 1,203 ms |

Four times the time for twice the claims. Taking the state by value should remove it, and I-08 with it; that was not tried.

## (g) Which stops two outside reviews of the draft did not have

29 of 41, marked **no** in the tables of section (c). The most ordinary of them:

1. A product does not build with the configuration shown (A-01), and its documentation does not build with either wrapper (A-02).
2. Nothing turns arguments into a command (B-03), or a key press into an event (I-02).
3. A second slot, or a second kind of capability, does not type-check (B-04, B-05).
4. Programs, clock, entropy and environment are types without requests (T-02, T-03, I-04).
5. A pool or an open obligation cannot be kept in a kernel's state (I-08), and no kernel can make a pool (I-09).
6. The bound of the progress claim is a constant, and the steps of a batch tool are not (B-09).
7. A case cannot be given for a function that takes owned text or a list (B-12).

New about the examples: the page's pool law accepts a `free_slot` that never raises the generation, and its publication claim fails with no crash.

## What was not tried

- No reader, engine, explorer or replay of 3.0 exists. The tool skeleton ran in memory against programs that answer as scripted.
- The terminal skeleton ran on scripted events, never on a terminal.
- Rule B was checked by a program that reads syntax and not facts. Rule I was kept by hand.
- The model of publication has one directory and two-byte values. Another writer was tried only to see that the claim needs its assumption.
- The timings are one run on one machine.
