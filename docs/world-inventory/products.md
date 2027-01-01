# World inventory: the products

Every guarantee that the projects around tauten have or want, and the machinery each uses for it. This is the demand side. The supply side is [the inventory of tauten itself](../world-inventory.md), with [its own kinds of guarantee](claims.md).

Read at: 2027-01-01, at the commits in section 2
Ran: no product, test, gate, proof, model or build. Only `git`, `grep`, `wc` and `gh`
Issue: tauten-dev/tauten#323
Evidence only. Ranks nothing, proposes nothing.

**How to read it.**

- Each product has a page in [products/](products/) with a row for every guarantee (`G`), need (`N`) and fault (`F`). Every row there has its evidence: a file and line, or an issue. This page counts and joins those rows. An ID such as `COL-G59` names a row on a product's page.
- "Checked today" means that the machinery is in the tree and something names it. It was not seen to pass.
- *Planned* means that a document names the machinery and the tree does not have it.
- The 46 kinds (K) and 34 groups of machinery (M) were made for this inventory, from the words of the readers of each product. Several readers took part, so the same idea may have been counted as one row in one product and as three in another. **Row counts show where a kind occurs. They do not measure products against each other.**
- Sizes in brackets are lines of whole files at the commits below.

Totals: 16 products, 1,380 guarantees, 622 needs, 397 faults.

**Contents.** 1 Every project · 2 The products · 3 Kinds of guarantee · 4 Machinery · 5 Hand-written machinery that exists more than once · 6 Needs and faults · 7 Seams · 8 What the front end changes · 9 Wishes about the tooling · 10 Websites · 11 Unknown

## 1. Every project

| Group | Projects |
|---|---|
| Products with code, 13 | gripsack, strop, tympan, frisket, collet, alder, writfold, tauten, cadence, deburr, rootle, splicery, weft |
| Products with documents and Alloy models only, 3 | tally, haft, kerf |
| Public, not products | `alderlinux/alder-parked` (apps taken out of Alder, not built); a NixOS configuration; organisation profiles; the owner's profile; eleven websites (section 10) |
| Private, detail kept privately | a local build service with receipts; workstation scripts; a home environment; an engineering playbook; a design-stage terminal harness; a knowledge engine; a language design; a container app that the public Alder repository names; learning exercises; retired plug-ins; drafts |

Successors: tally, haft and kerf are to take over from writfold, and kerf takes over the kernel of splicery (`kerftools/kerf` `README.md:30`). Writfold's own documents do not say that it is replaced. Whether splicery and weft go on is unknown.

## 2. The products

Sizes are lines at the commit, over every file with that ending. A page that leaves out copies or generated files gives a smaller number. "G / N / F" are the rows on the product's page.

| Product | Kind of thing | What a person meets | Rust / Lean / TLA+ / Alloy | Commit | G / N / F | How its gate starts |
|---|---|---|---|---|---|---|
| [gripsack](products/gripsack.md) | installs tools, manages home files | command line, shell text, JSON | 147,561 / 43,437 / 529 / 1,000 | `aa1d4cd1` | 159 / 52 / 42 | build server, all seven gates for a release |
| [strop](products/strop.md) | editor | full-screen terminal, remote session, headless mode | 335,901 / 22,822 / 1,799 / 928 | `d0c35bc2` | 115 / 57 / 52 | a person starts a script; no hosted CI |
| [tympan](products/tympan.md) | draws checked figures | the picture, a report, MCP | 208,299 / 36,837 / 860 / 1,300 | `d5e2e129` | 103 / 42 / 38 | by hand |
| [frisket](products/frisket.md) | typesets documents and decks | pages, slides, a patch for Google Docs, MCP | 28,547 / 2,307 / 345 / 372 | `311d7ef2` | 74 / 29 / 26 | by hand |
| [collet](products/collet.md) | four terminal tools and a shell library | full screen, inline drawer, prompt, JSON | 86,174 / 13,725 / 0 / 878 | `c7d08769` | 116 / 56 / 36 | hosted CI; it does not block a merge |
| [alder](products/alder.md) | Linux desktop system | GTK 4 shell and apps, lock screen, installer, bus services | 248,692 / 0 / 593 / 1,078 | `a6d6c3aa` | 147 / 80 / 37 | hosted CI; some lanes by hand |
| [writfold](products/writfold.md) | project memory with gates; coding agent | command line; full-screen and inline terminal | 600,607 / 170,430 / 15,577 / 0 | `be30d8ac` | 125 / 80 / 60 | two local gates, required for a release; no hosted CI |
| [tally](products/tally.md) | ledger of work with gates | command line (planned) | 0 / 0 / 0 / 12,555 | `982ae136` | 75 / 34 / 12 | none |
| [haft](products/haft.md) | terminal harness for a coding agent | full-screen terminal, JSONL (planned) | 0 / 0 / 0 / 11,502 | `cea1d00f` | 105 / 38 / 22 | none |
| [kerf](products/kerf.md) | exact edits by a program | command line, JSONL (planned) | 0 / 0 / 0 / 7,753 | `876ac4cf` | 60 / 34 / 13 | none |
| [tauten](products/tauten-as-product.md) | checker for Rust, types, proof step | command line, library, images | 34,915 / 3,930 / 0 / 8,684 | `0b02f667` | 43 / 34 / 17 | hosted CI |
| [cadence](products/cadence.md) | typing trainer | full-screen terminal | 8,055 / 1,703 / 0 / 0 | `c8064a71` | 57 / 19 / 12 | hosted CI |
| [deburr](products/deburr.md) | checks configuration files | command line, JSON | 8,363 / 1,371 / 0 / 0 | `4ddeeb9e` | 49 / 24 / 10 | by hand, and the build server |
| [rootle](products/rootle.md) | browses remote code hosts | full-screen terminal, headless mode | 43,239 / 262 / 268 / 0 | `16bb37c7` | 59 / 15 / 14 | hosted CI; the build server, which alone runs the proofs |
| [splicery](products/splicery.md) | language for exact edits | command line, JSON | 7,955 / 5,762 / 1,837 / 0 | `632a90fd` | 46 / 14 / 0 | by hand |
| [weft](products/weft.md) | language for assumptions and checks | command line, JSON | 16,200 / 10,821 / 1,738 / 0 | `118c1bf3` | 47 / 14 / 6 | by hand |

Alder had one commit more on its remote when read (`273c9961`, the acceptance of its charter). Strop's window, its GUI front end, was retired on 2026-12-28 (`stropdev/strop` `docs/specs/decisions.md:135`), so **alder is the one product with a GUI today**.

The tauten version each product pins: gripsack 2.11.0; strop, collet and writfold 2.11.1; tympan and frisket 2.10.0; alder and cadence 2.1.0; deburr 0.6.0. Rootle has no tauten. Splicery and weft have none in their gates; an issue in each asks for its proof image (writfold-dev/splicery#3, writfold-dev/weft#2).

## 3. Kinds of guarantee, and what each product uses

The first of the two main tables. The last column counts rows that have no machinery today and none planned: nothing, or a written rule that people follow.

| Kind | Rows | Products (rows): machinery today; *planned* | Separate hand-written machinery for it | Nothing but a written rule |
|---|---:|---|---|---|
| **K01 Correct decision or calculation.** A function or rule gives the stated answer for every input. | 119 | writfold (19): planted faults, Lean on translated Rust, tests, Lean on a hand model, replay and 1 more<br>cadence (14): proof audit, Lean on a hand model, planted faults, differential, Lean on translated Rust and 2 more<br>gripsack (14): Lean on translated Rust, tests<br>haft (13): Alloy; *Lean on translated Rust, frame rules, random tests and 3 more*<br>collet (11): Lean on a hand model, differential<br>tympan (11): Lean on translated Rust, exhaustive, random tests, TLA+, tests and 1 more<br>deburr (10): Lean on a hand model, differential, proof audit, planted faults, tests<br>frisket (7): Lean on translated Rust, Alloy, tests, TLA+<br>weft (7): Lean on a hand model, planted faults, tests, differential, Lean on translated Rust<br>kerf (6): Alloy; *Lean on translated Rust, random tests, fuzzing and 1 more*<br>splicery (3): planted faults, Lean on translated Rust, proof audit, document compare, differential and 1 more<br>tauten (2): planted faults, Lean on translated Rust, proof audit<br>rootle (1): tests<br>tally (1): *Lean on translated Rust* | Yes, for the tie between Lean and Rust. collet `tests/lean_differential.rs` (2,895); cadence `tests/lean_differential.rs` (339); deburr `crates/deburr-kernel/tests/lean_vectors.rs` (424); writfold `crates/writfold-cells/tests/lean_differential.rs` (349); weft and splicery in Python. More in 5.3. | 0 |
| **K02 Returns on every input.** The code ends on every input, without a panic or an overflow. | 46 | gripsack (6): tests, Lean on translated Rust, tauten rules, fuzzing, Kani<br>writfold (6): tests, Lean on translated Rust, TLA+, Lean on a hand model, receipts and 4 more<br>tympan (5): TLA+, Lean on translated Rust, fuzzing, tauten rules, Alloy<br>alder (4): random tests, tauten rules, planted faults<br>collet (4): linters, tauten rules, Lean on a hand model, differential, random tests<br>splicery (4): Lean on translated Rust, differential, limits, planted faults, linters<br>weft (4): tests, Lean on translated Rust, Lean on a hand model, real peer, planted faults and 2 more<br>cadence (2): linters, types, tauten rules<br>deburr (2): fuzzing, linters, tauten rules<br>kerf (2): *fuzzing, Kani, linters*<br>strop (2): random tests, release checks<br>tally (2): *linters, fuzzing, Kani*<br>frisket (1): TLA+<br>haft (1): *fuzzing, Kani*<br>tauten (1): tests, planted faults | Yes, for hostile input. tympan `tests/audit/tests/hostile.rs` (746); deburr `crates/deburr-syntax/tests/toml/robustness.rs` (223); gripsack `crates/gripsack-manifest/tests/total.rs` (206). | 0 |
| **K03 Sound and complete verdict.** A pass from the product is never wrong, a breach is found, and there is no false alarm. | 19 | tympan (14): Lean on translated Rust, random tests, images, run-time check, tests<br>deburr (4): random tests, proof audit, Lean on a hand model, differential, planted faults and 1 more<br>gripsack (1): tests | Own tests or scripts in deburr, gripsack, tympan. No common checking code was identified; see their pages. | 0 |
| **K04 Honest report.** The program says no more than it knows; unknown, stale and failed are told apart; each event is told once. | 60 | writfold (13): tests, Lean on translated Rust, planted faults, golden files, Lean on a hand model and 4 more<br>haft (6): *Lean on translated Rust, tests, golden files*<br>kerf (5): Alloy; *tests, differential, fuzzing*<br>rootle (5): tests, replay<br>strop (5): real peer, tests, replay<br>tauten (5): planted faults, tests, document compare, shape lock<br>alder (4): random tests, planted faults, tests<br>splicery (4): planted faults, Lean on translated Rust, differential, limits, tests and 3 more<br>tally (4): *tests, Lean on translated Rust*<br>weft (4): tests, Lean on a hand model, planted faults, Lean on translated Rust, document compare<br>collet (2): tests, pseudo-terminal<br>deburr (2): tests, golden files, proof audit, Lean on a hand model, random tests and 2 more<br>tympan (1): tests | Own tests or scripts in alder, collet, deburr, kerf, rootle, splicery, strop, tympan, weft, writfold. No common checking code was identified; see their pages. | haft 2, collet 1 |
| **K05 Input accepted or refused exactly.** Each input is decoded as documented or refused; nothing is accepted and ignored. | 35 | gripsack (8): tests, golden files, types<br>frisket (6): tests, exhaustive<br>cadence (5): Lean on a hand model, proof audit, planted faults, Lean on translated Rust, differential and 1 more<br>strop (4): exhaustive, planted faults, pseudo-terminal, tests<br>tympan (4): tests, exhaustive, images<br>splicery (3): Lean on a hand model, tests, golden files, Lean on translated Rust, differential and 2 more<br>tauten (2): tests, planted faults<br>collet (1): Lean on a hand model, types, proof audit<br>weft (1): linters, types<br>writfold (1): planted faults, linters | Own tests or scripts in cadence, collet, frisket, gripsack, splicery, strop, tympan, weft, writfold. No common checking code was identified; see their pages. | 0 |
| **K06 Protocol safe in every order.** A state machine or a protocol keeps its rules under every order, interleaving and delay. | 67 | gripsack (12): tests, Lean on translated Rust, TLA+, types, tauten rules<br>writfold (11): tests, TLA+, Lean on translated Rust, receipts, Lean on a hand model and 4 more<br>frisket (10): Lean on translated Rust, replay, TLA+, tests, Alloy<br>strop (10): tests, planted faults, TLA+, trace validation, Lean on translated Rust and 2 more<br>rootle (8): planted faults, TLA+, tests, differential, trace validation and 3 more<br>tally (6): *TLA+, tests, Lean on translated Rust and 3 more*<br>cadence (2): differential<br>haft (2): *TLA+, tests*<br>tauten (2): planted faults, Lean on translated Rust, proof audit, tests<br>weft (2): tests, Lean on a hand model, TLA+, real peer<br>kerf (1): *crash exploration, TLA+*<br>splicery (1): Lean on a hand model, crash exploration, TLA+ | Yes, the model runners. tympan and frisket `scripts/bounded` (718 each, 30 lines differ); gripsack `scripts/check_models.sh` (123); strop `models/check.sh` (141); rootle `specs/check.sh` (40); splicery `scripts/run_model.py` (455); weft `scripts/run_model.py` (126); writfold `scripts/bounded_run.py` (412) and others. | 0 |
| **K07 Crash leaves old or new.** After a stop at any point the stored state is the old one or the new one, and work can go on. | 39 | gripsack (7): Lean on translated Rust, tests, crash exploration<br>alder (4): crash exploration, TLA+, tests, tauten rules<br>cadence (4): tests, crash exploration, types<br>haft (4): *crash exploration, tauten rules, fuzzing and 2 more*<br>rootle (4): tests, planted faults, TLA+, pseudo-terminal<br>tympan (4): tests, tauten rules<br>writfold (3): TLA+, tests, crash exploration, receipts, Lean on a hand model and 1 more<br>frisket (2): tests, tauten rules<br>kerf (2): *crash exploration, TLA+, tauten rules and 1 more*<br>tally (2): *crash exploration, TLA+*<br>collet (1): none<br>tauten (1): tests, planted faults<br>weft (1): tests, Lean on a hand model, planted faults | Yes. gripsack `port/mem` (2,230, 4 files) and `crates/gripsack-engine/src/port/conformance.rs` (549); alder `crates/alder-fileops/src/save_tests.rs` (347); cadence inside `src/store.rs`; writfold `crates/writfold-kb/tests/*faults*` (4,652, 23 files). | collet 1 |
| **K08 Right subject, no stale result.** An action or a result applies only to the thing, process or version it was made for. | 29 | strop (8): tests, planted faults, Lean on translated Rust, proof audit, types and 6 more<br>collet (7): Lean on a hand model, differential, tests, random tests<br>rootle (6): tests, planted faults, Lean on translated Rust, proof audit, TLA+ and 3 more<br>alder (3): tests, planted faults, random tests<br>tauten (3): tests, planted faults, Lean on translated Rust<br>cadence (1): Lean on a hand model, proof audit, planted faults<br>deburr (1): tests, golden files | Own tests or scripts in alder, cadence, collet, deburr, rootle, strop. No common checking code was identified; see their pages. | collet 1, alder 1 |
| **K09 Started things are ended.** Children, tasks, files and the terminal are given back on every way out. | 22 | collet (5): pseudo-terminal, limits, tests<br>haft (5): *crash exploration, TLA+, Lean on translated Rust and 2 more*<br>strop (5): planted faults, TLA+, interleavings, Lean on translated Rust, tests and 2 more<br>cadence (3): types, pseudo-terminal, tauten rules<br>writfold (2): tests, pseudo-terminal, TLA+, Lean on translated Rust<br>rootle (1): pseudo-terminal<br>weft (1): tests, real peer | Yes, pseudo-terminal tests. collet `tests/pty_smoke.rs` (4,263); strop `crates/strop/tests/terminal_editor` (3,370, 16 files); rootle `e2e/test_pty.py` (138); cadence `tests/pty_smoke.rs` (75); writfold's terminal scripts. | collet 1 |
| **K10 No loss of a person's work.** The person's files and text are never lost or overwritten without consent. | 37 | alder (19): random tests, tests, types, Kani, planted faults and 3 more<br>gripsack (8): tests, Lean on translated Rust, crash exploration, TLA+<br>strop (8): tests, real peer, pseudo-terminal, types, planted faults and 1 more<br>collet (1): tests, pseudo-terminal<br>writfold (1): Lean on a hand model, pseudo-terminal, TLA+, random tests | Own tests or scripts in alder, collet, gripsack, strop, writfold. No common checking code was identified; see their pages. | alder 5 |
| **K11 Undo, rollback, repeat.** Undo gives back the earlier state exactly; doing a thing twice equals doing it once. | 25 | alder (8): planted faults, random tests, TLA+, VM drill<br>gripsack (6): tests, Lean on translated Rust, Alloy<br>strop (4): proof audit, Lean on translated Rust, differential, planted faults, tests and 1 more<br>collet (2): tests, pseudo-terminal<br>haft (2): *tests, tauten rules*<br>frisket (1): tests<br>tally (1): *tests*<br>tympan (1): tests | Own tests or scripts in alder, collet, frisket, gripsack, strop, tympan. No common checking code was identified; see their pages. | 0 |
| **K12 Only what was asked changes.** Bytes and state outside the request stay as they were. | 22 | splicery (6): differential, planted faults, Lean on translated Rust, limits, Lean on a hand model and 3 more<br>gripsack (5): tests, Lean on translated Rust, crash exploration<br>strop (4): planted faults, Lean on translated Rust, proof audit, random tests, differential<br>writfold (3): Lean on translated Rust, tests, Lean on a hand model, TLA+, linters<br>kerf (2): *Lean on translated Rust, random tests, Kani*<br>collet (1): tests, Lean on a hand model, differential<br>weft (1): release checks, supply chain | Own tests or scripts in collet, gripsack, splicery, strop, weft, writfold. No common checking code was identified; see their pages. | 0 |
| **K13 Preview equals action.** What is shown before an action is what the action does. | 4 | gripsack (3): tests, Lean on translated Rust, types<br>strop (1): tests, differential | Own tests or scripts in gripsack, strop. No common checking code was identified; see their pages. | 0 |
| **K14 A way out of every stop.** Each refusal and each degraded state has a step that leads on. | 15 | gripsack (7): tests, Lean on translated Rust, linters<br>tally (3): *tests, Lean on translated Rust, Alloy*<br>collet (2): pseudo-terminal, tests<br>haft (2): Alloy; *Lean on translated Rust, TLA+*<br>kerf (1): *golden files* | Own tests or scripts in collet, gripsack, haft. No common checking code was identified; see their pages. | 0 |
| **K15 Consent and authority.** Only the person, or one they named, can permit an action; data cannot. | 34 | haft (16): Alloy; *Lean on translated Rust, golden files, random tests and 2 more*<br>tally (8): Alloy; *Lean on translated Rust, tests*<br>writfold (5): random tests, Lean on a hand model, Lean on translated Rust, differential, TLA+ and 4 more<br>strop (2): tests<br>kerf (1): none<br>splicery (1): Lean on a hand model, proof audit, planted faults<br>weft (1): tests, Lean on a hand model, planted faults | Own tests or scripts in haft, splicery, strop, tally, weft, writfold. No common checking code was identified; see their pages. | haft 3, tally 1, kerf 1 |
| **K16 Effects only where allowed, in code.** Each part of the code reaches only the files, network, clock and programs it is allowed. | 38 | gripsack (10): types, tauten rules, linters, tests<br>collet (6): tauten rules, planted faults, linters<br>kerf (5): *tauten rules, tests, crash exploration and 1 more*<br>cadence (3): tauten rules, differential<br>strop (3): linters, types, tauten rules<br>tally (3): *tauten rules, TLA+, Lean on translated Rust*<br>haft (2): *tauten rules*<br>tympan (2): tauten rules, supply chain<br>deburr (1): linters, receipts, tauten rules<br>frisket (1): supply chain, tauten rules<br>tauten (1): types<br>writfold (1): planted faults, linters, tauten rules | Yes, beside tauten. gripsack `scripts/check_architecture.py` (543); deburr `scripts/check_architecture.py` (124); strop `.github/scripts/edit-gate.py` (103) and `.github/scripts/session-gate.py` (49); alder `tools/xtask/src/spawn.rs` (215); writfold's `tools/writfold-xtask`. | gripsack 1, collet 1 |
| **K17 Confined to a place, at run time.** The program acts only below a named folder, or only on a named host or program. | 26 | alder (8): random tests, types, tests, differential, Kani<br>gripsack (6): tests, Lean on translated Rust, replay, types<br>tally (4): *tests, TLA+*<br>cadence (2): tests, tauten rules<br>collet (1): pseudo-terminal<br>deburr (1): tests, golden files<br>haft (1): *tests, Lean on translated Rust*<br>kerf (1): Alloy; *tests*<br>rootle (1): tests<br>tauten (1): tests | Own tests or scripts in alder, cadence, collet, deburr, gripsack, kerf, rootle. No common checking code was identified; see their pages. | alder 1 |
| **K18 Secrets and private data stay in place.** Secrets and private content reach no log, output or other person. | 18 | alder (3): random tests<br>haft (3): *tests*<br>cadence (2): tauten rules<br>collet (2): tests, Lean on a hand model, differential<br>gripsack (2): tests, Lean on translated Rust, types<br>strop (2): replay, golden files, tauten rules<br>deburr (1): tests, golden files<br>rootle (1): tests<br>splicery (1): tests<br>tally (1): *tests, tauten rules* | Own tests or scripts in alder, collet, deburr, gripsack, rootle, splicery, strop. No common checking code was identified; see their pages. | alder 2, haft 1, cadence 1 |
| **K19 Untrusted text made safe.** Control characters and active content in outside text do nothing when shown or written. | 5 | collet (2): Lean on a hand model, differential<br>deburr (1): tests, golden files<br>rootle (1): tests<br>tympan (1): tests | Yes, the cleaning function itself. collet `crates/collet-term/src/sanitize.rs` (219); rootle `crates/rootle/src/sanitize.rs` (76). Collet's has a Lean model; rootle's has unit tests. | 0 |
| **K20 Records are exact and never rewritten.** A stored record reads back the same, matches its digest and is never changed later. | 32 | gripsack (10): tests, types, Lean on translated Rust, golden files, linters<br>tally (4): Alloy; *Lean on translated Rust, tests, TLA+*<br>collet (3): Lean on a hand model, differential, tests<br>deburr (3): golden files, tests, Lean on a hand model, document compare<br>strop (3): replay, golden files, real peer<br>haft (2): Alloy; *Lean on translated Rust*<br>splicery (2): receipts<br>weft (2): tests, Lean on a hand model, planted faults, receipts<br>writfold (2): tests, receipts<br>tauten (1): tests | Own tests or scripts in collet, deburr, gripsack, haft, splicery, strop, tally, weft, writfold. No common checking code was identified; see their pages. | splicery 1 |
| **K21 Old data stays readable.** A stored or published shape does not change unseen, and older data keeps working. | 23 | gripsack (6): tests, shape lock, document compare, real peer<br>writfold (5): tests, shape lock, golden files, differential<br>collet (2): shape lock, release checks<br>splicery (2): golden files, tests<br>tally (2): *random tests, Kani, tauten rules*<br>cadence (1): shape lock<br>deburr (1): tests<br>haft (1): *tauten rules*<br>kerf (1): *tauten rules*<br>strop (1): shape lock<br>weft (1): tests | Own tests or scripts in collet, deburr, gripsack, splicery, weft, writfold. No common checking code was identified; see their pages. | 0 |
| **K22 Machine-readable output contract.** Output for programs has a fixed, checked shape. | 28 | collet (4): tests, document compare<br>frisket (4): tests, tauten rules<br>kerf (4): *shape lock, tests, tauten rules*<br>tympan (4): shape lock, differential, tests, tauten rules<br>gripsack (3): tests<br>tally (3): *tests, tauten rules*<br>deburr (2): tests, golden files, shape lock<br>rootle (2): replay, tests<br>alder (1): golden files<br>haft (1): *golden files, tauten rules* | Own tests or scripts in alder, collet, deburr, frisket, gripsack, rootle, tympan. No common checking code was identified; see their pages. | 0 |
| **K23 Diagnostic contract.** Each error has a code, a place and a help text, from a closed list. | 9 | deburr (3): tests, random tests, golden files<br>haft (2): *golden files, tests*<br>tympan (2): tests, golden files<br>frisket (1): tests<br>kerf (1): *golden files* | Own tests or scripts in deburr, frisket, tympan. No common checking code was identified; see their pages. | 0 |
| **K24 Same input, same output.** Output does not depend on clock, order, machine or chance. | 36 | alder (7): random tests, golden files, Kani, planted faults, tests and 1 more<br>gripsack (4): tests, types, Lean on translated Rust<br>kerf (4): *tests, Lean on translated Rust, random tests and 1 more*<br>deburr (3): Lean on a hand model, differential, proof audit, planted faults, tests and 2 more<br>tally (3): *tauten rules, tests, random tests*<br>tympan (3): differential, linters<br>writfold (3): tests, TLA+, planted faults, Lean on translated Rust<br>collet (2): tests, pseudo-terminal, random tests<br>frisket (2): differential, linters<br>haft (2): *Lean on translated Rust, replay, fuzzing and 2 more*<br>strop (2): golden files<br>splicery (1): planted faults, Lean on translated Rust | Own tests or scripts in alder, collet, deburr, frisket, gripsack, splicery, strop, tympan, writfold. No common checking code was identified; see their pages. | alder 1, collet 1 |
| **K25 Agrees with an outside reference.** Behaviour equals that of another program, standard or service. | 25 | strop (6): real peer, differential, golden files, tests<br>kerf (5): *differential, replay*<br>alder (4): random tests, real peer<br>haft (4): Alloy; *replay, Lean on translated Rust, differential*<br>gripsack (2): replay, tests<br>tally (2): *TLA+, random tests, replay*<br>rootle (1): replay<br>tauten (1): planted faults, random tests | Own tests or scripts in alder, gripsack, haft, rootle, strop. No common checking code was identified; see their pages. | alder 1 |
| **K26 Two of its own parts agree.** Two readers, front ends, fast and slow paths, or producer and consumer give one answer. | 24 | gripsack (4): tests, linters, Lean on translated Rust<br>collet (3): random tests, pseudo-terminal, exhaustive<br>frisket (3): tests<br>haft (3): *tests, replay, random tests*<br>strop (3): random tests, tests, differential, replay, pseudo-terminal<br>writfold (3): differential, receipts, random tests, Kani<br>kerf (2): *replay, tests*<br>splicery (1): golden files, differential<br>tally (1): *replay*<br>weft (1): tests | Own tests or scripts in collet, frisket, gripsack, splicery, strop, tally, weft, writfold. No common checking code was identified; see their pages. | 0 |
| **K27 Layout fits and stays still.** What is drawn stays in its area, keeps its alignment and does not jump. | 52 | collet (14): Lean on a hand model, differential, tests, frame rules, pseudo-terminal<br>frisket (11): Lean on translated Rust, tests, run-time check<br>strop (9): Lean on a hand model, random tests, differential, planted faults, tests and 3 more<br>writfold (6): Lean on a hand model, golden files, differential, random tests, frame rules and 1 more<br>alder (3): random tests, tests<br>tympan (3): tests, Alloy, images<br>cadence (2): tests<br>gripsack (2): tests<br>rootle (2): tests, replay | Yes. Layout laws: collet `lean/Collet/Draw.lean` (1,124); strop `proofs/Draw` (1,607, 6 files); writfold `proofs/cells` (2,200, 8 files). Frame auditors: collet `tests/src/auditor.rs` (572); strop `crates/strop-view/src/audit.rs` (372); writfold `frame_check` (1,953, 6 files). | alder 1, cadence 1 |
| **K28 Colour, contrast and legibility.** Text can be read, each colour has one meaning, and the screen works without colour. | 40 | collet (8): frame rules, tests, run-time check, Lean on a hand model, differential and 1 more<br>alder (7): tests, planted faults, linters, random tests, VM drill<br>haft (6): golden files; *frame rules*<br>strop (5): frame rules, Lean on a hand model, planted faults, differential, random tests and 3 more<br>frisket (4): Lean on translated Rust, run-time check, tests<br>tympan (4): exhaustive, run-time check, tests, Lean on translated Rust<br>writfold (3): frame rules, tests, golden files, document compare<br>rootle (2): frame rules, tests<br>weft (1): none | Yes, the contrast formula and its test. collet `crates/collet-term/src/contrast.rs` (317); tympan `crates/tympan-model/src/contrast.rs` (548); rootle `crates/rootle/src/theme/tests.rs` (253); alder `tools/xtask/src/taste.rs` (643); strop's theme tests; writfold's frame auditor; three or more website scripts. | haft 1, weft 1 |
| **K29 Screen shows the true state.** What a person sees equals the state and the content. | 45 | alder (22): random tests, planted faults, differential, types, replay and 1 more<br>tympan (7): golden files, differential, run-time check, images, random tests and 2 more<br>haft (5): *frame rules, pseudo-terminal, fuzzing and 2 more*<br>rootle (4): tests, pseudo-terminal<br>collet (3): tests, Lean on a hand model, differential<br>cadence (2): tests<br>frisket (2): differential | Yes, line simulators and stored frames. collet `tests/src/vt_sim.rs` (325); writfold `apps/writfold-agent/tests/vt_sim.rs` (316); strop uses a terminal library. | alder 5, haft 1 |
| **K30 Keys and input.** Each key has one meaning, hints are true, and input is never blocked. | 21 | haft (5): *Lean on translated Rust, frame rules, tests and 2 more*<br>rootle (4): tests, document compare<br>strop (4): document compare, tests, differential, random tests, frame rules and 3 more<br>alder (3): random tests, types, tests<br>collet (3): Lean on a hand model, differential, tests<br>writfold (2): Lean on a hand model, differential, random tests, tests, receipts and 1 more | Yes. collet `crates/collet-tui/src/canon.rs` (613) with `lean/Collet/Canon.lean` (632); strop's keymap tests; alder `crates/alder-command/src/tests.rs` (736); writfold's owner proofs. Rootle has one table and unit tests. | 0 |
| **K31 Looks as designed.** The result matches a drawing or a design rule, or reads well. | 18 | tympan (9): images, random tests, planted faults, tests, run-time check and 2 more<br>alder (4): none<br>frisket (4): tests, Lean on translated Rust, run-time check<br>collet (1): images | Yes, stored frames. collet `tests/plates` (1,744, 35 files); strop `golden and plates` (17,318, 300 files); writfold `golden and plates` (21,886, 216 files). Tympan compares pictures, not cells. | alder 4 |
| **K32 Access, language, motion.** Usable with a screen reader, other scripts, reduced motion and each terminal. | 5 | alder (3): linters, tests<br>collet (1): none<br>frisket (1): tests | Own tests or scripts in alder, frisket. No common checking code was identified; see their pages. | alder 1, collet 1 |
| **K33 Time and work budget.** Answers within a time, or with a counted amount of work. | 22 | writfold (5): limits, pseudo-terminal, Lean on a hand model, differential, tests<br>collet (4): limits<br>haft (3): *limits, Lean on translated Rust*<br>kerf (2): *limits*<br>rootle (2): tests, planted faults, TLA+<br>strop (2): tests, limits<br>tally (2): *limits*<br>alder (1): none<br>cadence (1): none | Own tests or scripts in collet, rootle, strop, writfold. No common checking code was identified; see their pages. | collet 2, kerf 1, tally 1, alder 1, cadence 1 |
| **K34 Size and resource bounds.** Memory, storage, queues, inputs and files stay under a limit. | 24 | collet (5): limits, tests, Lean on a hand model, differential, release checks<br>strop (4): tests, replay, golden files, interleavings, limits<br>tally (3): *tests, Kani, TLA+ and 1 more*<br>haft (2): *tests*<br>kerf (2): *fuzzing, limits, tests and 2 more*<br>tympan (2): fuzzing, tests<br>cadence (1): tests<br>deburr (1): tests, golden files<br>rootle (1): replay<br>splicery (1): shape lock<br>tauten (1): document compare, shape lock<br>writfold (1): release checks | Own tests or scripts in cadence, collet, deburr, rootle, splicery, strop, tympan, writfold. No common checking code was identified; see their pages. | collet 2, haft 1 |
| **K35 Architecture and code form.** Dependencies point one way; files, functions and forms stay in limits; old excess only shrinks. | 52 | alder (12): linters, tauten rules, planted faults, tests<br>tympan (6): tauten rules, linters, Lean on translated Rust<br>gripsack (4): tauten rules, linters<br>strop (4): tauten rules, supply chain, planted faults, linters<br>writfold (4): linters, planted faults, tauten rules, tests, Lean on a hand model and 1 more<br>collet (3): tauten rules, images, tests, pseudo-terminal, shape lock<br>deburr (3): linters, tauten rules<br>frisket (3): tauten rules, linters, Lean on translated Rust<br>cadence (2): tauten rules, planted faults<br>haft (2): *tauten rules, random tests, linters*<br>rootle (2): linters<br>tally (2): *linters, tauten rules*<br>weft (2): linters<br>kerf (1): *linters, tauten rules*<br>splicery (1): none<br>tauten (1): tests | Yes. gripsack `scripts/check_architecture.py` (543); deburr `scripts/check_architecture.py` (124); strop `.github/scripts/gate-levels.py` (116) and `.github/scripts/engine-ratchets.py` (385); alder `tools/xtask/src/graph.rs` (340); writfold `tools/writfold-xtask/src` (7,558, 43 files); weft `tools/weft-quality` (2,802, 20 files). | gripsack 2, alder 1, rootle 1, splicery 1 |
| **K36 Proof is real and about the shipped code.** Theorems rest on known axioms, are about the code that ships, and its callers meet their conditions. | 27 | tympan (4): linters, proof audit, planted faults<br>frisket (3): linters, proof audit, planted faults<br>tauten (3): document compare, proof audit, tests<br>writfold (3): proof audit, document compare, linters, tests, planted faults<br>cadence (2): types, Lean on translated Rust, planted faults, proof audit<br>gripsack (2): proof audit<br>rootle (2): document compare, planted faults, proof audit<br>splicery (2): proof audit, tests, differential, limits<br>strop (2): proof audit, planted faults, Lean on translated Rust<br>weft (2): golden files, proof audit, tests, differential<br>collet (1): proof audit<br>deburr (1): proof audit | Yes, one `Audit.lean` and gate script in each product with Lean: 5.4. Those of tympan and frisket are equal copies. | 0 |
| **K37 A check can fail.** A planted fault makes the check red. | 32 | tauten (6): planted faults, tests, Alloy<br>gripsack (5): planted faults, linters<br>tally (4): planted faults; *tests, linters, tauten rules*<br>haft (3): planted faults; *linters, tauten rules, TLA+ and 1 more*<br>kerf (3): planted faults; *linters, tauten rules, tests and 1 more*<br>strop (3): planted faults, proof audit, interleavings<br>writfold (3): planted faults, receipts<br>collet (2): planted faults<br>weft (2): planted faults, document compare<br>splicery (1): planted faults, proof audit | Yes, mutant runners. writfold `laws/core_mutants.py` (5,678); weft `proofs/mutants.py` (232); splicery `proofs/mutants.py` (278); rootle `proofs/mutants.py` (205); deburr `scripts/kernel_mutants.py` (76); gripsack `scripts/tauten_planted.py` (108); alder `tools/xtask/src/plants.rs` (280). | 0 |
| **K38 Evidence belongs to what it judged.** A receipt or verdict is valid only for the exact bytes, tools and run it names. | 25 | tally (9): Alloy; *Lean on translated Rust, tests, Kani*<br>writfold (6): tests, planted faults, Lean on translated Rust, Lean on a hand model, receipts and 1 more<br>kerf (2): *tests, Lean on translated Rust, TLA+ and 1 more*<br>weft (2): planted faults, tests, Lean on a hand model, Lean on translated Rust, receipts<br>cadence (1): supply chain<br>deburr (1): release checks, shape lock, receipts<br>haft (1): *tests*<br>rootle (1): release checks, shape lock, receipts<br>splicery (1): supply chain, receipts<br>tauten (1): release checks | Yes. splicery `scripts/evidence.py` (114); weft `scripts/evidence.py` (109); writfold `scripts/writfold_gate.py` (335) and `scripts/writfold_evidence.py` (221); rootle `.github/scripts/release-local.py` (181); deburr `scripts/release` (85). | 0 |
| **K39 Model and code agree.** A model, in any language, describes what the program does. | 12 | cadence (2): differential<br>splicery (2): Lean on a hand model, differential<br>tauten (2): planted faults, tests, Alloy<br>collet (1): differential<br>deburr (1): planted faults, differential<br>rootle (1): trace validation, differential<br>strop (1): planted faults, trace validation<br>weft (1): differential<br>writfold (1): receipts | Yes, the differential harnesses of K01, and strop's trace validation (5.3, 5.5). | splicery 1 |
| **K40 Documents and generated files agree with the code.** Text, tables and generated files say what the program does. | 42 | writfold (7): document compare, tests, planted faults, TLA+<br>gripsack (5): linters, document compare, tests<br>alder (4): document compare, linters<br>frisket (3): tests, linters<br>haft (3): golden files, document compare<br>kerf (3): document compare<br>splicery (3): golden files, document compare<br>tympan (3): tests<br>weft (3): document compare, receipts<br>strop (2): document compare<br>tally (2): *tests*<br>tauten (2): document compare, shape lock<br>deburr (1): document compare<br>rootle (1): random tests | Yes. gripsack `scripts/check_spec.py` (1,335); alder `tools/xtask/src/claims.rs` (510); weft `scripts/check_traceability.py` (149); deburr `scripts/check_docs.py` (87); the front matter checker in four products (5.7). | kerf 2, frisket 1, haft 1, tympan 1, strop 1, tally 1 |
| **K41 Supply chain, pins, licences.** Dependencies and tools are named, pinned, allowed and licensed. | 28 | alder (5): VM drill, supply chain, planted faults, tests, random tests and 1 more<br>gripsack (4): supply chain, linters, tauten rules<br>splicery (3): supply chain<br>tympan (3): run-time check, supply chain, linters<br>weft (3): supply chain, real peer, release checks, shape lock<br>deburr (2): supply chain, tests<br>writfold (2): release checks, supply chain, receipts<br>cadence (1): supply chain, linters<br>frisket (1): supply chain<br>haft (1): *release checks, linters*<br>kerf (1): *linters*<br>rootle (1): supply chain<br>tally (1): *release checks, linters* | Yes. gripsack `scripts/check_pins.py` (562); deburr `scripts/packs_watch` (284); licence notices in writfold `scripts/third_party_notices.py` (279), weft `scripts/package_licenses.py` (62) and splicery `tools/package_licenses.py` (586). | 0 |
| **K42 The release is the tested build, and installs.** The published file is the checked one, can be rebuilt, installs and runs. | 34 | gripsack (5): receipts, tests, shape lock, release checks<br>strop (4): release checks, tests, golden files, pseudo-terminal, trace validation and 1 more<br>tympan (4): release checks, tests, VM drill, linters<br>collet (3): release checks<br>deburr (3): release checks, shape lock, real peer<br>rootle (3): tests, release checks, shape lock<br>writfold (3): release checks, receipts<br>alder (2): release checks<br>splicery (2): release checks, crash exploration<br>weft (2): release checks, supply chain, tests, linters, document compare<br>cadence (1): release checks<br>frisket (1): run-time check<br>tauten (1): release checks | Yes, release scripts. gripsack `scripts/release.py` (695); tympan `scripts/release.py` (533); alder `tools/iso-release/release.py` (351); writfold `scripts/release_cut.py` (1,028) and others; strop `.github/scripts/release-local.sh` (224); rootle `.github/scripts/release-local.py` (181); deburr `scripts/release` (85); collet `scripts/verify-packaging.sh` (179). | writfold 1 |
| **K43 The installed system works.** An image or an installed machine holds the right parts and behaves. | 12 | alder (12): VM drill, planted faults, random tests, linters | Not found in two products. | 0 |
| **K44 A declared list is covered.** Each item of a list (tasks, commands, rules, requirements) is covered, and none is extra. | 18 | kerf (3): exhaustive; *tests*<br>weft (3): document compare, tests, Lean on a hand model, planted faults<br>collet (2): exhaustive, Alloy<br>haft (2): exhaustive; *tests*<br>strop (2): differential, document compare<br>tally (2): *crash exploration, tests*<br>cadence (1): tests<br>splicery (1): receipts<br>tauten (1): tests<br>writfold (1): document compare | Yes, task table checkers. collet `tests/basis.rs` (602); gripsack `crates/gripsack/tests/basis.rs` (369); strop `docs/basis/check_basis.py` (230); haft `scripts/check_basis.py` (250); kerf `scripts/check_basis.py` (169); tauten `docs/basis/check_basis.py` (299). | 0 |
| **K45 Working rules.** People and coding agents follow a procedure; a named person decides. | 29 | tympan (6): linters<br>tauten (5): document compare, shape lock<br>alder (4): release checks, planted faults<br>collet (3): none<br>frisket (3): linters<br>gripsack (3): linters<br>cadence (2): none<br>rootle (2): none<br>deburr (1): planted faults | Own tests or scripts in alder, deburr, frisket, gripsack, tympan. No common checking code was identified; see their pages. | tympan 4, tauten 4, collet 3, alder 2, frisket 2, gripsack 2, cadence 2, rootle 2 |
| **K46 Assumptions about the outside.** Something the product relies on and does not check. | 5 | gripsack (5): replay | Not found in two products. | gripsack 4 |

**What the counts show.**

- The two largest kinds are K01 (119 rows, 14 products) and K06 (67 rows, 12 products). The kind in most products is K35 (16 of 16).
- K45 is the one kind in which most rows rest on a written rule only (21 of 29).
- In tally, haft and kerf nearly every row is planned. Tally's own documents mark its Alloy model as under repair (TAL-F02). Reviews list faults in the models of haft (HAF-F07) and kerf (KER-F01).
- No row has a theorem about a real terminal or a GUI. For pictures, tympan proves the arithmetic of placing and of whole pixels (TYM-G11); the finished SVG and PNG are tested.

## 4. The same rows by machinery

The second main table. A row of section 3 can have several pieces of machinery, so these counts add up to more than the total.

| Machinery | Rows today | Rows planned | Kinds served (rows) | Products (rows); *planned only* | Who supplies it |
|---|---:|---:|---|---|---|
| **M01 Lean over translated Rust** | 172 | 59 | K01 53, K06 21, K04 15, K27 12, K12 12, K15 12, K38 11, K02 9, K03 9, K08 7, K07 6, K20 6 and 20 more kinds | writfold 44, gripsack 43, frisket 24, strop 17, tympan 17, splicery 10, cadence 5, weft 5, tauten 4, rootle 3; *haft 31, kerf 9, tally 19* | Charon, Aeneas and Lean, mostly in tauten's proof image; extraction scripts are each product's own (section 5) |
| **M02 Lean over a hand-written model** | 136 | 0 | K01 43, K27 19, K04 9, K05 7, K08 6, K12 5, K20 5, K15 5, K06 5, K28 4, K30 4, K02 4 and 13 more kinds | collet 42, writfold 27, cadence 18, weft 17, deburr 15, splicery 9, strop 8 | Lean; the model is each product's own |
| **M03 Proof audits (axioms, drift, coverage)** | 68 | 0 | K01 26, K36 14, K05 5, K08 5, K12 4, K03 2, K24 2, K06 2, K37 2, K11 2, K27 2, K04 1 and 1 more kinds | cadence 19, deburr 15, strop 12, splicery 6, rootle 4, tauten 4, collet 2, gripsack 2, frisket 1, tympan 1, weft 1, writfold 1 | tauten's calibration module in some products; an `Audit.lean` in each product |
| **M04 Planted faults** | 219 | 0 | K01 49, K37 21, K06 19, K04 16, K08 11, K35 10, K11 9, K05 9, K02 6, K36 6, K12 6, K24 5 and 21 more kinds | writfold 37, strop 36, alder 31, tauten 22, cadence 20, weft 17, deburr 16, rootle 14, splicery 11, gripsack 4, tympan 4, collet 3, frisket 1, haft 1, kerf 1, tally 1 | tauten's calibration module for proofs; own runners for models, code and scripts |
| **M05 TLA+ with TLC** | 71 | 25 | K06 40, K07 9, K02 6, K10 5, K01 5, K09 5, K11 3, K15 3, K08 3, K38 2, K04 2, K17 2 and 11 more kinds | writfold 23, strop 13, rootle 10, alder 6, frisket 6, tympan 5, gripsack 4, splicery 2, weft 2; *haft 10, kerf 3, tally 12* | TLC; an own runner in each product |
| **M06 Trace validation against a model** | 12 | 0 | K06 8, K39 2, K08 1, K42 1 | strop 7, rootle 5 | own scripts over TLC |
| **M07 Alloy** | 35 | 7 | K15 9, K01 8, K38 6, K20 4, K06 2, K14 2, K25 2, K44 1, K11 1, K04 1, K17 1, K37 1 and 4 more kinds | tally 11, haft 7, tympan 5, frisket 4, kerf 4, tauten 2, collet 1, gripsack 1 | Alloy; tauten's referee or an own `calibrate.py` |
| **M08 Bounded model checking of code (Kani)** | 9 | 14 | K02 5, K34 3, K10 2, K24 2, K38 2, K06 2, K17 1, K07 1, K29 1, K12 1, K21 1, K26 1 and 1 more kinds | alder 4, writfold 4, gripsack 1; *haft 4, kerf 3, tally 7* | Kani; own runner |
| **M09 Thread interleaving explorer** | 8 | 1 | K06 3, K09 2, K08 1, K34 1, K37 1, K02 1 | strop 6, writfold 2; *tally 1* | loom and the like; own tests |
| **M10 Crash and fault exploration** | 16 | 13 | K07 16, K10 3, K06 3, K09 2, K44 2, K12 1, K16 1, K42 1 | gripsack 7, alder 3, cadence 2, splicery 2, writfold 2; *haft 6, kerf 3, tally 4* | own fake filesystems and explorers |
| **M11 Property and random tests** | 119 | 21 | K29 19, K10 13, K01 10, K24 9, K27 9, K03 9, K04 8, K15 8, K11 7, K02 6, K30 6, K26 6 and 15 more kinds | alder 63, strop 15, tympan 13, writfold 13, deburr 6, collet 5, cadence 2, rootle 1, tauten 1; *haft 13, kerf 4, tally 4* | `proptest` and own seeded generators |
| **M12 Fuzzing, hostile and mutated input** | 4 | 11 | K02 6, K01 2, K04 2, K34 2, K24 1, K07 1, K29 1 | tympan 2, deburr 1, gripsack 1; *haft 4, kerf 6, tally 1* | fuzzing libraries; own targets |
| **M13 Exhaustive or table search over a small domain** | 21 | 0 | K44 7, K05 5, K01 4, K28 3, K26 1, K06 1 | tympan 7, collet 4, strop 4, kerf 3, haft 2, frisket 1 | own tests |
| **M14 Differential tests and model vectors** | 133 | 10 | K01 35, K27 18, K12 8, K39 7, K08 7, K25 7, K29 6, K06 5, K30 5, K24 5, K04 4, K26 4 and 19 more kinds | collet 41, strop 19, deburr 15, cadence 14, splicery 12, writfold 11, tympan 6, rootle 5, weft 5, frisket 3, alder 2; *haft 4, kerf 6* | own harness in each product |
| **M15 Tests against the real peer or service** | 21 | 0 | K25 4, K10 4, K04 4, K06 2, K29 1, K42 1, K21 1, K20 1, K41 1, K09 1, K02 1 | strop 11, weft 5, alder 3, deburr 1, gripsack 1 | own tests against git, ssh, Neovim, Podman and others |
| **M16 Golden files and frames** | 55 | 16 | K04 9, K20 6, K23 5, K15 5, K28 5, K24 4, K22 4, K21 4, K27 4, K05 3, K01 3, K40 3 and 13 more kinds | deburr 14, writfold 13, strop 10, splicery 7, gripsack 3, tympan 3, alder 2, haft 2, weft 1; *kerf 2* | own comparers and stored files |
| **M17 Rules over drawn frames** | 23 | 13 | K28 17, K27 8, K01 4, K30 3, K29 2, K15 1, K04 1 | collet 7, strop 7, writfold 7, rootle 2; *haft 13* | own auditors |
| **M18 Image comparison or pixel audit** | 10 | 0 | K31 4, K03 2, K35 1, K29 1, K27 1, K05 1 | tympan 8, collet 2 | own pixel and geometry audits |
| **M19 Conformance and replay suites** | 26 | 10 | K25 8, K26 5, K06 4, K20 3, K01 3, K17 2, K04 2, K34 2, K29 1, K46 1, K24 1, K27 1 and 3 more kinds | strop 8, gripsack 5, rootle 5, frisket 4, writfold 3, alder 1; *haft 5, kerf 3, tally 2* | own suites and drivers |
| **M20 Example, unit and end-to-end tests** | 419 | 73 | K04 39, K01 39, K06 37, K07 23, K08 19, K05 19, K22 19, K17 18, K27 18, K20 18, K10 17, K24 13 and 31 more kinds | gripsack 83, writfold 69, strop 46, rootle 40, collet 32, frisket 27, tympan 26, weft 21, tauten 20, alder 19, deburr 17, cadence 13, splicery 6; *haft 19, kerf 22, tally 32* | the Rust test runner, Python; own tests |
| **M21 Terminal (pseudo-terminal) tests** | 33 | 2 | K09 8, K10 4, K29 3, K27 2, K26 2, K14 2, K05 2, K33 2, K17 1, K04 1, K11 1, K24 1 and 6 more kinds | collet 13, strop 9, writfold 7, rootle 3, cadence 1; *haft 2* | own harness, with a terminal library in some |
| **M22 VM drills and image scripts** | 16 | 0 | K43 10, K11 2, K41 2, K28 1, K42 1 | alder 15, tympan 1 | own scripts |
| **M23 Stored-shape locks and schema checks** | 22 | 2 | K21 6, K22 5, K42 4, K38 2, K34 2, K35 1, K04 1, K40 1, K45 1, K41 1 | deburr 4, tauten 4, collet 2, gripsack 2, rootle 2, tympan 2, writfold 2, cadence 1, splicery 1, strop 1, weft 1; *kerf 2* | tauten's persisted lock; own schema tests |
| **M24 tauten rules and locks** | 63 | 31 | K35 28, K16 27, K02 7, K07 6, K22 5, K18 3, K37 3, K21 3, K24 3, K09 2, K17 1, K41 1 and 5 more kinds | alder 10, tympan 10, cadence 9, gripsack 9, collet 7, strop 6, frisket 5, deburr 4, writfold 3; *haft 10, kerf 10, tally 11* | tauten |
| **M25 Linters and source checkers** | 72 | 13 | K35 26, K02 10, K40 7, K16 7, K41 6, K36 5, K37 5, K45 4, K28 2, K24 2, K26 2, K42 2 and 6 more kinds | alder 14, gripsack 14, tympan 9, writfold 9, frisket 6, weft 5, deburr 4, cadence 3, collet 3, strop 3, rootle 1, splicery 1; *haft 3, kerf 4, tally 6* | Clippy, rustfmt and others; own source checkers |
| **M26 Types, compile-time** | 38 | 0 | K16 7, K17 4, K05 4, K10 3, K08 3, K09 2, K02 2, K20 2, K24 2, K06 2, K29 1, K30 1 and 5 more kinds | gripsack 15, alder 6, strop 6, cadence 5, rootle 2, collet 1, splicery 1, tauten 1, weft 1 | the Rust compiler; types of the product or of tauten's library |
| **M27 Document, table and generated-file comparison** | 40 | 0 | K40 18, K44 4, K36 3, K30 3, K04 2, K24 1, K22 1, K20 1, K21 1, K01 1, K34 1, K45 1 and 3 more kinds | weft 7, writfold 7, tauten 6, gripsack 4, strop 4, alder 3, deburr 2, rootle 2, splicery 2, collet 1, haft 1, kerf 1 | own scripts |
| **M28 Receipts and bound records** | 29 | 0 | K38 6, K06 4, K42 3, K20 3, K41 2, K04 2, K16 1, K44 1, K40 1, K02 1, K39 1, K37 1 and 3 more kinds | writfold 16, splicery 4, weft 3, deburr 2, gripsack 2, alder 1, rootle 1 | own scripts; the workspace build server |
| **M29 Supply chain, pins and licences** | 26 | 0 | K41 17, K38 2, K16 2, K42 2, K35 1, K02 1, K12 1 | weft 6, splicery 4, gripsack 3, alder 2, cadence 2, deburr 2, frisket 2, tympan 2, rootle 1, strop 1, writfold 1 | cargo-deny, lock files; own pin and licence scripts |
| **M30 Release file checks** | 31 | 2 | K42 20, K41 4, K38 3, K34 2, K45 1, K21 1, K02 1, K12 1 | collet 5, weft 4, writfold 4, alder 3, deburr 3, rootle 3, strop 3, tauten 2, cadence 1, gripsack 1, splicery 1, tympan 1; *haft 1, tally 1* | own release scripts |
| **M31 Time, work and size limits** | 21 | 6 | K33 13, K34 3, K09 2, K12 2, K02 2, K04 1, K36 1, K05 1, K30 1, K31 1 | splicery 7, collet 5, strop 4, writfold 4, tympan 1; *haft 3, kerf 2, tally 1* | own tests and benchmarks |
| **M32 Check inside the product at run time** | 12 | 0 | K28 5, K31 2, K27 1, K42 1, K29 1, K03 1, K41 1 | tympan 6, frisket 5, collet 1 | the product itself |
| **M33 Review or written rule** | 47 | 0 | K45 18, K40 5, K35 4, K18 3, K42 2, K03 2, K30 2, K27 1, K31 1, K05 1, K20 1, K38 1 and 6 more kinds | tympan 10, alder 8, deburr 6, rootle 5, cadence 4, collet 4, tauten 4, frisket 3, strop 2, tally 1 | people |
| **M34 Nothing** | 69 | 0 | K29 6, K33 6, K10 5, K15 5, K35 4, K46 4, K45 4, K40 4, K18 3, K31 3, K04 3, K34 3 and 13 more kinds | alder 21, collet 11, haft 10, gripsack 9, kerf 4, cadence 3, splicery 3, tally 3, rootle 2, tauten 1, weft 1, writfold 1 | nobody |

**In the tree, and started by no gate.**

| Product | Machinery |
|---|---|
| gripsack | fuzzing, Kani, Alloy, the comparison of two builds, the website check, benchmarks |
| strop | `models/trace-check.sh`, the Alloy model, the task table checker; its benchmarks do not block |
| alder | TLA+, Kani, fuzzing, Alloy, most widget tests that need a display |
| collet | the closure check, Alloy. The release workflow runs no tests or proofs |
| tympan, frisket | the relational models. The gate reads the records of proofs and models and does not run them |
| writfold | TLC, Kani and loom; most of its 72 terminal scripts; planted wrong wirings |
| splicery | the Rust tests and the linter |
| tauten | the Alloy referee ("No gate calls this tool", `tools/alloy-referee/README.md:14-17`) |

Each product's page names the file and line.

## 5. Hand-written machinery that exists more than once

Each line is separate code in separate repositories for one job. Lines are in brackets.

### 5.1 What is drawn

| Job | Where |
|---|---|
| Rules over a drawn frame | collet `tests/src/auditor.rs` (572); strop `crates/strop-view/src/audit.rs` (372); writfold `crates/writfold-harness-view/tests/frame_check*` (1,953, 6 files); haft planned |
| Stored frames with colour names | collet `tests/src/plate.rs` (261) with `tests/plates` (1,744, 35 files); strop `crates/strop-view/src/golden.rs` (175) with `crates/strop-view/src/golden/` (14,682, 282 files); writfold `crates/writfold-harness-view/tests/golden.rs` (370) and `crates/writfold-harness-view/tests/frame_check/plate.rs` (358); haft planned |
| Simulator of a terminal line | collet `tests/src/vt_sim.rs` (325); writfold `apps/writfold-agent/tests/vt_sim.rs` (316). Strop uses a terminal library |
| Running the program in a pseudo-terminal | collet `tests/pty_smoke.rs` (4,263); strop `crates/strop/tests/terminal_editor` (3,370, 16 files); rootle `e2e/tui.py` (321) and `e2e/test_pty.py` (138); cadence `tests/pty_smoke.rs` (75); writfold `apps/writfold-agent/tests/*.py` (17,134, 73 files) |
| Contrast of colours | collet `crates/collet-term/src/contrast.rs` (317); tympan `crates/tympan-model/src/contrast.rs` (548) and `crates/tympan-engine/src/contrast.rs` (444); rootle `crates/rootle/src/theme/tests.rs` (253); strop, writfold and alder inside other files; three or more website scripts |
| Rules of a key table | collet `crates/collet-tui/src/canon.rs` (613) and `lean/Collet/Canon.lean` (632); alder `crates/alder-command/src/tests.rs` (736); strop, writfold and rootle in their tests |
| Laws of terminal layout, in Lean | collet `lean/Collet/Draw.lean` (1,124); strop `proofs/Draw` (1,607, 6 files); writfold `proofs/cells` (2,200, 8 files) |
| Cleaning of control characters | collet `crates/collet-term/src/sanitize.rs` (219); rootle `crates/rootle/src/sanitize.rs` (76) |

### 5.2 Models

| Job | Where |
|---|---|
| Running TLC and its planted faults | tympan `scripts/bounded` (718); frisket `scripts/bounded` (718); gripsack `scripts/check_models.sh` (123); strop `models/check.sh` (141); rootle `specs/check.sh` (40); splicery `scripts/run_model.py` (455); weft `scripts/run_model.py` (126); writfold `scripts/bounded*` (1,699, 5 files) |
| Planted faults for an Alloy model, `calibrate.py` | gripsack `models/relational/calibrate.py` (279); strop `models/relational/calibrate.py` (306); tympan `models/relational/calibrate.py` (290); collet `models/relational/calibrate.py` (179); alder `models/relational/calibrate.py` (304). tauten has a referee for the same job |

### 5.3 Ties between a model and the code

| Job | Where |
|---|---|
| Lean answers compared with Rust answers | collet `tests/lean_differential.rs` (2,895); cadence `tests/lean_differential.rs` (339); deburr `crates/deburr-kernel/tests/lean_vectors.rs` (424); writfold `crates/writfold-cells/tests/lean_differential.rs` (349); weft `scripts/rust_differential.py` (90) and `scripts/algebra_differential.py` (199); splicery `tools/check_surface_differential.py` (345); strop in its drawing tests |
| A program's log judged by a TLA+ model | strop `models/validate_trace.py` (290) and `models/trace-check.sh` (78); rootle replays orders made by its model (`crates/stdio/src/routing/tests.rs`) |

### 5.4 Proofs

| Job | Where |
|---|---|
| Audit of axioms and claims, `proofs/Audit.lean` | gripsack `proofs/Audit.lean` (651); strop `proofs/Audit.lean` (373); collet `proofs/Audit.lean` (521); cadence `proofs/Audit.lean` (189); tympan `proofs/Audit.lean` (182); frisket `proofs/Audit.lean` (182); writfold `proofs/Audit.lean` (4,329); tauten `proofs/Audit.lean` (126); rootle `proofs/Audit.lean` (54); splicery `proofs/Audit.lean` (73); weft `proofs/Audit.lean` (68); deburr `proofs/Audit.lean` (31) |
| Gate script, `proofs/gate.sh` | gripsack `proofs/gate.sh` (53); strop `proofs/gate.sh` (88); collet `proofs/gate.sh` (42); cadence `proofs/gate.sh` (42); tympan `proofs/gate.sh` (76); frisket `proofs/gate.sh` (67); writfold `proofs/gate.sh` (148); tauten `proofs/gate.sh` (90); rootle `proofs/gate.sh` (49); splicery `proofs/gate.sh` (32); weft `proofs/gate.sh` (32) |
| Translation script, `proofs/extract.sh` | tympan `proofs/extract.sh` (97); frisket `proofs/extract.sh` (97); writfold `proofs/extract.sh` (46); rootle `proofs/extract.sh` (43); splicery `proofs/extract.sh` (62); weft `proofs/extract.sh` (42) |

### 5.5 Checks that a check can fail

| Job | Where |
|---|---|
| Runner of planted faults in proofs or code | writfold `laws/core_mutants.py` (5,678); weft `proofs/mutants.py` (232); splicery `proofs/mutants.py` (278); rootle `proofs/mutants.py` (205); deburr `scripts/kernel_mutants.py` (76) |
| Planted faults that show that a gate sees them | gripsack `scripts/tauten_planted.py` (108); alder `tools/xtask/src/plants.rs` (280); writfold `scripts/tauten_step.py` (269) |
| Exploration of crashes on a fake filesystem | gripsack `crates/gripsack-engine/src/port/mem*` (2,230, 4 files); alder `crates/alder-fileops/src/save_tests.rs` (347); cadence in `src/store.rs`; writfold `crates/writfold-kb/tests/*faults*` (4,652, 23 files) |

### 5.6 Source and architecture

| Job | Where |
|---|---|
| Layers, dependencies and effects by reading the source | gripsack `scripts/check_architecture.py` (543); deburr `scripts/check_architecture.py` (124); strop `.github/scripts/gate-levels.py` (116), `.github/scripts/edit-gate.py` (103), `.github/scripts/session-gate.py` (49), `.github/scripts/engine-ratchets.py` (385); alder `tools/xtask/src/graph.rs` (340), `tools/xtask/src/spawn.rs` (215), `tools/xtask/src/refcell.rs` (324); writfold `tools/writfold-xtask/src` (7,558, 43 files); weft `tools/weft-quality` (2,802, 20 files) |
| Call of tauten in a container | tympan `scripts/tauten-check` (52); frisket `scripts/tauten-check` (48); writfold `scripts/tauten-check` (31); strop `.github/scripts/tauten-gate.sh` (48); alder `.github/scripts/tauten-gate.sh` (88) |

### 5.7 Documents, evidence and release

| Job | Where |
|---|---|
| Claims in documents against tests and theorems | gripsack `scripts/check_spec.py` (1,335); alder `tools/xtask/src/claims.rs` (510); weft `scripts/check_traceability.py` (149); writfold `laws/law_coverage.py` (336); deburr `scripts/check_docs.py` (87) |
| Table of tasks and tools (the basis) | collet `tests/basis.rs` (602); gripsack `crates/gripsack/tests/basis.rs` (369); strop `docs/basis/check_basis.py` (230); haft `scripts/check_basis.py` (250); kerf `scripts/check_basis.py` (169); tauten `docs/basis/check_basis.py` (299) |
| Front matter of RFCs, `rfc_frontmatter.py` | tympan `scripts/rfc_frontmatter.py` (104); frisket `scripts/rfc_frontmatter.py` (97); deburr `scripts/rfc_frontmatter.py` (104); writfold `scripts/rfc_frontmatter.py` (99) |
| Receipts and records of a run | writfold `scripts/writfold_gate.py` (335) and `scripts/writfold_evidence.py` (221); splicery `scripts/evidence.py` (114); weft `scripts/evidence.py` (109); the workspace build server |
| Release | gripsack `scripts/release.py` (695); tympan `scripts/release.py` (533); alder `tools/iso-release/release.py` (351); writfold `scripts/release*` (2,192, 3 files); strop `.github/scripts/release-local.sh` (224); rootle `.github/scripts/release-local.py` (181); deburr `scripts/release` (85); collet `scripts/verify-packaging.sh` (179) |
| Watching pinned versions | gripsack `scripts/check_pins.py` (562); deburr `scripts/packs_watch` (284) |
| Licence notices | writfold `scripts/third_party_notices.py` (279); weft `scripts/package_licenses.py` (62); splicery `tools/package_licenses.py` (586) |
| Wiki made from the repository, `sync_wiki.sh` | haft `scripts/sync_wiki.sh` (129); kerf `scripts/sync_wiki.sh` (76) |

Copies: frisket took 14 files from tympan. Three are still identical (`proofs/extract.sh`, `proofs/Audit.lean`, `spec/Dockerfile.bounded`), and nothing compares them. The table is in [tympan, section 6](products/tympan.md).

## 6. Needs and faults

### 6.1 Needs

Of the 622 needs, 350 have "none" or "unknown" in the column "known machinery in this workspace". The pages have all of them. They are recorded as their documents state them; whether they can be met was not judged. These are the ones that recur, or that no product has machinery for.

| What is wanted | Rows |
|---|---|
| Every documented chain of commands runs on the built programs, and what one part emits the next accepts | COL-N01, COL-N16, GRIP-N07, GRIP-N08, HAF-N16, KER-N04, KER-N21 |
| Each refusal and each stuck state has a way out | GRIP-N04, COL-N15, HAF-N23, TAL-N22, TAL-N23, TAL-N24, KER-N16 |
| Two states that differ in something that matters give different output | GRIP-N05, COL-N08, STROP-N02, TYM-N03, TYM-N05 |
| Running a command twice equals running it once, on the built program | GRIP-N09, COL-N11, COL-N14, TYM-N07 |
| The real program is stopped at many points, or the power is cut on a real disk | GRIP-N02, GRIP-N36, COL-N21, HAF-N29, TAL-N02, KER-N27 |
| A write of several files is all or nothing, or says what it did | STROP-N06, KER-N16, COL-N25, COL-N07 |
| A theorem counts only if shipped code calls the function | TYM-N12, TYM-N27, WEF-N02, WEF-N03, SPL-N05, GRIP-N14, ROO-N02 |
| Everything in the source is on the picture, and everything on the picture was checked | TYM-N01, TYM-N06, TYM-N18, FRI-N05, HAF-N05 |
| A finished page, slide or window is measured: overflow, gaps, edges, colours | FRI-N27, ALD-N34, ALD-N36, ALD-N39, TYM-N16 |
| Time from key to screen, frame time, start, idle cost, memory | ALD-N40, ALD-N41, CAD-N05, CAD-N06, COL-N18, HAF-N13, ROO-N13, TAL-N13, KER-N15 |
| Behaviour in each terminal, with few colours, and with double-height rows | COL-N28, STROP-N37, STROP-N41, HAF-N35, CAD-N16 |
| Keyboard for every task, screen reader, translation, right-to-left text | ALD-N48, ALD-N52, TYM-N35 |
| One source of colours, keys or marks for several programs | COL-N38, COL-N39, COL-N52, STROP-N31, STROP-N34, ALD-N79 |
| Two parts that do one job agree | COL-N32, COL-N41, STROP-N35, STROP-N36, KER-N30 |
| Comparison with the real tool over its versions | DEB-N08, COL-N31, COL-N46, ALD-N60, TAL-N05 |
| Sentences in documents agree with the program | GRIP-N21, COL-N17, COL-N50, COL-N51, TYM-N28, TAU-N06, STROP-N42 |
| Tests and timing give one verdict on a loaded machine | GRIP-N51, ALD-N65, COL-N47 |
| Known security advisories for dependencies | SPL-N09, WEF-N07, WRI-N72 |
| Who made a release can be checked | GRIP-N39, DEB-N23, COL-N54, ALD-N10 |
| Evidence made on one machine holds on another | WRI-N47, WEF-N09 |
| Example files shared across repositories | TAL-N15, HAF-N37, KER-N33 |
| What a command line will change, before it runs | HAF-N18, TAL-N17, COL-N13 |
| What is known after a reply was lost | HAF-N22, HAF-N24, KER-N17, TAL-N19 |
| A limit that the design cannot pass is shown before code exists | TAL-N20 |
| The same commit builds the same bytes, or the same set, across time and machines | ALD-N09, GRIP-N42, TYM-N24 |
| Acceptance by use: an owner's walk, a trial, a comparison of agents | CAD-N07, STROP-N56, SPL-N06, WRI-N78, TYM-N42 |
| One command, or one image, that runs all formal checks of a project | TAU-N08, TAU-N33 |

Alder's documents ask for guarantees under its security policy. This inventory says only that guarantees of that kind are wanted, where its public documents say so.

### 6.2 Faults, by what let them through

The classes are this inventory's. The examples are not complete, and the count per class was not taken. Each row on a product's page names the check that would have caught the fault, or says "not stated". Splicery records no fault.

| Class | Examples | Checks the projects name for it |
|---|---|---|
| Each part passes its tests and the chain does not work | COL-F03, COL-F04, COL-F26, COL-F28, GRIP-F14, GRIP-F26 | the documented chain on the built programs |
| A check that was green and could not fail, or did not run | FRI-F02, COL-F36, ALD-F12, GRIP-F29, CAD-F12, TAU-F04, STROP-F30, ROO-F13 | a planted fault; a count of what was reached |
| A proof or model about something the program does not do | WRI-F01, WRI-F03, CAD-F08, STROP-F38, TYM-F32, ROO-F12 | a check that proved code is called; the real message kinds in the model |
| The checker and the checked share one blind spot | TYM-F10, COL-F25, TYM-F01 | a second, independent reader of the finished output |
| Input accepted and then ignored | TYM-F24, TYM-F31, FRI-F09, CAD-F11, STROP-F51, ALD-F33 | a test through every key in every place |
| A failure shown as empty, as old data, or as success | COL-F09, COL-F12, ROO-F09, ALD-F27, TAU-F02, TAU-F12, STROP-F46, GRIP-F15 | an input that fails; a stand-in that does nothing and exits 0 |
| The preview and the action differ | GRIP-F04, GRIP-F27, STROP-F29 | comparison of the preview with what ran |
| A person's file or link was replaced | GRIP-F01, GRIP-F02, GRIP-F03, COL-F07, STROP-F02, STROP-F03, ALD-F34 | untouched files beside the target, compared after |
| A key reached the wrong thing | WRI-F10, WRI-F11, HAF-F13, HAF-F14, ALD-F21, STROP-F14 | events placed in both orders, with no clock |
| Order, load or a slow start | ALD-F06, ALD-F24, ALD-F25, GRIP-F32, STROP-F24, ROO-F01, CAD-F04 | a fixed order in the test; a slowed machine |
| A drawing that was wrong to the eye | ALD-F20, COL-F35, FRI-F04, FRI-F11, TYM-F15, WEF-F05 | rules over the finished frame or page; a person |
| Documents that no longer say what the program does | COL-F18, DEB-F04, DEB-F10, FRI-F01, STROP-F47, STROP-F52, TAU-F16, WEF-F06, WRI-F60, KER-F03 | comparison of names and counts with the tree |
| A fix lost in a rewrite | TAU-F05, TAU-F06 | the old regression tests |
| Two products expect different things from each other | HAF-F10, TAL-F05, KER-F13 | shared example files |

## 7. Seams between the products

| Seam | What passes | What checks it today | Detail |
|---|---|---|---|
| haft, kerf, tally | hooks, records, citations, edits, the box | nothing mechanical. A ledger of 38 rows kept by hand: 12 agree, in 15 the provider is silent, 8 contradict, 3 assume a program that does not exist | `writfold-dev/tally` `docs/family/seam-ledger.md`; [tally](products/tally.md), [haft](products/haft.md), [kerf](products/kerf.md), section 6 |
| collet and strop | locations (`collet.loc.v1`), the editor helper, colours, key rules | task tables in both, written by hand. No joint run. No comparison of the two palettes | [collet](products/collet.md), [strop](products/strop.md), section 6; collet-dev/collet#69 to #76; stropdev/strop#1271 to #1273 |
| gripsack and deburr | the deployment plan as JSON | one test on gripsack's side; a strict reader on deburr's. No joint run | gripsack-dev/gripsack#982; [deburr](products/deburr.md), section 6 |
| gripsack and collet | shell variables, completion data, theme files that are links | claim `ENV-10` on gripsack's side. No joint test found | [gripsack](products/gripsack.md), section 6 |
| gripsack installs the others | release files, checksums, names | each release's own checks; deburr has a script for its package, by hand | `deburr-dev/deburr` `scripts/verify_gripsack_release.py` |
| tympan and frisket | five crates by tag `v0.12.2`, drawings, copied scripts | frisket's tests compare marks in a PDF with tympan's picture. Tympan does not run frisket | [tympan](products/tympan.md), [frisket](products/frisket.md), section 6 |
| tauten and the products | images and versions, library types, exit status, lock files | the pins. Planted faults in gripsack and writfold show that the gate sees a breach. A rehearsal against two products is wanted (tauten-dev/tauten#309) | [tauten](products/tauten-as-product.md), section 6 |
| build server and rootle, gripsack, deburr | profile in `.ci/pilot.json`; a receipt | the release scripts of rootle and gripsack read the record | [rootle](products/rootle.md), section 6 |
| writfold and weft | a control contract, copied | weft runs a real session by hand. Writfold archived its part | [weft](products/weft.md), section 6 |
| splicery, writfold, kerf | a kernel crate and its theorems | the proofs in splicery. Nothing checks the copy | [splicery](products/splicery.md), section 6 |
| strop and deburr | key tables for a pack | a generator, run by hand at a fixed commit | [deburr](products/deburr.md), section 6 |
| strop's palettes in rootle and cadence | six palettes said to match | nothing | [rootle](products/rootle.md), [cadence](products/cadence.md), section 6 |
| products and their websites | installer, version, counts, rule pages, pictures | mostly the website's own script, by hand (section 10) | each page, section 6 |

## 8. What the front end changes

"Proof" is a theorem on shipped code. "Model proof" is a theorem on a model written by hand and tied to the code by compared answers. "Frames" and "images" are tests against what was drawn. "Test" is any other test. "Rule" is a convention that people follow.

### 8.1 Terminal programs

| What a person sees or types | strop | collet | writfold | rootle | cadence | haft |
|---|---|---|---|---|---|---|
| Layout fits its area | proof, model proof, frames | model proof, frames | model proof, frames | test | test on named words | planned |
| The approved look is kept | stored frames | stored frames | stored frames | nothing | nothing | planned |
| Rules at many widths | 6 widths | 8 widths | 20 to 200 columns | test on named cases | rule (least size) | planned, 40 to 300 |
| Contrast | frames, model proof | model proof, frames | frames | test on numbers | rule | planned |
| Meaning without colour | test on the real program | frames, chosen pairs | frames | command output only | rule | planned |
| Terminals with fewer colours | rule | test, in part | unknown | unknown | unknown | unknown |
| One key, one meaning | test | model proof, test | model proof, test | one table, test | rule | planned proof |
| Hints tell the truth | test | model proof, test | test | one table, review | rule | planned, in part |
| Keys split over several reads | test, exhaustive when short | test | test | unknown | unknown | unknown |
| Control characters in outside text | frames, test | model proof, frames | test | test of the function; rule for its use | unknown | planned |
| Painted screen equals the intended frame | frames in a pseudo-terminal | test of the bytes | Kani at small sizes | rebuilt screen in a pseudo-terminal | nothing | planned |
| The terminal is given back | test; no test for a panic | test on some ways out | test | test | test | planned |
| Time from key to screen | samples by hand | test, in part | test for Esc; counted work | nothing | nothing | planned |
| The look as a whole | rule | rule, a design document | rule | rule | rule | rule |

Gripsack, deburr, splicery, weft, tauten and the planned tally and kerf print text and JSON. For them this section comes down to K04, K19, K22 and K23.

### 8.2 The GUI: alder

Alder's page lists 48 things that a person sees or types. **None is held by a proof, and none by a comparison of a picture or frame.** 26 have another test, 4 are conventions, 18 have nothing yet.

| Group | Held by |
|---|---|
| Key table, labels, numbers, what a button offers, update and window state | random tests on models without a toolkit |
| Colours, corners, icon names | values computed from the tokens; a linter. Not read from the screen |
| Lock, unlock, global keys, clicks on a notice | a drill in a virtual machine |
| Likeness to the drawings, motion | a person, with a screenshot or a capture |
| Clipped labels, several monitors, fractional scale, contrast on translucent panels, time, screen reader, translation | nothing yet |

The project states the limit itself: GTK, Relm4 and QML code "cannot be proved and is only partly testable" (`alderlinux/alder` `docs/engineering.md:159`).

What is left of strop's window: the protocol between editor and client has a proof, a TLA+ model and tests. Fonts, pixels, scaling and system keys have nothing; closed issues of the old window record them ([strop](products/strop.md), section 7c).

### 8.3 Pictures and pages: tympan and frisket

| What a person sees | tympan | frisket |
|---|---|---|
| Nothing overlaps or is cut off | proof over the scene; independent audit of the finished SVG and PNG | proof of the arithmetic; tests on the files. Overflow on a finished page: nothing |
| Everything in the source is there | test over a corpus; open gap (tympan-dev/tympan#543) | tests per construct |
| Contrast and least size of type | test, and a check in each run | size of a placed figure, in each run |
| Alignment and baselines | test over a corpus | nothing found |
| The same bytes each time | test | test |
| Text for a screen reader | a title or an `alt` is asked for; no other check found | unknown |
| The look as a whole | a person | a person |

## 9. Wishes about the tooling itself

Each page has a section 5 with the exact words and their place. Themes that occur in more than one product:

| Theme | Where |
|---|---|
| Theorems are about the shipped code, not a copy | strop `AGENTS.md:126`; alder `docs/verification.md:5` |
| An artefact stays only if it is a proof about shipped code, a test a person can see the use of, or a counterexample finder with a recorded catch | strop `AGENTS.md:147`; alder `docs/verification.md:477` |
| No checkers of checkers, no store of receipts | gripsack `AGENTS.md:197`; deburr `AGENTS.md:40`; strop `AGENTS.md:150` |
| Evidence is a stored record bound to its subject | writfold `AGENTS.md:7`; splicery `AGENT_START_HERE.md:19`; weft `docs/build-and-qualification.md:19` |
| Never widen a limit to get a green result | tally `AGENTS.md:40`; haft `AGENTS.md:27`; kerf `AGENTS.md:30`; strop `AGENTS.md:91` |
| No ratchet file: fix the finding | tympan `AGENTS.md:88`; frisket `AGENTS.md:45` |
| Ratchets that only shrink | strop `AGENTS.md:95`; alder `docs/rfcs/2026-12-11-monorepo-and-app-architecture.md:183` |
| The writer of a check does not see the reasons behind the objective | haft `docs/world-charter.md:99`; kerf `docs/world-charter.md:100` |
| The number of theorems is not a goal | tally `docs/rfcs/2026-12-31-verification-boundaries-and-formal-models.md:15`; kerf `docs/rfcs/2026-12-31-model-and-completeness-basis.md:92` |
| Proved code must have a caller | tympan-dev/tympan#505; writfold `docs/writfold/evidence-by-layer.md:109`; frisket `docs/spec/kernel.md:14-15` |
| The cost of a method is named: proof effort, hours of mutants, slow containers | cadence `docs/rfcs/2026-12-28-v2-architecture-and-clean-slate.md:33`, `:37-39`; collet `docs/rfcs/0006-wada-look-plates-and-drawing-proofs.md:398`; writfold-dev/writfold#1890; writfold-dev/weft#2; writfold-dev/splicery#3 |
| What another project would write the same way belongs in tauten | gripsack `AGENTS.md:130` |
| "passed" is told from "did not run" | tally `docs/family/seam-ledger.md:279`; strop `AGENTS.md:207`; collet `docs/rfcs/0015-loop-cut-ownership-charter.md:153` |

## 10. Websites

Eleven repositories, read at `origin/main` on 2027-01-01. Lines are whole files.

| Site | Checks | Started by |
|---|---|---|
| cadence | installer has a header and parses (`.github/workflows/pages.yml`, 61) | push, and daily |
| collet | files, SVG, links, anchors (`tools/check.py`, 93) | push |
| deburr | links, anchors, text for images, size, contrast, stale pages (`website/build.py`, 213); installer (63) | by hand |
| gripsack | examples parse, installer and version from the product (`website/build.py`, 334) | by hand; the workflow checks that two files exist |
| strop | links, retired words, keys against the key table, pictures for four palettes, contrast (`tools/check_site.py`, 300); frames captured from the program (437) | by hand |
| tauten | rule codes, words, links, size, stale pages (`website/build.py`, 1,218); contrast (89); captured output (151) | by hand |
| tympan | links, size, version and claim counts (`website/build.py`, 473); every figure drawn and checked by the product (78) | by hand |
| writfold | links, size, unlisted files (`scripts/check_site.py`, 339); installer tests with stored screens (1,321) and planted faults (100) | push for the first; the rest by hand |
| alder | stale pages, links, size, text for images (`tools/check.py`, 127) | pull request |
| rootle | no open placeholder (`website/build.py`, 396) | push |
| the owner's personal page | none | |

Nine of them have a page script of their own. Links and anchors are checked by separate code in collet, deburr, strop, tauten, tympan, writfold and alder.

## 11. Unknown

| Question | What would settle it |
|---|---|
| Whether any check passes today | running it; nothing was run |
| Whether splicery and weft go on | the owner |
| How the work is split between writfold and its successors until they have code | the owner |
| How often the scripts that no gate starts are run | the owner; no log is in the trees |
| Whether programs outside this workspace read the JSON outputs | a list of readers; gripsack-dev/gripsack#982 asks for one |
| Whether two products would place the same guarantee under the same kind | a second reader grouping the rows without seeing this grouping |
| How much two hand-written tools of one kind agree | running both on the same input; only sizes were compared, and for tympan and frisket the text |
| Which rows changed since the commits of section 2 | reading again at the new commits |

Each page's last section has the questions of that product.
