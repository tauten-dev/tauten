# Kerf: guarantees, needs and machinery

Read at `kerftools/kerf` commit `876ac4cf45a2a74178b1b58cdeca8650e11b28b9` on 2027-01-01. Paths are relative to that repository. This records facts; it chooses nothing.

**What exists is documents and Alloy models. There is no product code.** Almost every guarantee below is a promise made by a design document. In the Machinery column, "planned" means a document or an issue names the check and nothing of it exists.

## 1. What it is

Kerf is planned as a command line tool that reads files in a few formats into records with exact byte ranges, and applies edits to those ranges. An edit is refused if the file changed since it was read (`README.md:4`).

| Fact | Value | From |
|---|---|---|
| Kind of thing | command line tool, a filter in pipes; no daemon | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:12-23` |
| Front ends | eight subcommands, JSONL, shared location records, JSON diagnostics. No terminal interface and no GUI | `AGENTS.md:20`, `AGENTS.md:40` |
| Platform | static Linux x86-64 musl only; native Linux file systems for writes | `AGENTS.md:32`, `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:150` |
| Languages planned | Rust, Lean, Alloy, Python for scripts. TLA+ is ruled out by an RFC and asked for by the charter | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:191-193`, `docs/world-charter.md:71-78` |
| Planned crates | `kerf-kernel`, `kerf-grammars`, `kerf-cli`, `kerf`, and a test crate for the command table | `kerftools/kerf#2`, `kerftools/kerf#3` |
| Formats | Markdown, shell, TOML, JSON, YAML, diffs, and a small pattern language | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:27-113` |
| Rust, Lean, TLA+ lines today | 0, 0, 0. Crates: 0 | `git ls-tree -r origin/main` |
| Alloy | 17 files, 7,753 lines: one base model of 481 lines and 16 one-line mutants | `git show` and `wc -l` |
| Documents | 15 Markdown files, 1,787 lines | `git show` and `wc -l` |
| Scripts | `scripts/check_basis.py` 169 lines, `scripts/sync_wiki.sh` 76 | `wc -l` |
| Tables | 24 tasks, 20 tools, 53 operators | `grep -c` on `docs/basis/tasks.toml` and `docs/basis/tools.toml` |
| CI, hooks, container files | none | `git ls-tree -r origin/main` |
| Live or released | neither | `README.md:2` |
| Issues open | 18 (`kerftools/kerf#1` to `kerftools/kerf#18`). No pull request open | `gh issue list`, `gh pr list` |

The world charter was accepted on 1 January 2027 as proposed. Its contested rows and its objectives are in force provisionally, and it gives the evidence for each objective as "none" (`docs/world-charter.md:71-96`). The decision brief is a draft. The kernel is to be taken over from `writfold-dev/splicery`, which has Rust code and 25 proofs. Kerf itself has none (`docs/rfcs/2026-12-31-kernel-splice-and-verification.md:45-71`, `kerftools/kerf#5`).

## 2. Guarantees

No row has a check that runs by itself. Some rows have an Alloy assertion, which the project marks as not evidence, or a script that a person can start. Each other check is planned and unbuilt. Where a row names Lean theorems, they exist in `writfold-dev/splicery` and not here. They do not cover hashing, the disk or the commit of a file.

| ID | Guarantee | Kind | Stated where | Machinery today | Owner of machinery | Who runs it, when | What a failure looks like | Evidence |
|---|---|---|---|---|---|---|---|---|
| KER-G01 | An edit is applied only to the exact bytes it was computed from | evidence validity | `docs/world-charter.md:71-78` | none today; planned: TLA+ invariant for charter objective O1, and Lean theorems 1, 3 and 12 | planned, nothing exists | nobody; the repository has no gate, CI or hook | a good edit lands in a file that has changed | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:108-114`, `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:143` |
| KER-G02 | After a crash each file is the old one or the complete new one | crash safety | `docs/world-charter.md:71-78` | none today; planned: TLA+ invariant, `explore_cuts` on a file-system fake, and the Tauten `must_finish` rule | planned, nothing exists | nobody; the repository has no gate, CI or hook | a cut-off configuration file | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:144-149`, `kerftools/kerf#16` |
| KER-G03 | Two writers that follow the protocol do not lose each other's edit | concurrent access | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:146-148` | none today; planned: the writers' moves written out in TLA+. An RFC rules TLA+ out (`docs/rfcs/2026-12-31-kernel-splice-and-verification.md:191-193`) | planned, nothing exists | nobody; the repository has no gate, CI or hook | the second writer erases the work of the first | `docs/world-charter.md:71-78`, `kerftools/kerf#16` |
| KER-G04 | Each file is committed on its own, and the documents say that a batch is not one transaction | crash safety | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:149` | none today; planned: tests in the commit issue | planned, nothing exists | nobody; the repository has no gate, CI or hook | half a batch is applied and the user is not told | `docs/world-inventory.md:153`, `kerftools/kerf#16` |
| KER-G05 | A batch is checked in full before the first file is written | effect boundary | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:143` | none today; planned: tests in the commit issue | planned, nothing exists | nobody; the repository has no gate, CI or hook | a bad last edit leaves the first files changed | `kerftools/kerf#16` |
| KER-G06 | An edit that changes nothing writes nothing | effect boundary | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:112` | none today; planned: Lean theorem 18, and a test that counts writes | planned, nothing exists | nobody; the repository has no gate, CI or hook | time stamps change and builds start again | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:143`, `kerftools/kerf#16` |
| KER-G07 | The same edits in any order give the same bytes | determinism | `docs/world-charter.md:80-87` | none today; planned: a property test over generated sets, and Lean theorems 14 and 15 | planned, nothing exists | nobody; the repository has no gate, CI or hook | a result depends on the order of lines in a pipe | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:111`, `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:60-61` |
| KER-G08 | Edits that overlap are refused, each with a reason | edit validity | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:110` | none today; planned: Lean theorems 8 to 12 | planned, nothing exists | nobody; the repository has no gate, CI or hook | text is doubled or lost | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:54-58`, `kerftools/kerf#5` |
| KER-G09 | Each byte outside the edited ranges stays as it was | byte preservation | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:112` | none today; planned: Lean theorem 18 | planned, nothing exists | nobody; the repository has no gate, CI or hook | comments and layout are lost | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:64`, `kerftools/kerf#15` |
| KER-G10 | The length of the result is the old length, less what was removed, plus what was added | arithmetic accounting | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:67` | none today; planned: Lean theorem 21 | planned, nothing exists | nobody; the repository has no gate, CI or hook | bytes go missing without a refusal | `kerftools/kerf#5` |
| KER-G11 | A cut never falls inside a character or inside a CR LF pair | byte preservation | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:15-16` | none today; planned: Lean theorem 2, Kani on the line index, refusal `E0106` | planned, nothing exists | nobody; the repository has no gate, CI or hook | a broken character or a stray line end | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:48`, `kerftools/kerf#7` |
| KER-G12 | The preview shows what the write will do, because both run the same steps | determinism | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:91` | none today; planned: tests that compare the preview with the write | planned, nothing exists | nobody; the repository has no gate, CI or hook | the person approves one change and gets another | `docs/world-inventory.md:212`, `kerftools/kerf#15` |
| KER-G13 | Reading commands and previews can only read | effect boundary | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:91` | none today; planned: Tauten effect rule; the command gets a read-only port | planned, nothing exists | nobody; the repository has no gate, CI or hook | a look at a file changes it | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:118-135`, `kerftools/kerf#4` |
| KER-G14 | With a grammar given, an edited file still parses, or the edit is refused | edit validity | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:118` | none today; planned: fuzzing of the edit path, and refusal `E0503` | planned, nothing exists | nobody; the repository has no gate, CI or hook | an edit that breaks the syntax is written | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:159-169`, `kerftools/kerf#15` |
| KER-G15 | With a grammar given, an insertion adds one node in the named place and changes no neighbour | edit validity | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:119-120` | Alloy assertion `TreeContextBlocksSiblingHeredocAndAnchorAttacks` at `models/relational/KerfSpliceContext.als:366`; AGENTS.md calls it "an earlier claim under repair, not evidence" (`AGENTS.md:79`). planned: fuzzing with injected text | Alloy 6 with this repository's own model; planned, nothing exists | by hand only; no script runs it | text meant as a value becomes a new key or command | `models/relational/KerfSpliceContext.als:366`, `kerftools/kerf#15` |
| KER-G16 | An edit that touches a YAML anchor is refused unless a flag allows it | edit validity | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:121` | Alloy assertion `TreeContextBlocksSiblingHeredocAndAnchorAttacks` at `models/relational/KerfSpliceContext.als:366`; AGENTS.md calls it "an earlier claim under repair, not evidence" (`AGENTS.md:79`). planned: refusal `E0505` and tests | Alloy 6 with this repository's own model; planned, nothing exists | by hand only; no script runs it | a value changes in a far place through an alias | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:161-163`, `kerftools/kerf#11` |
| KER-G17 | A merge of two trees is deterministic and never replaces a container by a scalar | edit validity | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:171-174` | none today; planned: tests in the edit issue | planned, nothing exists | nobody; the repository has no gate, CI or hook | a section disappears | `docs/world-inventory.md:135-136`, `kerftools/kerf#15` |
| KER-G18 | The TOML and JSON readers accept and split files as the common parsers do | agreement with another implementation | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:56` | none today; planned: differential tests against `toml` and `serde_json` | planned, nothing exists | nobody; the repository has no gate, CI or hook | a file is read in one way by kerf and in another by the program that uses it | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:176-182`, `kerftools/kerf#8` |
| KER-G19 | The Markdown reader finds the same code blocks as a common parser | agreement with another implementation | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:56` | none today; planned: differential test against `pulldown-cmark` | planned, nothing exists | nobody; the repository has no gate, CI or hook | prose is read as code | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:27-33`, `kerftools/kerf#9` |
| KER-G20 | The shell reader splits words as the shell does | agreement with another implementation | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:56` | none today; planned: differential test against `bash -n` and `shfmt` | planned, nothing exists | nobody; the repository has no gate, CI or hook | a command is missed or misread | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:35-39`, `docs/world-inventory.md:274`, `kerftools/kerf#10` |
| KER-G21 | The YAML reader agrees with a common parser on the part it supports | agreement with another implementation | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:56` | none today; planned: differential test against `saphyr` | planned, nothing exists | nobody; the repository has no gate, CI or hook | an indent is read wrongly | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:48`, `kerftools/kerf#11` |
| KER-G22 | A match in Markdown prose is never reported as code | truthful status | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:33` | none today; planned: tests in the Markdown issue | planned, nothing exists | nobody; the repository has no gate, CI or hook | a rule fires on an example in text | `kerftools/kerf#9` |
| KER-G23 | A command whose name is computed is marked as such, and is not guessed | truthful status | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:126` | none today; planned: tests in the shell issue | planned, nothing exists | nobody; the repository has no gate, CI or hook | a safety rule passes a command it could not read | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:39`, `kerftools/kerf#10` |
| KER-G24 | A change in layout or comments only is told apart from a change in meaning | truthful status | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:127-128` | Alloy assertion `TokenStreamEqualityPreservesExactNonTriviaSequence` at `models/relational/KerfSpliceContext.als:419`; AGENTS.md calls it "an earlier claim under repair, not evidence" (`AGENTS.md:79`). planned: fuzz target on the classifier | Alloy 6 with this repository's own model; planned, nothing exists | by hand only; no script runs it | a real change is called harmless | `models/relational/KerfSpliceContext.als:419`, `kerftools/kerf#12` |
| KER-G25 | A bare patch is refused for classification, because whole files are needed | truthful status | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:54` | none today; planned: refusal `E0402` | planned, nothing exists | nobody; the repository has no gate, CI or hook | a guess from a fragment | `docs/world-inventory.md:195`, `kerftools/kerf#12` |
| KER-G26 | Two words on joined lines are not called a layout change where line ends have meaning | truthful status | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:57-64` | none today; planned: tests by language. The inventory lists languages without a rule | planned, nothing exists | nobody; the repository has no gate, CI or hook | a broken program is called unchanged | `docs/world-inventory.md:277`, `kerftools/kerf#12` |
| KER-G27 | Reading takes linear time in one pass, and nesting stops at 64 | input and size limits | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:103-106` | none today; planned: fuzzing, and refusals by code | planned, nothing exists | nobody; the repository has no gate, CI or hook | a small file blocks the caller | `AGENTS.md:27`, `AGENTS.md:41`, `docs/world-inventory.md:276` |
| KER-G28 | Input, result and replacement text are at most 16 MiB, and a batch has at most 4,096 edits | input and size limits | `AGENTS.md:41` | none today; planned: Lean theorems 5 and 19, Kani on the limits | planned, nothing exists | nobody; the repository has no gate, CI or hook | memory runs out in a hook | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:160-163`, `docs/world-inventory.md:186` |
| KER-G29 | No input can make a reader or the edit step panic | panic freedom | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:166-174` | none today; planned: seven fuzz targets and four Kani harnesses | planned, nothing exists | nobody; the repository has no gate, CI or hook | the tool dies on a strange file | `kerftools/kerf#7`, `kerftools/kerf#12` |
| KER-G30 | No unwrap or unchecked arithmetic in product code | panic freedom | `AGENTS.md:33` | none today; planned: compiler lints and overflow checks | planned, nothing exists | nobody; the repository has no gate, CI or hook | the program stops on odd input | `kerftools/kerf#2` |
| KER-G31 | A pattern match is the same on each run and never tries again from the start | determinism | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:71-113` | none today; planned: checks on the pattern when it is loaded, refusals `E0301` to `E0305` | planned, nothing exists | nobody; the repository has no gate, CI or hook | a search hangs | `AGENTS.md:27`, `kerftools/kerf#13` |
| KER-G32 | Folders are walked in name order | determinism | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:25` | none today; planned: tests on the command line | planned, nothing exists | nobody; the repository has no gate, CI or hook | output changes between machines | `docs/world-inventory.md:213`, `kerftools/kerf#13` |
| KER-G33 | No command reads or writes outside the root folder, and no linked folder is followed | containment | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:141-142` | Alloy assertion `Ring3HostWalkNeverEscapesRootOrFollowsSymlink` at `models/relational/KerfSpliceContext.als:435`; AGENTS.md calls it "an earlier claim under repair, not evidence" (`AGENTS.md:79`). planned: tests against the real file system | Alloy 6 with this repository's own model; planned, nothing exists | by hand only; no script runs it | an edit lands in another project | `models/relational/KerfSpliceContext.als:435`, `kerftools/kerf#16` |
| KER-G34 | Each record carries the path, the digest of the file and the byte range | evidence validity | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:96-101` | none today; planned: `tauten::persisted` and tests | planned, nothing exists | nobody; the repository has no gate, CI or hook | a later edit cannot be checked | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:36-45`, `kerftools/kerf#4` |
| KER-G35 | Output is one JSON object per line, in a fixed schema | machine output contract | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:36-45` | none today; planned: `tauten::persisted`, and validation against the derived schema | planned, nothing exists | nobody; the repository has no gate, CI or hook | a script breaks | `kerftools/kerf#4`, `kerftools/kerf#14` |
| KER-G36 | Each record that is printed is valid under the schema that `kerf schema` prints | machine output contract | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:133` | none today; planned: a test of all records against the schema | planned, nothing exists | nobody; the repository has no gate, CI or hook | a consumer rejects a true record | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:139-145`, `kerftools/kerf#14` |
| KER-G37 | Places are written in the shared format `collet.loc.v1`, with columns counted in characters | machine output contract | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:71-75` | none today; planned: a check of the seven fields | planned, nothing exists | nobody; the repository has no gate, CI or hook | an editor opens at the wrong column | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:13-14`, `docs/world-inventory.md:166`, `kerftools/kerf#17` |
| KER-G38 | Exit 0 means clean, 1 means a finding, 2 means a refusal | machine output contract | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:27-30` | none today; planned: tests on the command line | planned, nothing exists | nobody; the repository has no gate, CI or hook | a caller takes a refusal as a finding | `writfold-dev/tally docs/family/seam-ledger.md:76`, `kerftools/kerf#17` |
| KER-G39 | Each refusal is one of 27 codes, with a place and a help line | closed error vocabulary | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:81-111` | none today; planned: a test that visits each code, with text and JSON fixtures | planned, nothing exists | nobody; the repository has no gate, CI or hook | the person sees a raw error | `AGENTS.md:96`, `docs/world-inventory.md:181`, `kerftools/kerf#4` |
| KER-G40 | Each refusal tells what to do next | way out of every stop | `AGENTS.md:96` | none today; planned: fixtures for each help line; none is written | planned, nothing exists | nobody; the repository has no gate, CI or hook | the person is stuck at a refusal | `docs/world-inventory.md:181` |
| KER-G41 | A change to a record's fields must be explicit | stored format stability | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:36-45` | none today; planned: `tauten::persisted` and its lock file | planned, nothing exists | nobody; the repository has no gate, CI or hook | stored edit requests stop working | `kerftools/kerf#4` |
| KER-G42 | The tool only touches files: no network, no child programs and no clock | effect boundary | `AGENTS.md:23-26` | none today; planned: Tauten effect rule and a deny list | planned, nothing exists | nobody; the repository has no gate, CI or hook | a filter does things nobody asked | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:77-149`, `kerftools/kerf#2` |
| KER-G43 | The readers take bytes and return records, and do nothing else | effect boundary | `docs/rfcs/2026-12-31-builtin-codecs-and-micro-grammars.md:12` | none today; planned: Tauten `E001` | planned, nothing exists | nobody; the repository has no gate, CI or hook | a parser opens a file | `kerftools/kerf#7` |
| KER-G44 | Crate dependencies point inwards only | code structure | `AGENTS.md:48` | none today; planned: Tauten module rules and an architecture script | planned, nothing exists | nobody; the repository has no gate, CI or hook | the kernel depends on the command line | `kerftools/kerf#2` |
| KER-G45 | The structure rules have no exception lists, and planted violations must be refused | check calibration | `AGENTS.md:30` | none today; planned: a separate project of planted violations | planned, nothing exists | nobody; the repository has no gate, CI or hook | a rule passes because of a list | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:153`, `kerftools/kerf#2` |
| KER-G46 | The checker of the task table refuses planted bad tables | check calibration | `kerftools/kerf#3` | none today; planned: negative tests of the checker | planned, nothing exists | nobody; the repository has no gate, CI or hook | a wrong table passes | `scripts/check_basis.py:97-115` |
| KER-G47 | Each formal check has an altered version that must fail | check calibration | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:184-189` | 16 Alloy mutants in `models/relational/mutants/`, each with one changed line that must give a counterexample; no script runs them. planned: calibration of Lean theorems by tauten | Alloy 6 with this repository's own models; planned, nothing exists | by hand only | a model that proves nothing is trusted | `AGENTS.md:74-81` |
| KER-G48 | Each of 24 listed tasks can be done in at most three steps | command set completeness | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:152-157` | `scripts/check_basis.py`, which searches hand-written tables of tasks and tools; the task table is marked as an earlier claim under repair (`AGENTS.md:14`). planned: one real run for each task | own script; planned, nothing exists | by hand only | the person must copy text by hand | `kerftools/kerf#3`, `kerftools/kerf#17` |
| KER-G49 | Removing any of the eight commands breaks at least one task | command set completeness | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:90` | `scripts/check_basis.py`, which searches hand-written tables of tasks and tools; the task table is marked as an earlier claim under repair (`AGENTS.md:14`). the same rule as a Rust test | own script | by hand only | two commands do the same thing | `scripts/check_basis.py:149-163`, `kerftools/kerf#3` |
| KER-G50 | No command is added if a pipe of existing tools can do the task | command set completeness | `AGENTS.md:15` | `scripts/check_basis.py`, which searches hand-written tables of tasks and tools; the task table is marked as an earlier claim under repair (`AGENTS.md:14`). review by the owner | own script | by hand only | the tool grows without need | `AGENTS.md:13-14` |
| KER-G51 | What kerf prints for tally is accepted by tally | agreement across a seam | `docs/world-charter.md:89-96` | none today; planned: the real pipe run on shared files | planned, nothing exists | nobody; the repository has no gate, CI or hook | tally rejects or misreads the records | `writfold-dev/tally docs/family/seam-ledger.md:69-74`, `kerftools/kerf#17` |
| KER-G52 | Text sent through the tool as a filter comes back changed as asked, or is refused | agreement across a seam | `docs/world-charter.md:89-96` | none today; planned: the real pipe run on shared files | planned, nothing exists | nobody; the repository has no gate, CI or hook | an editor replaces text with a wrong result | `writfold-dev/tally docs/family/seam-ledger.md:242`, `docs/world-inventory.md:177` |
| KER-G53 | The file-system fake behaves as the real one does | agreement with another implementation | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:118-135` | none today; planned: one test suite on both | planned, nothing exists | nobody; the repository has no gate, CI or hook | tests pass on a world that does not exist | `kerftools/kerf#16` |
| KER-G54 | Speed is measured and recorded; no limit is set yet | speed budget | `AGENTS.md:42` | none today; planned: a benchmark profile with `hyperfine` | planned, nothing exists | nobody; the repository has no gate, CI or hook | a hook becomes slow | `kerftools/kerf#17` |
| KER-G55 | The proof run stays under two minutes | speed budget | `kerftools/kerf#5` | none today; a stated budget; no gate measures it | none | nobody; the repository has no gate, CI or hook | people stop running the proofs | `kerftools/kerf#6` |
| KER-G56 | The release is one static binary with a parts list, checksums and an offline installer | supply chain and release | `kerftools/kerf#18` | none today; planned: `release.py` | planned, nothing exists | nobody; the repository has no gate, CI or hook | a user installs something else | `AGENTS.md:31-32`, `docs/world-inventory.md:288` |
| KER-G57 | The published wiki pages have no broken links | document agreement | `kerftools/kerf#18` | the link check inside `scripts/sync_wiki.sh`, which runs only as part of a push to the wiki | own script | by hand only | a reader meets a dead link | `scripts/sync_wiki.sh:53-66` |
| KER-G58 | The copy of the kernel stays equal to the one in splicery | document agreement | `kerftools/kerf#5` | none; rests on convention or review | none | nobody; the repository has no gate, CI or hook | a fix in one never reaches the other | `docs/world-inventory.md:286` |
| KER-G59 | No agent accepts an RFC or records a proposal as the owner's answer | human decision reserved | `AGENTS.md:12` | none; rests on convention or review | none | nobody; the repository has no gate, CI or hook | a design is in force that nobody chose | `AGENTS.md:111-113` |
| KER-G60 | An artifact stays only if it is a proof, a test or a contract | document agreement | `AGENTS.md:97` | none; rests on convention or review | none | nobody; the repository has no gate, CI or hook | readers follow a dead document | `AGENTS.md:98` |

## 3. Needs without machinery

Every planned check in section 2 is also a need, because none is built. This table lists the kinds of machinery once each, then the questions for which the design names no check. "Known machinery" names a place to look. It does not say that the machinery fits.

| ID | Need | Asked for where | Check that would catch it, according to the source | Known machinery in this workspace that addresses it |
|---|---|---|---|---|
| KER-N01 | 25 proofs over the shipped Rust kernel | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:45-71`, `kerftools/kerf#5`, `kerftools/kerf#6` | Lean 4 over translated Rust, calibrated with no failures | `writfold-dev/splicery`, folder `proofs/`; the Lean path of tauten |
| KER-N02 | A model with the writers' moves and the crash written out | `docs/world-charter.md:71-78` | TLA+ invariant | unknown for a shared runner; the RFC rules TLA+ out (`docs/rfcs/2026-12-31-kernel-splice-and-verification.md:191-193`) |
| KER-N03 | A property test of order independence over generated edit sets | `docs/world-charter.md:80-87` | property test | unknown |
| KER-N04 | The real pipe into tally, run on shared example files | `docs/world-charter.md:89-96`, `kerftools/kerf#17` | test that runs both programs | none |
| KER-N05 | Five differential tests against the parsers that others use | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:176-182`, `kerftools/kerf#8`, `kerftools/kerf#9`, `kerftools/kerf#10`, `kerftools/kerf#11` | the same file read by both, compared | unknown for a shared harness |
| KER-N06 | Seven fuzz targets | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:166-174`, `kerftools/kerf#12`, `kerftools/kerf#15` | cargo fuzz | unknown |
| KER-N07 | Four bounded checks | `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:160-163`, `kerftools/kerf#7` | Kani | unknown |
| KER-N08 | A file-system fake that cuts at each step, and proof that it behaves as the real one | `kerftools/kerf#16` | `explore_cuts` and a conformance suite | `explore_cuts` is named in tauten's model document; no shared library found |
| KER-N09 | A test that each record is valid under the printed schema | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:133`, `kerftools/kerf#14` | schema validation of all records | unknown |
| KER-N10 | A test that visits each of 27 codes | `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:81`, `kerftools/kerf#4` | `every_code` with fixtures | unknown |
| KER-N11 | Tests of the table checker itself | `kerftools/kerf#3` | planted bad tables that must be refused | unknown |
| KER-N12 | An architecture check with no exception list, and planted violations | `kerftools/kerf#2`, `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:153` | a script and planted cases | Tauten module and structure rules, in part |
| KER-N13 | Gates that run in fixed images | `AGENTS.md:31`, `kerftools/kerf#2` | container images by digest | `docker/` and `compose.yaml` in `tauten-dev/tauten` |
| KER-N14 | A release check: static binary, parts list, checksums, offline installer | `kerftools/kerf#18` | `release.py` | unknown |
| KER-N15 | A benchmark record | `kerftools/kerf#17`, `AGENTS.md:42` | `hyperfine` | unknown |
| KER-N16 | What to do after a batch that stopped half way | `docs/world-inventory.md:153`, `docs/world-inventory.md:204` | none named | none |
| KER-N17 | What may be said after a lost reply of an edit | `writfold-dev/tally#27` | none named | none |
| KER-N18 | A digest for a merge, as for each other edit | `docs/world-inventory.md:135` | none named | none |
| KER-N19 | Two insertions at the same place | `docs/world-inventory.md:136` | none named | none |
| KER-N20 | Separators such as a comma when a member is added or deleted | `docs/world-inventory.md:137` | none named | none |
| KER-N21 | A way to feed records of one reader into another | `docs/world-inventory.md:138` | none named | none |
| KER-N22 | Fields of the diff record and of the JSON diagnostics | `docs/world-inventory.md:149` | none named | `tauten::persisted` can lock them once they are given |
| KER-N23 | A schema for scan records | `docs/world-inventory.md:148` | the schema test, when built | none |
| KER-N24 | A help line for each refusal | `docs/world-inventory.md:181` | fixtures, when built | none |
| KER-N25 | A rule for line ends in the languages that have none | `docs/world-inventory.md:277` | none named | none |
| KER-N26 | Comments that tools obey | `docs/world-inventory.md:278` | none named | none |
| KER-N27 | What becomes of a temporary file left by a crash | `docs/world-inventory.md:282` | none named | none |
| KER-N28 | Hard links and the owner of a file after a write | `docs/world-inventory.md:283` | none named | none |
| KER-N29 | The remaining gap between the last check and the write | `docs/world-inventory.md:154` | a guarantee of this kind is wanted; charter objective O1 asks for a model of the writers | none |
| KER-N30 | Keep two copies of one proved kernel equal | `docs/world-inventory.md:286` | none named | none |
| KER-N31 | A check that the model and the RFC describe the same rule for `..` and for anchors | `docs/world-inventory.md:142`, `docs/world-inventory.md:337` | none named | none |
| KER-N32 | Each tool row in the table matches what the tool can do | `docs/world-inventory.md:338` | none named; flags are set by hand | none |
| KER-N33 | Example files shared across repositories | `docs/world-charter.md:89-96`, `writfold-dev/tally docs/family/seam-ledger.md:160` | tests on both sides read the same files | none |
| KER-N34 | Look at the landing page on a desktop and on a phone size | `kerftools/kerf#18` | visual check | `wsl-browser-check`, a workstation tool that the issue names |

## 4. Faults found that no existing check caught

There is no code, so there are no faults of a running product. These are faults in documents, tables and models. Security weaknesses are not described.

| ID | Fault | Issue | Check that would have caught it, according to the issue | Evidence |
|---|---|---|---|---|
| KER-F01 | Assertions of the Alloy model repeat lines of the mechanism that they test; a second review disputes one of them | none | not stated | `docs/world-inventory.md:336` |
| KER-F02 | The relational model was changed after an audit, and issues still describe the older one | `kerftools/kerf#12`, `kerftools/kerf#15`, `kerftools/kerf#16`, `kerftools/kerf#17` | not stated | `docs/world-inventory.md:335` |
| KER-F03 | The model refuses each `..`, and the RFC refuses only those that leave the root | none | not stated | `docs/world-inventory.md:142` |
| KER-F04 | The documents say that there are no lock protocols between processes, and the design has a file lock | none | not stated | `docs/world-inventory.md:143` |
| KER-F05 | The charter asks for a TLA+ model that an RFC rules out | none | not stated | `docs/world-charter.md:71-78`, `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:191-193` |
| KER-F06 | A merge has no digest, although the README calls each edit pinned by a digest | none | not stated | `docs/world-inventory.md:135` |
| KER-F07 | Merge gives two new keys the same place, and the kernel refuses two insertions at one place | none | not stated | `docs/world-inventory.md:136` |
| KER-F08 | Deleting one of two JSON members leaves a stray comma under the written rules | none | not stated | `docs/world-inventory.md:137` |
| KER-F09 | A listed task pipes one reader into another that has no such input | `kerftools/kerf#10` | a real run for each task | `docs/world-inventory.md:138` |
| KER-F10 | The claim that each record is valid under the printed schema has no schema for scan records | none | the schema test, when built | `docs/world-inventory.md:148` |
| KER-F11 | The table of tools marks tally as shipped; it has no code | none | not stated | `docs/world-inventory.md:338`, `docs/basis/tools.toml:135-141` |
| KER-F12 | A claim about another tool's loss of comments differs from that tool's own README | none | not stated | `docs/world-inventory.md:155` |
| KER-F13 | In three of the eleven ledger rows that involve kerf the provider contradicts the consumer: edits of programming languages, a scripting engine, and renewal of pins | none | shared example files (charter objective O3) | `writfold-dev/tally docs/family/seam-ledger.md:61-62`, `writfold-dev/tally docs/family/seam-ledger.md:71` |

## 5. Stated wishes about the tooling itself

Exact short quotes.

- The reasons for the objectives are "Not given to the writer of a check" (`docs/world-charter.md:100`). The writer of a check is not shown what it is meant to confirm.
- New proofs are added "only" if a real rule emerges after the readers pass their differential tests (`docs/rfcs/2026-12-31-kernel-splice-and-verification.md:20`). The number of theorems is not a goal.
- "never padded with vacuous arithmetic lemmas" (`docs/rfcs/2026-12-31-model-and-completeness-basis.md:92`).
- "Never widen an `effects` budget or `external_deps` allowlist to silence a violation" (`AGENTS.md:30`). An agent is not to get a green result by weakening the check.
- The checker of the task table must itself refuse planted bad tables (`kerftools/kerf#3`).
- The task table is to be external to the tool and to include competitors, so that it can fail for kerf too (`docs/rfcs/2026-12-31-model-and-completeness-basis.md:152-157`). The inventory notes that tasks, tools and the counting script have one author (`docs/world-inventory.md:339`).
- Proofs taken over from another repository must keep their meaning there: the source is not to be changed (`kerftools/kerf#5`).
- The same crash points explored on the fake are to be checked on the real file system (`kerftools/kerf#16`).
- "timeouts are never a substitute" for a bound on the work (`AGENTS.md:26`).
- Reasons are given for methods that are not used: RFC 2 explains why there is no TLA+ and no Loom (`docs/rfcs/2026-12-31-kernel-splice-and-verification.md:191-193`).
- "No agent may mark an RFC `Accepted` unilaterally" (`docs/rfcs/README.md:7`).

## 6. Seams

The shared record of the seams is `docs/family/seam-ledger.md` in `writfold-dev/tally`. Eleven of its 38 rows involve kerf: five as the provider to haft, six as the consumer of tally.

**What checks each seam today: nothing mechanical, for every row below.** There are no shared example files and no test that crosses repositories. The ledger is kept by hand. Charter objective O3 plans a run of the real pipe on shared files, and issue `kerftools/kerf#17` plans end to end tests with examples for tally.

### Between kerf and tally

| Seam | State in the ledger | What is unsettled | Check today | Planned check | Evidence |
|---|---|---|---|---|---|
| `kerf scan` into `tally ingest --citations` | tally is silent | tally has no such flag; it stores raw bytes | none | `kerftools/kerf#17`, objective O3 | `writfold-dev/tally docs/family/seam-ledger.md:69`, `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:163` |
| Citation marks in any Markdown file | tally is silent | tally reads such marks only in its own records; no pin type covers them | none | none named | `writfold-dev/tally docs/family/seam-ledger.md:70` |
| `kerf diff --classify` into a renewal of pins | tally contradicts | tally calls any changed slice stale; the command does not exist | none | none named | `writfold-dev/tally docs/family/seam-ledger.md:71`, `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:166`, `docs/world-inventory.md:170` |
| Location and JSONL records read by tally | tally is silent | no verb of tally reads the location list | none | none named | `writfold-dev/tally docs/family/seam-ledger.md:72` |
| Kerf as a command in a tally gate | agrees | exit 1 (finding) and exit 2 (refusal) are one value for tally, so a control on which kerf refuses looks like one that works | none | none named | `writfold-dev/tally docs/family/seam-ledger.md:73`, `writfold-dev/tally docs/family/seam-ledger.md:76` |
| Tally as a program that exists | assumed shipped | tally has no code | none | none | `writfold-dev/tally docs/family/seam-ledger.md:74` |
| Base folder for a comparison of folders | owned by nobody | kerf cannot start `git`, and tally has no export | none | none named | `writfold-dev/tally docs/family/seam-ledger.md:162` |
| Search for citation marks | claimed by both | two parsers for one mark | none | none named | `writfold-dev/tally docs/family/seam-ledger.md:175` |
| What counts as a change that matters | claimed by both | the two products answer differently | none | none named | `writfold-dev/tally docs/family/seam-ledger.md:176` |

Tally uses nothing of kerf (`writfold-dev/tally docs/family/seam-ledger.md:93`).

### Between kerf and haft

| Seam | State in the ledger | What is unsettled | Check today | Evidence |
|---|---|---|---|---|
| Edit requests in, patch out | agrees | names differ; kerf needs a digest and a range from an earlier reading, and haft's path has no such step | none | `writfold-dev/tally docs/family/seam-ledger.md:59`, `docs/world-inventory.md:176` |
| Many files in one batch | agrees | commit is file by file; haft states nothing for a batch that stops half way | none | `writfold-dev/tally docs/family/seam-ledger.md:60` |
| Edits of programming languages | contradicts | kerf edits TOML, JSON, YAML, shell and Markdown only | none | `writfold-dev/tally docs/family/seam-ledger.md:61` |
| A scripting engine | contradicts | kerf forbids a query language and starts no programs | none | `writfold-dev/tally docs/family/seam-ledger.md:62` |
| Kerf as a program that exists | assumed shipped | kerf has no code | none | `writfold-dev/tally docs/family/seam-ledger.md:63` |
| Two ways to write a file safely: haft's patch and kerf's commit | claimed by both | different checks and no common lock | none | `writfold-dev/tally docs/family/seam-ledger.md:173` |
| What may be said after a lost reply | no ledger row | open question | none | `writfold-dev/tally#27` |

Kerf uses nothing of haft (`writfold-dev/tally docs/family/seam-ledger.md:94`).

### With other programs

| Seam | State | Check today | Evidence |
|---|---|---|---|
| Strop sends a byte range and takes back a changed range | strop marks it as shipped; kerf has no such filter in its eight commands | none | `writfold-dev/tally docs/family/seam-ledger.md:242`, `docs/world-inventory.md:177` |
| Locations to collet's viewer and picker | the seven fields match, by reading | none | `docs/world-inventory.md:166-167` |
| Patches to collet's viewer | not looked at by the product's inventory | none | `docs/world-inventory.md:173` |
| The kernel taken over from splicery | two copies, no rule for keeping them equal | none | `docs/world-inventory.md:286`, `kerftools/kerf#5` |
| Parsers of other tools, which the readers must agree with | host assumption H5 | none; differential tests planned | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:52-56`, `docs/rfcs/2026-12-31-kernel-splice-and-verification.md:176-182` |
| The file system: atomic rename, locks, native Linux file systems only | host assumptions | none | `docs/rfcs/2026-12-31-model-and-completeness-basis.md:52-56`, `docs/rfcs/2026-12-31-cli-collet-interop-and-splice-port.md:150` |

Error numbers `E0301` and `E0302` mean different things in haft and in kerf, and only kerf defines exit codes (`writfold-dev/tally docs/family/seam-ledger.md:224-225`).

## 7. What the front end changes

Kerf has no interactive interface, by rule (`AGENTS.md:20`). What a person sees is text output and diagnostics with a help line. The promises are in KER-G35, KER-G36, KER-G37, KER-G38, KER-G39, KER-G40. Nothing checks them today. A landing page is planned, with a look at it on a desktop and on a phone size (`kerftools/kerf#18`).

## 8. Machinery list

| Machinery | Path | Lines | Guarantee IDs served | Runs when |
|---|---|---|---|---|
| Alloy base model, 3 checks that must find nothing and 2 runs that must succeed | `models/relational/KerfSpliceContext.als:366-471` | 481 | KER-G15, KER-G16, KER-G24, KER-G33 | by hand; no script or gate runs it |
| Alloy mutants M01 to M16, one changed line each | `models/relational/mutants/` | 7,272 | KER-G47 | by hand; no script or gate runs them |
| Search over the tables of tasks and tools | `scripts/check_basis.py` | 169 | KER-G48, KER-G49, KER-G50 | by hand |
| Tables the search reads | `docs/basis/tasks.toml`, `docs/basis/tools.toml` | 302 and 876 | KER-G48, KER-G49, KER-G50 | read by the script |
| Wiki sync with a link check. The script also pushes | `scripts/sync_wiki.sh` | 76 | KER-G57 | by hand |
| Seam ledger | `docs/family/seam-ledger.md` in `writfold-dev/tally` | 341 | none directly | by hand, in pull requests |

## 9. Unknown

- Whether the Alloy model and its 16 mutants give the results that the documents state. No solver was run for this inventory. Running the referee on the pinned commit would settle it.
- Whether one assertion only restates the mechanism. Two reviews disagree (`docs/world-inventory.md:336`). A change of the mechanism line that leaves the assertion true or false would settle it.
- Whether `check_basis.py` passes at the pinned commit. It was not run, by the rules of this inventory. Running it would settle it.
- Whether the 25 proofs still hold after the kernel is taken over. They were not run here. A proof run in kerf would settle it.
- Whether TLA+ will be used. The charter and an RFC disagree. An answer by the owner would settle it.
- Who accepted the four RFCs. Only the text says so (`README.md:2`). A record by the owner would settle it.
- How the five readers compare with the parsers that others use. Nothing was measured. The differential tests would settle it.
- Which state the ledger rows have at the present commits. Reading the ledger again would settle it.
