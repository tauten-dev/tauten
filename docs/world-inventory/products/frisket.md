# Frisket: guarantees, needs and machinery

Read at `tympan-dev/frisket` commit `311d7ef292a65ead6f0fd738165fbad9da50bec5` on 2027-01-01. Paths are relative to that repository. This records facts; it chooses nothing.

No build, test, solver or gate was run for this page. A row that names a test says that the test exists and that a script runs it, not that it passed.

## 1. What it is

- **Kind.** A typesetter for documents and slide decks. It reads a strict form of Markdown with typed blocks and writes PDF, DOCX, PPTX, HTML, Typst text, and patches for Google Docs and Google Slides. Typst is to be removed (tympan-dev/frisket#69).
- **Front ends.** A command line (`guide`, `check`, `fix`, `fmt`, `render`, `reconcile`, `apps-script`, `mcp`), an MCP server over standard input and output, two sidebars for Google Docs and Slides written in Apps Script, and an HTML page with copy buttons. The page and the slide are the surface a person sees.
- **Platforms.** Linux x86_64, as a static binary. The sidebars run at Google.
- **Live and released.** Released; the latest release read is v1.3.1 (`gh release list`).
- **Languages and sizes** (from `wc` and `grep` over an export of the commit): 14 crates; 136 Rust files with 28,547 lines, of which 1,065 are the kernel; 97 `#[test]`; 986 lines of hand-written Lean and 1,321 of translated Lean, with 42 `theorem` lines; 345 lines of TLA+ in 3 models; 372 lines of Alloy in 3 models; 1,222 lines of Apps Script and 568 of its mock harness.
- **Gate.** `scripts/gate`, 28 lines, run by hand. No build server was found. It reads the records of the proofs and models and does not run Lean, Alloy or TLC.
- **Flow.** No decision brief, inventory or world charter was found in the repository. Ten RFCs are in `docs/rfcs/`.

"By hand before landing" below means that no machine starts the gate.

## 2. Guarantees

| ID | Guarantee | Kind | Stated where | Machinery today | Owner of machinery | Who runs it, when | What a failure looks like | Evidence |
|---|---|---|---|---|---|---|---|---|
| FRI-G01 | Points and millimetres convert to sub-units exactly, and saturate outside the range. | arithmetic exactness | `docs/spec/kernel.md:19` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | A page of another size | `docs/spec/kernel.md:19`; `proofs/claims.json` |
| FRI-G02 | Scene units, twips and EMU convert exactly. | arithmetic exactness | `docs/spec/kernel.md:20` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail; the record says the compiler does not ask these functions | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | A rounding step between outputs | `docs/spec/kernel.md:20`; `proofs/claims.json` |
| FRI-G03 | Heading levels run from 1 to 3 and go at most one deeper at a time. | document structure | `docs/spec/kernel.md:22` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | R001 is missed | `docs/spec/kernel.md:22`; `proofs/claims.json` |
| FRI-G04 | A figure grid holds figures alone, and a table cell holds no heading. | document structure | `docs/spec/kernel.md:23` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | A directive stands where it cannot be drawn | `docs/spec/kernel.md:23`; `proofs/claims.json` |
| FRI-G05 | Each block of a document lies inside the page margins. | layout soundness | `docs/spec/kernel.md:25` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | L001 is missed, and a block is cut off | `docs/spec/kernel.md:25`; `proofs/claims.json` |
| FRI-G06 | Each block of a page ends above the next. | layout soundness | `docs/spec/kernel.md:26` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | L002 is missed, and blocks overlap | `docs/spec/kernel.md:26`; `proofs/claims.json` |
| FRI-G07 | A heading stays on the page of what it introduces. | layout soundness | `docs/spec/kernel.md:27` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail; page fixtures | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168), `crates/frisket-engine/tests/pagination.rs` (152) | the full run by hand; `scripts/gate` checks only that the record is fresh | L004 is missed | `docs/spec/kernel.md:27`; `proofs/claims.json` |
| FRI-G08 | A paragraph split over pages keeps two lines on each side. | layout soundness | `docs/spec/kernel.md:28` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail; page fixtures, one of which looks for a predicate overridden by a constant | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168), `crates/frisket-engine/tests/pagination.rs` (152) | the full run by hand; `scripts/gate` checks only that the record is fresh | A single line at the top of a page | `docs/spec/kernel.md:28`; `proofs/claims.json` |
| FRI-G09 | A line of body text or code is no wider than its measure. | layout soundness | `docs/spec/kernel.md:29` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail; the record says callouts, table cells and slide text are not covered | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | Words run into the margin | `docs/spec/kernel.md:29`; `proofs/claims.json` |
| FRI-G10 | A raster figure has enough resolution, is not enlarged and keeps its shape. | legibility and contrast | `docs/spec/kernel.md:30` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | F002 or F003 is missed | `docs/spec/kernel.md:30`; `proofs/claims.json` |
| FRI-G11 | The cells of a figure grid and their gutters fit the measure. | layout soundness | `docs/spec/kernel.md:32` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | A grid wider than the page | `docs/spec/kernel.md:32`; `proofs/claims.json` |
| FRI-G12 | A figure is placed at the exact size of its scene units. | exact units | `docs/spec/kernel.md:31` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail; the record says the compiler does not ask this function | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | A figure is scaled in silence | `docs/spec/kernel.md:31`; `proofs/claims.json` |
| FRI-G13 | Text, tables and cards of a slide fit their slot. | layout soundness | `docs/spec/kernel.md:34` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | L010 is missed, and text runs off the slide | `docs/spec/kernel.md:34`; `proofs/claims.json` |
| FRI-G14 | Two elements of a slide are a gutter apart. | layout soundness | `docs/spec/kernel.md:35` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | L011 is missed | `docs/spec/kernel.md:35`; `proofs/claims.json` |
| FRI-G15 | Type on a slide reaches the floor for its role. | legibility and contrast | `docs/spec/kernel.md:36` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | L012 is missed | `docs/spec/kernel.md:36`; `proofs/claims.json` |
| FRI-G16 | Spare height on a slide is split two fifths above and three fifths below. | drawing quality | `docs/spec/kernel.md:37` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail; the record says the answer of one of the two functions is ignored | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | Text sits too low | `docs/spec/kernel.md:37`; `proofs/claims.json` |
| FRI-G17 | A patch never deletes a protected line break. | protocol safety | `docs/spec/kernel.md:38` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | C003 is missed, and a table is joined to text | `docs/spec/kernel.md:38`; `proofs/claims.json` |
| FRI-G18 | A patch never deletes all the text that an open comment is tied to. | protocol safety | `docs/spec/kernel.md:39` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail; a test on snapshots, and an Alloy model | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168), `crates/frisket-engine/tests/sync_and_academic.rs` (609), `spec/AnchorAlignment.als` (142) | the full run by hand; `scripts/gate` checks only that the record is fresh | C001 is missed, and a comment is lost | `docs/spec/kernel.md:39`; `proofs/claims.json` |
| FRI-G19 | The length of a patched text is the old length, less what was deleted, plus what was put in. | arithmetic exactness | `docs/spec/kernel.md:40` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | C004 is missed | `docs/spec/kernel.md:40`; `proofs/claims.json` |
| FRI-G20 | Changes of a patch are in order and lie apart, and styles lie inside what was put in. | protocol safety | `docs/spec/kernel.md:41` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | Later changes land in the wrong place | `docs/spec/kernel.md:41`; `proofs/claims.json` |
| FRI-G21 | Image slots, cell indices and upload pieces are in range. | protocol safety | `docs/spec/kernel.md:42` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | An image lands in another paragraph | `docs/spec/kernel.md:42`; `proofs/claims.json` |
| FRI-G22 | A slide object is changed or deleted only when its five flags allow it. | protocol safety | `docs/spec/kernel.md:43` | A Lean theorem about one function over a few integers, translated by Charon and Aeneas, with one mutant that must fail | tauten; other tool; own code `proofs/Proofs` (628), `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | A commented object is deleted | `docs/spec/kernel.md:43`; `proofs/claims.json` |
| FRI-G23 | Columns of a table fit, source spans are in order, and the headings of a whole document are valid. | layout soundness | `docs/spec/kernel.md:45-46` | Kernel functions without a theorem; unit tests. The last is not asked by the compiler | own code `crates/frisket-kernel/src/lib.rs` (327) | every run of the product; its tests in `scripts/gate` | L003 or S099 | `docs/spec/kernel.md:45-46`; `crates/frisket-kernel/src/lib.rs:177` |
| FRI-G24 | The source format is a strict grammar; raw HTML, tabs and unknown keys are refused with a place. | nothing accepted and ignored | `AGENTS.md:18-20` | A hand-written parser and tests; the grammar file is not run by any test found | own code `crates/frisket-source/src/fmt.rs` (449), `crates/frisket-engine/tests/attributes.rs` (313) | `scripts/gate`, by hand before landing | A typing error is printed as text | `crates/frisket-source/src/fmt.rs:423`; `crates/frisket-engine/tests/attributes.rs:124` |
| FRI-G25 | Every attribute in every place has an effect or is refused. | nothing accepted and ignored | `CHANGELOG.md:27` | A test through every attribute in every place | own code `crates/frisket-engine/tests/attributes.rs` (313) | `scripts/gate`, by hand before landing | An attribute that does nothing | `crates/frisket-engine/tests/attributes.rs:73` |
| FRI-G26 | Every error has a file, line and column. | diagnostic contract | `CHANGELOG.md:30` | Tests of the library and of the text report | own code `crates/frisket-engine/tests/attributes.rs` (313), `crates/frisket/tests/cli_v2.rs` (186) | `scripts/gate`, by hand before landing | An error without a place | `crates/frisket-engine/tests/attributes.rs:143`; `crates/frisket/tests/cli_v2.rs:169` |
| FRI-G27 | What cannot be set is refused and not printed as source text. | nothing accepted and ignored | `CHANGELOG.md:22` | A fixture for each construct | own code `crates/frisket-engine/tests/constructs.rs` (164) | `scripts/gate`, by hand before landing | Source signs on the page | `crates/frisket-engine/tests/constructs.rs:138`; open gaps: tympan-dev/frisket#75, #83, #87 |
| FRI-G28 | No block is left out, and no slide is blank. | nothing accepted and ignored | `CHANGELOG.md:39` | Fixtures | own code `crates/frisket-engine/tests/attributes.rs` (313) | `scripts/gate`, by hand before landing | L013 is missed | `crates/frisket-engine/tests/attributes.rs:265` |
| FRI-G29 | Formatting keeps the meaning of a document, and formatting twice equals once. | idempotence | `docs/rfcs/2026-12-29-source-grammar-and-sema.md:39-40` | A unit test and a second run over every example of the guide | own code `crates/frisket-source/src/fmt.rs` (449), `crates/frisket-engine/tests/manual.rs` (278) | `scripts/gate`, by hand before landing | A file that changes on each run | `crates/frisket-source/src/fmt.rs:377`; `crates/frisket-engine/tests/manual.rs:90` |
| FRI-G30 | The same document gives the same bytes. | determinism of output | `AGENTS.md:16` | Each example and gallery document is rendered twice in one process and compared | own code `crates/frisket-engine/tests/manual.rs` (278), `crates/frisket-engine/tests/gallery.rs` (138), `crates/frisket-engine/tests/decks.rs` (75) | `scripts/gate`, by hand before landing | Two files that differ | `crates/frisket-engine/tests/gallery.rs:25`; `crates/frisket-engine/tests/decks.rs:10` |
| FRI-G31 | glibc and musl builds give the same bytes. | determinism of output | `AGENTS.md:16-17` | A lint that bans standard float functions; no comparison of two builds was found | other tool | `scripts/gate`, by hand before landing | Two builds that differ | `clippy.toml`; `scripts/gate:11` |
| FRI-G32 | A document that is refused is written in no format. | write safety | `docs/rfcs/2026-12-29-diagnostics-cli-and-guide.md:35-36` | Tests over formats | own code `crates/frisket/tests/chart_data.rs` (95), `crates/frisket-engine/tests/tympan_embed.rs` (95) | `scripts/gate`, by hand before landing | A file beside an error | `crates/frisket/tests/chart_data.rs:40`; `crates/frisket-engine/tests/tympan_embed.rs:80` |
| FRI-G33 | A replaced output file keeps its permissions, and files go through a capability. | write safety | `AGENTS.md:32` | A test of the binary; tauten capability | own code `crates/frisket/tests/cli_v2.rs` (186); tauten | `scripts/gate`, by hand before landing | Changed permissions | `crates/frisket/tests/cli_v2.rs:141` |
| FRI-G34 | Every mark of a Tympan figure is on the PDF page, with its dashes, bends and gaps. | picture matches its source | `crates/frisket-engine/tests/tympan_picture.rs:52` | Readers of its own for the PDF and for the SVG, compared over the gallery | own code `crates/frisket-engine/tests/tympan_picture.rs` (104), `crates/frisket-engine/tests/common` (737) | `scripts/gate`, by hand before landing | A dash that carries meaning is lost | `crates/frisket-engine/tests/tympan_picture.rs:52`; `crates/frisket-engine/tests/tympan_picture.rs:78` |
| FRI-G35 | Words in a figure are text in the PDF. | accessibility | `crates/frisket-engine/tests/tympan_picture.rs:94` | A test on the PDF | own code `crates/frisket-engine/tests/tympan_picture.rs` (104) | `scripts/gate`, by hand before landing | Words that cannot be searched | `crates/frisket-engine/tests/tympan_picture.rs:94` |
| FRI-G36 | Words are drawn at the width that was measured. | picture matches what was checked | `docs/spec/kernel.md:65-70` | A reader of the PDF adds up glyph advances for prose, tables and slides; glyph ink is not compared | own code `crates/frisket-engine/tests/measured_width.rs` (137), `crates/frisket-engine/tests/common` (737) | `scripts/gate`, by hand before landing | A formula printed over the next word | `crates/frisket-engine/tests/measured_width.rs:76` |
| FRI-G37 | Type in a placed figure is large enough on a page and on a slide. | legibility and contrast | `docs/spec/kernel.md:67-69` | F006, decided by a function proved in tympan; fixtures | own code `crates/frisket-engine/tests/figure_size.rs` (115); tauten; other tool | every run of the product; its tests in `scripts/gate` | F006, with the width that passes | `crates/frisket-engine/tests/figure_size.rs:81` |
| FRI-G38 | A figure or data file that is missing or broken stops the document at its place. | nothing accepted and ignored | `crates/frisket-engine/tests/missing_figure.rs:25` | Fixtures | own code `crates/frisket-engine/tests/missing_figure.rs` (50), `crates/frisket-engine/tests/chart_data.rs` (69) | `scripts/gate`, by hand before landing | An empty box in the page | `crates/frisket-engine/tests/missing_figure.rs:25`; `crates/frisket-engine/tests/chart_data.rs:54` |
| FRI-G39 | A built-in kit names fonts that exist and colours with enough contrast. | legibility and contrast | `docs/rfcs/2026-12-29-editorial-kits-and-assets.md:54-55` | A unit test over the kits; K002 in each run | own code `crates/frisket-kit/src/lib.rs` (467) | every run of the product; its tests in `scripts/gate` | K001 or K002 | `crates/frisket-kit/src/lib.rs:446` |
| FRI-G40 | A light screenshot gets a hairline frame, and a picture of low resolution is refused. | drawing quality | `docs/rfcs/2026-12-29-editorial-kits-and-assets.md:41-43` | A test with pictures | own code `crates/frisket-engine/tests/gallery.rs` (138) | `scripts/gate`, by hand before landing | A picture without an edge | `crates/frisket-engine/tests/gallery.rs:87` |
| FRI-G41 | Nested lists keep their levels in PDF, HTML, DOCX and PPTX. | output parity | `crates/frisket-engine/tests/nested_lists.rs:70` | A test for each output | own code `crates/frisket-engine/tests/nested_lists.rs` (145) | `scripts/gate`, by hand before landing | A second level printed as a paragraph | `crates/frisket-engine/tests/nested_lists.rs:92`; `crates/frisket-engine/tests/nested_lists.rs:116` |
| FRI-G42 | Headings do not end in a single word; quotes, dashes and ties are set. | drawing quality | `docs/rfcs/2026-12-29-slides-grid-and-deck-kernel.md:45` | Unit tests | own code `crates/frisket-layout/src/balanced.rs` (209), `crates/frisket-layout/src/microtype.rs` (124) | `scripts/gate`, by hand before landing | A last line of one word | `crates/frisket-layout/src/balanced.rs:185` |
| FRI-G43 | A slide with too many words, uneven cards or a lopsided picture is warned of. | reading quality | `docs/rfcs/2026-12-29-slides-grid-and-deck-kernel.md:50-51` | W020 to W022; a test of W020 was found | own code `crates/frisket-engine/tests/decks.rs` (75) | every run of the product; its tests in `scripts/gate` | W020, W021 or W022 | `crates/frisket-engine/tests/decks.rs:48` |
| FRI-G44 | Peer cards of a slide grow to one size without falling under their least size. | design invariant | `bounded.toml:35` | An Alloy model of the design with two mutants | other tool; own code `spec/SlideGridAlgebra.als` (75) | the full run by hand; `scripts/gate` checks only that the record is fresh | Uneven cards | `bounded.toml:37` |
| FRI-G45 | Every valid document lowers to a structure that Google Docs accepts. | design invariant | `docs/rfcs/2026-12-29-source-grammar-and-sema.md:55-57` | An Alloy model with four mutants | other tool; own code `spec/DocLowering.als` (155) | the full run by hand; `scripts/gate` checks only that the record is fresh | Two tables with nothing between them | `bounded.toml:26` |
| FRI-G46 | An agent's update never overwrites a person's edit in silence. | protocol safety | `docs/rfcs/2026-12-29-patch-algebra-and-gdocs-sync.md:47-48` | A TLA+ model with four mutants; the script is tested on a mock for a stale revision | other tool; own code `spec/LiveDocSync.tla` (154), `scripts/apps-script/test-v8.mjs` (568) | the full run by hand; `scripts/gate` checks only that the record is fresh | A person's text is lost | `bounded.toml:64`; `scripts/apps-script/test-v8.mjs:275` |
| FRI-G47 | An update that fails its first check changes nothing at all. | protocol safety | `bounded.toml:67` | TLA+ model; mock harness | other tool; own code `spec/LiveDocSync.tla` (154), `spec/LiveSlideSync.tla` (97), `scripts/apps-script/test-v8.mjs` (568) | the full run by hand; `scripts/gate` checks only that the record is fresh | Half an update | `scripts/apps-script/test-v8.mjs:506` |
| FRI-G48 | A retry after a crash does not put an image in twice. | protocol safety | `docs/rfcs/2026-12-30-apps-script-v2-and-rich-live-sync.md:203-207` | TLA+ model; mock harness | other tool; own code `spec/LiveDocSync.tla` (154), `scripts/apps-script/test-v8.mjs` (568) | the full run by hand; `scripts/gate` checks only that the record is fresh | Two copies of a picture | `bounded.toml:68`; `scripts/apps-script/test-v8.mjs:364` |
| FRI-G49 | A patch for one tab never touches another, and an image never lands on a table or at a clamped place. | protocol safety | `docs/rfcs/2026-12-30-apps-script-v2-and-rich-live-sync.md:270-274` | An Alloy model; mock harness | other tool; own code `spec/AnchorAlignment.als` (142), `scripts/apps-script/test-v8.mjs` (568) | the full run by hand; `scripts/gate` checks only that the record is fresh | Another tab is changed | `bounded.toml:45`; `scripts/apps-script/test-v8.mjs:276` |
| FRI-G50 | An update of slides keeps object identities and comments. | protocol safety | `docs/rfcs/2026-12-29-pptx-and-gslides-sync.md:39-47` | TLA+ model; a test on snapshots | other tool; own code `spec/LiveSlideSync.tla` (97), `crates/frisket-engine/tests/sync_and_academic.rs` (609) | the full run by hand; `scripts/gate` checks only that the record is fresh | A commented picture is replaced by a new object | `bounded.toml:105`; `crates/frisket-engine/tests/sync_and_academic.rs:80` |
| FRI-G51 | Every synchronisation ends, either done or stopped. | termination | `bounded.toml:71` | TLA+ models | other tool; own code `spec/LiveDocSync.tla` (154), `spec/LiveSlideSync.tla` (97) | the full run by hand; `scripts/gate` checks only that the record is fresh | A session that hangs | `bounded.toml:71` |
| FRI-G52 | An edit that cannot be put in a patch is reported and not skipped. | nothing accepted and ignored | `crates/frisket-engine/tests/live_cells.rs:98` | A fixture | own code `crates/frisket-engine/tests/live_cells.rs` (112) | `scripts/gate`, by hand before landing | A change missing from the patch | `crates/frisket-engine/tests/live_cells.rs:98` |
| FRI-G53 | The repair loop ends, keeps its budget and never makes a document worse. | repair correctness | `bounded.toml:82` | A TLA+ model; tests of some fixes | other tool; own code `spec/DocFixLoop.tla` (94), `crates/frisket-engine/tests/guide.rs` (148) | the full run by hand; `scripts/gate` checks only that the record is fresh | More findings after than before | `bounded.toml:88`; `crates/frisket-engine/tests/guide.rs:72` |
| FRI-G54 | A DOCX file is the same each time, names its font on every run and uses exact EMU. | output format conformance | `README.md:23` | A test on the file; no schema check or office program was found | own code `crates/frisket-engine/tests/gdocs_clipboard.rs` (350) | `scripts/gate`, by hand before landing | A default font in Word | `crates/frisket-engine/tests/gdocs_clipboard.rs:195` |
| FRI-G55 | A PPTX file opens in Google Slides with its tables. | output format conformance | `docs/rfcs/2026-12-29-pptx-and-gslides-sync.md:22-25` | A unit test on the XML of a table frame | own code `crates/frisket-export-pptx/src/shapes.rs` (493) | `scripts/gate`, by hand before landing | The import fails | `crates/frisket-export-pptx/src/shapes.rs:447` |
| FRI-G56 | An HTML file carries the fonts of its kit. | output parity | `crates/frisket-engine/tests/html_fonts.rs:127` | A test on the file | own code `crates/frisket-engine/tests/html_fonts.rs` (157) | `scripts/gate`, by hand before landing | Lines break where nobody checked | `crates/frisket-engine/tests/html_fonts.rs:127` |
| FRI-G57 | Clipboard HTML keeps its look when it is pasted into Google Docs. | output parity | `docs/rfcs/2026-12-29-pdf-and-html-workbench.md:33-38` | Tests on the HTML; pasting is not tested | own code `crates/frisket-engine/tests/gdocs_clipboard.rs` (350) | `scripts/gate`, by hand before landing | Lost styles after a paste | `crates/frisket-engine/tests/gdocs_clipboard.rs:18` |
| FRI-G58 | Serialised types change only with a recorded lock. | machine-readable contract | `AGENTS.md:33` | TAU-P001 and TAU-P002 | tauten | `scripts/gate`, by hand before landing | The lock differs | `tauten-persisted.lock`; `scripts/gate:14` |
| FRI-G59 | The MCP server answers its tools in the stated form. | machine-readable contract | `README.md:87` | A scripted session; data files over MCP | own code `crates/frisket/src/mcp.rs` (474), `crates/frisket/tests/chart_data.rs` (95) | `scripts/gate`, by hand before landing | A wrong reply | `crates/frisket/src/mcp.rs:374` |
| FRI-G60 | Every example of the manuals runs, and the manuals use every block, attribute and key. | documentation truth | `crates/frisket-engine/tests/manual.rs:204` | Tests that run the manuals | own code `crates/frisket-engine/tests/manual.rs` (278) | `scripts/gate`, by hand before landing | An example that is refused | `crates/frisket-engine/tests/manual.rs:204` |
| FRI-G61 | The library crates use no files, clock, environment or network. | effect boundary | `AGENTS.md:7-8` | Effects lock; network crates denied by name | tauten; other tool | `scripts/gate`, by hand before landing | A tauten finding | `tauten-effects.lock`; `deny.toml:25` |
| FRI-G62 | Stage crates never depend on each other, and outside crates are listed. | architecture boundary | `AGENTS.md:13-15` | Component table; TAU-M004 | tauten | `scripts/gate`, by hand before landing | A tauten finding | `tauten.v2.toml:8` |
| FRI-G63 | Library code does not panic, and stays under size budgets. | code discipline | `README.md:62` | Structure rules | tauten | `scripts/gate`, by hand before landing | A tauten finding | `tauten.v2.toml:165` |
| FRI-G64 | The kernel uses integers only, has no dependencies and no casts. | code discipline | `AGENTS.md:9-12` | Lints and the translation | other tool; tauten | the full run by hand; `scripts/gate` checks only that the record is fresh | The translation fails | `AGENTS.md:9-12` |
| FRI-G65 | The translated Lean is that of the present Rust, and no theorem rests on another axiom. | proof integrity | `docs/spec/kernel.md:10-11` | Drift test, axiom audit and a record of 21 inputs | own code `proofs/gate.sh` (67), `proofs/extract.sh` (97), `proofs/record.py` (176), `proofs/Audit.lean` (182); tauten | the full run by hand; `scripts/gate` checks only that the record is fresh | A stale record | `scripts/gate:17`; `proofs/claims.json` |
| FRI-G66 | A claim counts only if its theorem fails when the function is changed. | proof integrity | `docs/rfcs/2026-12-30-apps-script-v2-and-rich-live-sync.md:261-263` | 38 claims with 38 changes in the record; the RFC asks for two for each claim | tauten; own code `proofs/Calibrate.lean` (168) | the full run by hand; `scripts/gate` checks only that the record is fresh | A change that no theorem notices | `proofs/claims.json` |
| FRI-G67 | A bounded model counts only with a pass, a probe and two mutants. | proof integrity | `docs/spec/kernel.md:53-55` | A runner and a record, a copy of tympan's | own code `scripts/bounded` (718) | the full run by hand; `scripts/gate` checks only that the record is fresh | A model with nothing behind it | `scripts/gate:19-20` |
| FRI-G68 | Documents say of each property whether it is proved, modelled, tested or none of these. | documentation truth | `README.md:11` | A page kept by hand | none | nobody | A claim beyond its theorem | `docs/spec/kernel.md:8-77`; tympan-dev/frisket#47 |
| FRI-G69 | Version and claim counts on the website are those of the release. | documentation truth | tympan-dev/frisket#35 | A check in the build of the website | own code | the build of the website; nothing in this repository runs it | Stale counts on the page | tympan-dev/frisket#35; `website/build.py`, line 413, in `tympan-dev/tympan-dev.github.io` |
| FRI-G70 | Dependencies have allowed licences and no known advisory. | supply chain and licence | `deny.toml` | `cargo deny`, offline | other tool | `scripts/gate`, by hand before landing | A denied crate | `scripts/gate:9` |
| FRI-G71 | The installer writes one file, and only after the digest matches. | build and release integrity | `scripts/install-frisket.sh:7` | A SHA-256 check in the installer; no test of it runs in the gate | own code `scripts/install-frisket.sh` (118) | nobody | A wrong archive is installed | `scripts/install-frisket.sh:93`; `scripts/gate:9-27` |
| FRI-G72 | Every RFC has complete front matter and is in the index. | process rule | `GOVERNANCE.md` | A script with a self-test | own code `scripts/rfc_frontmatter.py` (97) | `scripts/gate`, by hand before landing | A missing field | `scripts/gate:22-23` |
| FRI-G73 | The gate passes before a push. | process rule | `AGENTS.md:21-22` | Convention; no hook or build server was found | none | nobody | A broken main | `AGENTS.md:21-22`; `.github/` holds only `labels.yml` |
| FRI-G74 | Frisket never edits tympan; a change there is an issue there. | process rule | `AGENTS.md:23-24` | Convention | none | nobody | An edit across repositories | `AGENTS.md:23-24` |

## 3. Needs without machinery

| ID | Need | Asked for where | Check that would catch it, according to the source | Known machinery in this workspace that addresses it |
|---|---|---|---|---|
| FRI-N01 | No line of a finished page runs over its measure, and no ink leaves its box. | `docs/spec/kernel.md:74-75`; `docs/rfcs/2026-12-29-pdf-and-html-workbench.md:29-31` | A comparison of glyph ink with the measured advance; the PDF RFC promises a pixel audit at four times the size | tympan's `tests/audit/tests/pixels.rs` does this for figures |
| FRI-N02 | A rendered page looks right. | `docs/spec/kernel.md:76` | The source says that no test rasterises a PDF and compares pixels | tympan's pixel audit, for figures |
| FRI-N03 | Replaying a patch in Google Docs or Slides gives the intended document. | `docs/spec/kernel.md:77`; `docs/rfcs/2026-12-29-patch-algebra-and-gdocs-sync.md:33-34` | The RFC wants this proved (`patch_replay_exact`); the record says it is neither proved nor tested | a mock harness only |
| FRI-N04 | Pages and slides are checked as scenes by the proved kernel of tympan. | tympan-dev/frisket#56 | The theorems of tympan's kernel, over a page handed over as a scene | `tympan-kernel` |
| FRI-N05 | It is stated for each output which properties hold, and a test checks those. | tympan-dev/frisket#59 | A table of outputs and properties with a test for each | none |
| FRI-N06 | Word and Google reflow a document, so a fit checked for PDF does not hold there. | tympan-dev/frisket#59 | unknown | none |
| FRI-N07 | Theorems speak of lists of lines, pages and sequences of changes. | `docs/spec/kernel.md:10-15` | Theorems with a quantifier over a list; the record says none has one | tympan's kernel has such theorems for scenes |
| FRI-N08 | A kernel predicate that is proved is asked by the compiler, and its answer is used. | tympan-dev/frisket#48; `docs/spec/kernel.md:20-37` | "a lint or test refuses `\|\| true`"; one test looks for constants | `crates/frisket-engine/tests/pagination.rs:139` |
| FRI-N09 | `table_columns_fit`, `spans_ordered` and `heading_levels_valid` have theorems. | `docs/spec/kernel.md:45-46` | Lean theorems | tympan proves loops over lists |
| FRI-N10 | A character the fonts lack is an error that names it, in every output. | tympan-dev/frisket#83 | An error at its place | tympan does this (T001) |
| FRI-N11 | Inline formulas are set, or refused. | tympan-dev/frisket#87 | Fixtures in each output | none |
| FRI-N12 | Markdown outside the grammar is refused with its place. | tympan-dev/frisket#75 | A refusal for each form | none |
| FRI-N13 | Numbered lists keep their numbers on slides. | tympan-dev/frisket#74 | A fixture for PDF, PPTX and HTML decks | none |
| FRI-N14 | A patch for Google Docs keeps the levels of a list. | tympan-dev/frisket#80 | A fixture | none |
| FRI-N15 | A closed pipe ends a run quietly, and places are right in files with CRLF line ends. | tympan-dev/frisket#77 | A test for each | none |
| FRI-N16 | A figure's own kit is loaded, or the refusal says so. | tympan-dev/frisket#82 | unknown | none |
| FRI-N17 | Footnotes stand at the foot of the page, and breaks count their room. | tympan-dev/frisket#76 | unknown | none |
| FRI-N18 | A figure is laid out for its slot, with type tied to the text beside it, and its title is said once. | tympan-dev/frisket#67 | A least size of type for a figure in a slot | `print_size_holds` in tympan; tympan-dev/tympan#507 |
| FRI-N19 | A slide layout is a grid the author can write. | tympan-dev/frisket#57 | The same checks as the named templates | none |
| FRI-N20 | The same content makes a page and a deck. | tympan-dev/frisket#58 | unknown | none |
| FRI-N21 | A table cell can hold a bar, a line or a tint. | tympan-dev/frisket#68 | unknown | none |
| FRI-N22 | A format that is withdrawn is refused by name. | tympan-dev/frisket#69 | An error that names the outputs there are | none |
| FRI-N23 | A release is qualified by a script. | `ls scripts`; `GOVERNANCE.md` | None stated. No release script is in the repository | tympan's `scripts/release.py` |
| FRI-N24 | glibc and musl builds are compared. | `AGENTS.md:16-17` | The rule states equal bytes; no comparison was found | tympan's `scripts/release.py` |
| FRI-N25 | The star of crates is checked by the script that the RFC names. | `docs/rfcs/2026-12-29-architecture-and-trust.md:47` | The RFC names `scripts/check_star.py`, which is not in the repository; tauten checks the star | tauten component table |
| FRI-N26 | The mock harness for Apps Script always runs. | `scripts/gate:24-27` | The gate skips it in silence when `node` is missing | none |
| FRI-N27 | Spaces, shared edges, line length and repeated titles are checked on a page. | `docs/foundation/look/REPORT.md` of `tympan-dev/tympan`, lines 371 to 387 | The measures named by the review: 45 to 75 characters in a line, first ink at the text edge, no string in title, heading and caption together | none |
| FRI-N28 | Data shown as a table and as a chart is stated once. | `docs/foundation/review/REPORT.md` of `tympan-dev/tympan`, lines 659 to 661 | unknown; the review notes that two sources can contradict each other while both are `ok` | none |
| FRI-N29 | The source has a catalogue of codes. | `docs/rfcs/2026-12-29-diagnostics-cli-and-guide.md:39-47` | None asked for in a document read; the codes stand in the code and in an RFC that no test compares | tympan's `diagnostics.toml` with its tests |

## 4. Faults found that no existing check caught

Each was printed, or reported `ok`, by a build that passed its gate. Most were found by a review of finished pages and not by a check. All are closed unless marked open.

| ID | Fault | Issue | Check that would have caught it, according to the issue | Evidence |
|---|---|---|---|---|
| FRI-F01 | The README and the record claimed more than the theorems say. | tympan-dev/frisket#47 | No check is named; the record now says what is not proved | the issue |
| FRI-F02 | The proved rule on single lines was computed and its answer thrown away with `\|\| true`. | tympan-dev/frisket#48 | A lint or test that refuses `\|\| true`, and a page fixture | the issue |
| FRI-F03 | A comment gave a wrong size for the unit. | tympan-dev/frisket#43 | None; code and theorems were not affected | the issue |
| FRI-F04 | A list of the second level was set as a paragraph with a hyphen. | tympan-dev/frisket#49 | A fixture for each output | the issue |
| FRI-F05 | Footnotes, section references and formulas were printed as source text. | tympan-dev/frisket#50 | Fixtures | the issue |
| FRI-F06 | A figure in a table cell was printed as the words of its directive. | tympan-dev/frisket#51 | A refusal or a drawing, with a fixture | the issue |
| FRI-F07 | A placed figure was judged at its own size and not at its placed size, with type of about 3 points. | tympan-dev/frisket#52 | A check of the type at the placed size | the issue |
| FRI-F08 | The guide's own example gave a blank title slide. | tympan-dev/frisket#53 | A test that runs and looks at every example of the guide | the issue |
| FRI-F09 | Unknown attributes were accepted, and errors had no place. | tympan-dev/frisket#54 | A test through every attribute in every place | the issue |
| FRI-F10 | The guide named about half of the grammar. | tympan-dev/frisket#55 | A test that every kind and attribute has an example that runs | the issue |
| FRI-F11 | An inline formula was printed over the next word. | tympan-dev/frisket#62 | A test that adds up the glyphs in the PDF | the issue |
| FRI-F12 | A figure in a PDF lost its dashes, round bends and crossing gaps. | tympan-dev/frisket#63 | A comparison of the page with tympan's picture over the gallery | the issue |
| FRI-F13 | A dark theme was accepted and the page was white. | tympan-dev/frisket#64 | A refusal, or the drawing | the issue |
| FRI-F14 | An HTML file carried no fonts, so lines broke where nobody checked. | tympan-dev/frisket#65 | Font subsets in the file | the issue |
| FRI-F15 | A table edit that failed a check was left out of the patch without a word. | tympan-dev/frisket#72 | A fixture, and a report that names the cell | the issue |
| FRI-F16 | A missing figure was drawn as an empty box. | tympan-dev/frisket#73 | A fixture, and an error at its place | the issue |
| FRI-F17 | A chart that reads a data file could not be embedded. | tympan-dev/frisket#81 | A fixture in PDF and HTML | the issue |
| FRI-F18 | The Typst output was written for a document that the check refuses. | tympan-dev/frisket#86 | The same check for every output, with a fixture | the issue |
| FRI-F19 | Headings, captions and helper text were repeated or misread in a synchronised document. | tympan-dev/frisket#36 | A fixed-point test over an RFC; `canonical_formatting_helpers_and_docs_v2_rfc_fixed_point` now exists | the issue |
| FRI-F20 | The website showed an old version and an old count of claims. | tympan-dev/frisket#35 | A check in the website's build | the issue |
| FRI-F21 | Open: inline formulas are printed as source. | tympan-dev/frisket#87 | Fixtures in each output | the issue |
| FRI-F22 | Open: a character the fonts lack is drawn as an empty box. | tympan-dev/frisket#83 | An error that names it | the issue |
| FRI-F23 | Open: Markdown outside the grammar is printed as written. | tympan-dev/frisket#75 | A refusal | the issue |
| FRI-F24 | Open: numbered lists on slides have bullets. | tympan-dev/frisket#74 | A fixture for each output | the issue |
| FRI-F25 | Open: list levels are lost in a Google Docs patch. | tympan-dev/frisket#80 | A fixture | the issue |
| FRI-F26 | Open: a closed pipe ends in a panic, and places drift in CRLF files. | tympan-dev/frisket#77 | A test for each | the issue |

## 5. Stated wishes about the tooling itself

- "A theorem therefore guarantees something about output only as far as the compiler asks the function and acts on the answer" (`docs/spec/kernel.md:14-15`). The record keeps a column by hand that says who asks each function.
- "a lint or test refuses `|| true`" (tympan-dev/frisket#48), so that a proved answer cannot be thrown away.
- "Bounded models of the **design**, not of the Rust code" (`docs/spec/kernel.md:50`).
- "There is no ratchet file here and none is to be added: fix the finding." (`AGENTS.md:45`).
- "State these on the README beside 'proved'" was said of tympan; of frisket the same review says "Reword the README now. This is the same fault as a report that says `ok` for what was not checked" (`docs/foundation/review/REPORT.md` of `tympan-dev/tympan`, lines 766 and 768).
- The same review says that the better use of the proof effort in Frisket "is to have none of its own", and to hand a page to tympan's kernel as a scene (the same file, lines 771 to 775; tympan-dev/frisket#56).
- "What each output promises" (title of tympan-dev/frisket#59): one property, with a different strength for each output.

## 6. Seams

| Other side | What passes | What checks it today |
|---|---|---|
| tympan | Five crates pinned by tag `v0.12.2` (`Cargo.toml:34`); figures are drawn in process; the proved test of print size | `tympan_picture.rs`, `figure_size.rs`, `tympan_embed.rs`; the tag is moved by hand |
| Google Docs | A patch with UTF-16 positions, a snapshot of the document with its revision, images in pieces | Lean for arithmetic of ranges; TLA+ and Alloy for the design; tests on snapshots; a mock of the service. Nothing runs against the service |
| Google Slides | A patch by object identity; PPTX import | The same kinds; one test of the XML of a table |
| Word and PowerPoint | DOCX and PPTX | Tests on the files; the review says they were not opened in those programs |
| PDF viewers | PDF | Trusted (`docs/spec/kernel.md:79-83`) |
| Agents | Reports, manuals, MCP | `manual.rs`, `crates/frisket/src/mcp.rs`, the lock of serialised types |
| The project website | Installer, version and claim counts | A check in the website's build |
| tauten | Container images v2.10.0, library constructs, a Lean module | Pinned in `Cargo.toml` and `scripts/tauten-check` |
| Scripts copied from tympan | `scripts/bounded`, `proofs/*`, lint and dependency configuration | Nothing compares the copies. Two files are identical: `proofs/extract.sh` and `proofs/Audit.lean`, and so is `spec/Dockerfile.bounded`. Line counts of all copies are on the page of tympan, section 6. Frisket uses tympan's image name and record format (`bounded.toml:6-7`) |

## 7. What the front end changes

Frisket has no live screen and no keys. Its surfaces are pages, slides, an HTML page and two sidebars.

| What the person sees | Held by | Rows |
|---|---|---|
| Blocks stay in the margins and apart | Proof of each comparison; the finished page is not checked | FRI-G05, FRI-G06, FRI-N01 |
| Lines fit | Proof for body text and code only | FRI-G09 |
| Words are where they were measured | Test against the PDF | FRI-G36 |
| Slides do not overflow | Proof of each comparison | FRI-G13, FRI-G14 |
| Type sizes | Proof of each comparison; a check in each run for figures | FRI-G15, FRI-G37 |
| Contrast | Check of kit colours | FRI-G39 |
| Figures look as tympan draws them | Test against tympan's picture, in PDF | FRI-G34 |
| The look of a page | Nothing; no test turns a PDF into pixels | FRI-N02 |
| Same meaning in each output | Tests for some constructs | FRI-G41, FRI-N05 |
| Searchable words in figures | Test on the PDF | FRI-G35 |
| The sidebars | Mock harness; no test of what they show | FRI-G47 |

There is no file or test named for a look-plate or a key canon (`grep -rni 'look-plate\|key canon'` finds none).

## 8. Machinery list

| Machinery | Path | Lines | Guarantees served | Runs when |
|---|---|---|---|---|
| Proofs over the translated kernel | `proofs/Proofs` | 628 | FRI-G01, FRI-G02, FRI-G03, FRI-G04, FRI-G05, FRI-G06, FRI-G07, FRI-G08, FRI-G09, FRI-G10, FRI-G11, FRI-G12, FRI-G13, FRI-G14, FRI-G15, FRI-G16, FRI-G17, FRI-G18, FRI-G19, FRI-G20, FRI-G21, FRI-G22 | hand; record read by the gate |
| Mutants inside Lean | `proofs/Calibrate.lean` | 168 | FRI-G01, FRI-G02, FRI-G03, FRI-G04, FRI-G05, FRI-G06, FRI-G07, FRI-G08, FRI-G09, FRI-G10, FRI-G11, FRI-G12, FRI-G13, FRI-G14, FRI-G15, FRI-G16, FRI-G17, FRI-G18, FRI-G19, FRI-G20, FRI-G21, FRI-G22, FRI-G66 | hand |
| Axiom audit (same file as tympan) | `proofs/Audit.lean` | 182 | FRI-G65 | hand |
| Proof gate | `proofs/gate.sh` | 67 | FRI-G65 | hand |
| Proof record | `proofs/record.py` | 176 | FRI-G65 | hand and gate |
| Translation (same file as tympan) | `proofs/extract.sh` | 97 | FRI-G65 | hand |
| Runner and record of bounded models | `scripts/bounded` | 718 | FRI-G67 | hand and gate |
| Runner of tauten in a container | `scripts/tauten-check` | 48 | every row whose owner is tauten and that the gate runs | gate |
| Model of document updates | `spec/LiveDocSync.tla` | 154 | FRI-G46, FRI-G47, FRI-G48, FRI-G51 | hand; record read by the gate |
| Model of slide updates | `spec/LiveSlideSync.tla` | 97 | FRI-G47, FRI-G50, FRI-G51 | hand; record read by the gate |
| Model of the repair loop | `spec/DocFixLoop.tla` | 94 | FRI-G53 | hand; record read by the gate |
| Model of anchors and tabs | `spec/AnchorAlignment.als` | 142 | FRI-G18, FRI-G49 | hand; record read by the gate |
| Model of lowering | `spec/DocLowering.als` | 155 | FRI-G45 | hand; record read by the gate |
| Model of peer cards | `spec/SlideGridAlgebra.als` | 75 | FRI-G44 | hand; record read by the gate |
| Readers of PDF and SVG for tests | `crates/frisket-engine/tests/common` | 737 | FRI-G34, FRI-G36 | gate |
| Figure against tympan's picture | `crates/frisket-engine/tests/tympan_picture.rs` | 104 | FRI-G34, FRI-G35 | gate |
| Drawn width against measured width | `crates/frisket-engine/tests/measured_width.rs` | 137 | FRI-G36 | gate |
| Every attribute in every place | `crates/frisket-engine/tests/attributes.rs` | 313 | FRI-G24, FRI-G25, FRI-G26, FRI-G28 | gate |
| Manual runner | `crates/frisket-engine/tests/manual.rs` | 278 | FRI-G29, FRI-G30, FRI-G60 | gate |
| Page breaks | `crates/frisket-engine/tests/pagination.rs` | 152 | FRI-G07, FRI-G08 | gate |
| Updates against snapshots | `crates/frisket-engine/tests/sync_and_academic.rs` | 609 | FRI-G18, FRI-G50 | gate |
| Apps Script on a mock | `scripts/apps-script/test-v8.mjs` | 568 | FRI-G46, FRI-G47, FRI-G48, FRI-G49 | gate, only where `node` is installed |
| RFC front matter | `scripts/rfc_frontmatter.py` | 97 | FRI-G72 | gate |
| Installer | `scripts/install-frisket.sh` | 118 | FRI-G71 | by users; no test |
| Gate | `scripts/gate` | 28 | every row that the gate runs | hand |

Tauten constructs in use (from `grep` over `crates/`): 23 `#[tauten::pure]`, 8 `persisted`, 5 `startup`, 1 `refined`, and the write capability in the command crate. Tauten rules named in the repository: TAU-E001, TAU-S050, TAU-S051, TAU-P001, TAU-P002, TAU-M004, TAU-R006.

Not found: generated documents for tests, hostile-input tests, pixel comparison of pages, golden files, a budget on time or memory, a catalogue file of codes, a release script, signed receipts.

## 9. Unknown

| What | What would settle it |
|---|---|
| Whether the gate passes at this commit | A run of `scripts/gate` |
| How a release is built and qualified | The owner, or a script; none is in the repository |
| Whether patches work on the real services | A run against a test document |
| Whether the files open unchanged in Word and PowerPoint | Opening them there |
| Whether glibc and musl builds give equal bytes | A comparison of two builds |
| Whether the gate has run the mock harness on the machine used | The output of a run; the gate prints a line for it only when `node` is found |
| What happens with hostile or very large input | Tests; none was found |
| Whether W021 and W022 have tests | A reading of every fixture; only a test of W020 was found by name |
