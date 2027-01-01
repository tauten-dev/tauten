# Tympan: guarantees, needs and machinery

Read at `tympan-dev/tympan` commit `d5e2e129ab5ca2a2b384a565e05cce271024feb3` on 2027-01-01. Paths are relative to that repository. This records facts; it chooses nothing.

No build, test, solver or gate was run for this page. A row that names a test says that the test exists and that a script runs it, not that it passed.

## 1. What it is

- **Kind.** A typesetter for diagrams. It reads a TOML source and writes SVG, PNG or GIF only when its checker passes the figure. It draws box diagrams, charts, timelines, sequences and tables.
- **Front ends.** A command line (eleven commands, `docs/foundation/world-charter.md:69-81`) and an MCP server over standard input and output. No window and no terminal interface. The picture is the surface a person sees.
- **Platforms.** Linux x86_64 only. Builds for ARM and macOS are asked for (tympan-dev/tympan#333).
- **Live and released.** Released; the latest release read is v0.12.2 (`gh release list`).
- **Languages and sizes** (from `wc` and `grep` over an export of the commit): 12 crates; 793 Rust files with 208,299 lines, of which 8,464 are `src` of the kernel; 1,416 `#[test]`; 23,903 lines of hand-written Lean and 12,567 of translated Lean, with 835 `theorem` lines; 860 lines of TLA+ in 4 models; 718 lines of Alloy in 5 models under `spec/`, and 582 in one model under `models/relational/`; 6,857 lines of JSON Schema; 125 codes in `diagnostics.toml`.
- **Gate.** `scripts/gate`, run by hand. There is no build server for the project (`AGENTS.md:146-150`, tympan-dev/tympan#31). The gate reads the records of the proofs and of the bounded models. It does not run Lean, Alloy or TLC.
- **Flow.** The world charter is accepted (`docs/foundation/world-charter.md`). There is no decision brief and no inventory (`AGENTS.md:117-121`).

"By hand before landing" below means that no machine starts the gate. Each rule of the checker may be excused for a named pair by an exception in the source, with a reason (`AGENTS.md:37-39`).

## 2. Guarantees

| ID | Guarantee | Kind | Stated where | Machinery today | Owner of machinery | Who runs it, when | What a failure looks like | Evidence |
|---|---|---|---|---|---|---|---|---|
| TYM-G01 | If the checker passes a scene, no item leaves the canvas. | verdict soundness | `docs/spec/kernel.md:36-66` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280) | the full run by hand; `scripts/gate` checks only that the record is fresh | A box is cut off at the edge and the report says `ok` | `docs/spec/kernel.md:36-66`; `proofs/claims.json` |
| TYM-G02 | If the checker passes a scene, every item lies inside its parent. | verdict soundness | `docs/spec/kernel.md:36-66` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280) | the full run by hand; `scripts/gate` checks only that the record is fresh | A child sticks out of its container and the report says `ok` | `docs/spec/kernel.md:36-66`; `proofs/claims.json` |
| TYM-G03 | If the checker passes a scene, two boxes that are not nested do not overlap. | verdict soundness | `docs/spec/kernel.md:36-66` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail; a detector of its own reads the finished SVG | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280), `tests/audit/tests/support/overlap.rs` (1901) | the full run by hand; `scripts/gate` checks only that the record is fresh | Two boxes overlap and the report says `ok` | `docs/spec/kernel.md:36-66`; `proofs/claims.json` |
| TYM-G04 | If the checker passes a scene, every label fits the slot it was given. | verdict soundness | `docs/spec/kernel.md:36-66` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280) | the full run by hand; `scripts/gate` checks only that the record is fresh | Words run out of their box | `docs/spec/kernel.md:36-66`; `proofs/claims.json` |
| TYM-G05 | If the checker passes a scene, no label covers another label or a box it does not belong to. | verdict soundness | `docs/spec/kernel.md:36-66` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280) | the full run by hand; `scripts/gate` checks only that the record is fresh | Words over words | `docs/spec/kernel.md:36-66`; `proofs/claims.json` |
| TYM-G06 | If the checker passes a scene, no line comes within one unit of a box that does not hold it, or runs along another line. | verdict soundness | `docs/spec/kernel.md:36-66` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail; an oracle over 12,000 generated scenes | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280), `crates/tympan-kernel/tests/route_props.rs` (1107) | the full run by hand; `scripts/gate` checks only that the record is fresh | A line goes through a box | `docs/spec/kernel.md:36-66`; `proofs/claims.json` |
| TYM-G07 | If the checker passes a scene, the two ends of every declared arrow touch the things it names. | verdict soundness | `docs/spec/kernel.md:54-67` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280) | the full run by hand; `scripts/gate` checks only that the record is fresh | A line ends in empty space | `docs/spec/kernel.md:54-67`; `proofs/claims.json` |
| TYM-G08 | The same rules hold for curved lines, as far as the curve theorems state. | verdict soundness | `docs/spec/kernel.md:74-92` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280) | the full run by hand; `scripts/gate` checks only that the record is fresh | A curve cuts a label | `docs/spec/kernel.md:74-92`; `proofs/claims.json` |
| TYM-G09 | Every finding of the checker is a real breach, and every breach gives a finding. | verdict completeness | `docs/spec/kernel.md:121-148` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail; an oracle over 20,000 generated scenes | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280), `crates/tympan-kernel/tests/check_props.rs` (370) | the full run by hand; `scripts/gate` checks only that the record is fresh | A fault is missed, or a figure is refused for nothing | `docs/spec/kernel.md:121-148`; `proofs/claims.json` |
| TYM-G10 | The geometry predicates (contains, intersects, gaps) mean what their definitions say. | arithmetic exactness | `docs/spec/kernel.md:318-332` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail; an exhaustive small grid | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280), `crates/tympan-kernel/tests/geom_props.rs` (72) | the full run by hand; `scripts/gate` checks only that the record is fresh | Every rule built on them is wrong | `docs/spec/kernel.md:318-332`; `proofs/claims.json` |
| TYM-G11 | Snapping to the pixel grid keeps order, moves an edge at most half a pixel, and two things kept apart do not merge unseen. | arithmetic exactness | `docs/spec/kernel.md:207-229` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail; property tests | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280), `crates/tympan-kernel/tests/snap_props.rs` (252) | the full run by hand; `scripts/gate` checks only that the record is fresh | Two lines become one in a small PNG | `docs/spec/kernel.md:207-229`; `proofs/claims.json` |
| TYM-G12 | Track sizes tile the space they are given. | arithmetic exactness | `docs/spec/kernel.md:242-255` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail; every small layout | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280), `crates/tympan-kernel/tests/tracks_props.rs` (109) | the full run by hand; `scripts/gate` checks only that the record is fresh | A gap or overlap between columns | `docs/spec/kernel.md:242-255`; `proofs/claims.json` |
| TYM-G13 | Vertical fitting of letters keeps their order and bounds. | arithmetic exactness | `docs/spec/kernel.md:257-278` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail; every height of every cut | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280), `crates/tympan-kernel/tests/fit_props.rs` (162) | the full run by hand; `scripts/gate` checks only that the record is fresh | A letter part is turned over or lost | `docs/spec/kernel.md:257-278`; `proofs/claims.json` |
| TYM-G14 | The test that type is at least a stated size in print is exact, with no wrap at the ends of the number range. | arithmetic exactness | `docs/spec/kernel.md:231-240` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail; two boundary tests | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280), `crates/tympan-kernel/tests/print.rs` (20) | the full run by hand; `scripts/gate` checks only that the record is fresh | Small type passes, or large type is refused | `docs/spec/kernel.md:231-240`; `proofs/claims.json` |
| TYM-G15 | Each proved kernel function returns for every input it admits. | totality | `docs/spec/kernel.md:334-340` | Lean theorems over the Rust kernel translated by Charon and Aeneas, each with mutants that must fail | tauten; other tool; own code `proofs/Proofs` (23396), `proofs/Calibrate.lean` (280) | the full run by hand; `scripts/gate` checks only that the record is fresh | A panic or an endless run in the checker | `docs/spec/kernel.md:334-340`; `proofs/claims.json` |
| TYM-G16 | A report never says `ok` for a figure the checker did not pass. | verdict soundness | `AGENTS.md:37` | One pipeline path; an overlap detector that shares no code with the kernel reads the SVG of corpus and generated figures | own code `tests/audit/tests/soundness.rs` (859), `tests/audit/tests/support/overlap.rs` (1901), `tests/audit/tests/support/svg.rs` (901), `tests/audit/tests/support/generate.rs` (481) | `scripts/gate`, by hand before landing | `"ok": true` and an overlap in the picture | `tests/audit/tests/soundness.rs:513`; `scripts/gate:45` |
| TYM-G17 | Ink is rounded up and room is rounded down. | verdict soundness | `AGENTS.md:40` | Tests that glyph ink lies in the measured rectangle; review | own code `crates/tympan-text/tests/text.rs` (754) | `scripts/gate`, by hand before landing | A real overlap of less than one unit passes | `crates/tympan-text/tests/text.rs:159` |
| TYM-G18 | Everything painted lies inside the item that was checked for it. | picture matches what was checked | `docs/spec/kernel.md:354-361` | A check on every drawing before it is written; zone backdrops are held to the canvas only | own code `crates/tympan-engine/src/covered.rs` (452) | every run of the product; its tests in `scripts/gate` | The run is refused with a message that the fault is the tool's own | `crates/tympan-engine/src/covered.rs:1-28` |
| TYM-G19 | No pixel of ink falls outside what was checked, measured at four times the size. | picture matches what was checked | `docs/spec/kernel.md:364-382` | A pixel audit of corpus and generated figures | own code `tests/audit/tests/pixels.rs` (1654) | `scripts/gate`, by hand before landing | Ink outside every checked rectangle | `tests/audit/tests/pixels.rs:1101` |
| TYM-G20 | The SVG file paints only inside the rectangles of its items. | picture matches what was checked | `docs/spec/kernel.md:364-382` | A test that reads path geometry back from the SVG, with a planted fault | own code `crates/tympan-export/tests/svg_ink.rs` (476) | `scripts/gate`, by hand before landing | A glyph or bend leaves its rectangle | `crates/tympan-export/tests/svg_ink.rs:466` |
| TYM-G21 | The rules also hold under kits with odd paddings, radii and strokes. | verdict soundness | `tests/audit/tests/kits.rs:1` | A generator of odd kits, with the overlap and pixel detectors | own code `tests/audit/tests/kits.rs` (382) | `scripts/gate`, by hand before landing | `ok` and an overlap under a house kit | `tests/audit/tests/kits.rs:246` |
| TYM-G22 | The scene that is snapped to pixels is checked again at the size asked for. | verdict soundness | `crates/tympan-engine/tests/png.rs:278` | The kernel runs on the snapped scene; tests at usual widths | own code `crates/tympan-engine/tests/png.rs` (779) | every run of the product; its tests in `scripts/gate` | Code X002 with a width that works | `crates/tympan-engine/tests/png.rs:471`; `crates/tympan-engine/tests/png.rs:652` |
| TYM-G23 | Generated sequences and timelines show no overlap when they pass. | verdict soundness | `tests/audit/tests/timelines.rs:178` | Random figures and a detector for each form | own code `tests/audit/tests/sequences.rs` (202), `tests/audit/tests/timelines.rs` (217) | `scripts/gate`, by hand before landing | `ok` and a crossed frame or bar | `tests/audit/tests/sequences.rs:177` |
| TYM-G24 | The same inputs give the same bytes, in another process, locale, time zone and home. | determinism of output | `AGENTS.md:50` | Two runs of the binary compared byte for byte | own code `tests/audit/tests/determinism.rs` (129) | `scripts/gate`, by hand before landing | Two files that differ | `tests/audit/tests/determinism.rs:26` |
| TYM-G25 | Nothing in the output path reads a clock, randomness, the environment or the network. | effect boundary | `AGENTS.md:50` | Library crates declare `effects = []`; random and network crates are denied by name | tauten; other tool | `scripts/gate`, by hand before landing | A finding of TAU-E001, or a denied crate | `tauten.v2.toml:120-135`; `deny.toml` |
| TYM-G26 | The same source gives the same bytes in the static release build and in an ordinary build. | determinism of output | `scripts/release.py:211` | The release script draws every figure with both binaries and compares | own code `scripts/release.py` (533) | `scripts/release.py`, by hand, before a release | The release stops and names the figure | `scripts/release.py:183` |
| TYM-G27 | Two builds of the release binary are identical. | build and release integrity | `scripts/release.py:266` | The release script builds twice and compares | own code `scripts/release.py` (533) | `scripts/release.py`, by hand, before a release | The release stops | `scripts/release.py:263` |
| TYM-G28 | Float functions give the same result whatever the C library. | determinism of output | `Cargo.toml:47` | A lint that bans the standard functions in favour of `libm` | other tool | `scripts/gate`, by hand before landing | A clippy error | `clippy.toml`; `scripts/gate:53` |
| TYM-G29 | Every key a source may hold changes something, or is refused. | nothing accepted and ignored | `docs/foundation/world-charter.md:125-128` | A test that tries every key of the schema in every place; nine exceptions are listed in it | own code `crates/tympan-engine/tests/every_key.rs` (169) | `scripts/gate`, by hand before landing | A key that parses and does nothing | `crates/tympan-engine/tests/every_key.rs:45`; `crates/tympan-engine/tests/every_key.rs:32-42` |
| TYM-G30 | Unknown keys and names are refused. | nothing accepted and ignored | `diagnostics.toml:20` | Strict reader; one fixture for each source code | own code `crates/tympan-source/tests/codes.rs` (285), `crates/tympan-engine/tests/foreign_keys.rs` (194) | `scripts/gate`, by hand before landing | A typing error is taken for content | `crates/tympan-source/tests/codes.rs:202` |
| TYM-G31 | A failed render leaves the output file as it was. | write safety | `README.md:114` | A function of its own that stages a file and then moves it, over the tauten write capability; tests of the binary | tauten; own code `crates/tympan/src/files.rs` (396), `crates/tympan/tests/cli.rs` (1321) | `scripts/gate`, by hand before landing | A broken or half-written image | `crates/tympan/tests/cli.rs:122` |
| TYM-G32 | The output is never written over the source. | write safety | `crates/tympan/tests/cli.rs:158` | Test of the binary | own code `crates/tympan/tests/cli.rs` (1321) | `scripts/gate`, by hand before landing | A lost source | `crates/tympan/tests/cli.rs:158` |
| TYM-G33 | `md render` overwrites only files it wrote, inside the repository. | write safety | `docs/foundation/world-charter.md:115` | Tests of the binary with foreign files and outside paths | own code `crates/tympan/tests/md.rs` (451) | `scripts/gate`, by hand before landing | A foreign file is replaced | `crates/tympan/tests/md.rs:188`; `crates/tympan/tests/md.rs:206` |
| TYM-G34 | When a run writes several files, none is moved into its place until all are on the disk. | write safety | `AGENTS.md:75` | A function of its own over the staged writes of the tauten capability; a unit test with a failing target | tauten; own code `crates/tympan/src/files.rs` (396) | `scripts/gate`, by hand before landing | Light image new, dark image old | `crates/tympan/src/files.rs:273`; `crates/tympan/src/files.rs:337` |
| TYM-G35 | Only the command crate touches files and the environment, and no crate touches the network. | effect boundary | `SECURITY.md:18` | Effects lock per crate | tauten | `scripts/gate`, by hand before landing | The effects lock differs | `tauten-effects.lock`; `scripts/gate:69` |
| TYM-G36 | The output carries no script and no reference to anything outside. | output safety | `SECURITY.md:20-21` | Tests of the SVG writer and of the symbol reader | own code `crates/tympan-export/tests/svg.rs` (327), `crates/tympan-kit/tests/symbol.rs` (468) | `scripts/gate`, by hand before landing | A viewer loads or runs something | `crates/tympan-export/tests/svg.rs:220`; `crates/tympan-export/tests/svg.rs:197` |
| TYM-G37 | Damaged or hostile input ends in one report and no panic. | robustness to bad input | `SECURITY.md:22` | Mutated corpus figures, Markdown and arguments run through the binary | own code `tests/audit/tests/hostile.rs` (746), `tests/audit/tests/support/run.rs` (139), `crates/tympan-source/tests/mutate.rs` (109) | `scripts/gate`, by hand before landing | A signal, a panic text, or a file on failure | `tests/audit/tests/hostile.rs:346`; `crates/tympan-source/tests/mutate.rs:84` |
| TYM-G38 | A run ends within 20 seconds of processor time and 2 GiB of address space on the hostile inputs tried. | resource bound | `tests/audit/tests/hostile.rs:14` | The same audit sets limits on the process | own code `tests/audit/tests/hostile.rs` (746), `tests/audit/tests/support/run.rs` (139) | `scripts/gate`, by hand before landing | The run is killed and the test fails | `tests/audit/tests/hostile.rs:14`; `tests/audit/tests/support/run.rs:13` |
| TYM-G39 | Files, items, cells, nesting, routing work and image sizes have stated limits, each with its own refusal. | resource bound | `crates/tympan-source/tests/codes.rs:147` | Tests at each limit | own code `crates/tympan-source/tests/codes.rs` (285), `crates/tympan-engine/tests/limits.rs` (60), `crates/tympan-export/tests/png.rs` (555) | `scripts/gate`, by hand before landing | A limit is passed without a code | `crates/tympan-engine/tests/limits.rs:39`; `crates/tympan-export/tests/png.rs:346` |
| TYM-G40 | Library code does not panic. | robustness to bad input | `tauten.v2.toml` | `deny_panics` in the structure rules | tauten | `scripts/gate`, by hand before landing | A tauten finding | `tauten.v2.toml:166` |
| TYM-G41 | No unsafe code. | code discipline | `AGENTS.md:60-62` | `cargo tauten audit` | tauten | `scripts/gate`, by hand before landing | An unsafe item is listed | `scripts/gate:70` |
| TYM-G42 | The committed gallery is what the present code draws. | picture matches its source | `crates/tympan/tests/gallery.rs:437` | Digests of inputs and images, redrawn in the test | own code `crates/tympan/tests/gallery.rs` (581) | `scripts/gate`, by hand before landing | A stale image fails the test | `crates/tympan/tests/gallery.rs:437`; `crates/tympan/tests/gallery.rs:532` |
| TYM-G43 | The SVG writer gives the recorded bytes for its fixtures. | picture matches its source | `crates/tympan-export/tests/svg.rs:28` | Golden files | own code `crates/tympan-export/tests/svg.rs` (327) | `scripts/gate`, by hand before landing | A byte difference | `crates/tympan-export/tests/svg.rs:28` |
| TYM-G44 | PNG strokes are whole pixels of one colour; corners and heads are symmetric. | drawing quality | `crates/tympan-export/tests/png.rs:91` | Tests that read pixels | own code `crates/tympan-export/tests/png.rs` (555) | `scripts/gate`, by hand before landing | A soft edge or a lopsided head | `crates/tympan-export/tests/png.rs:91`; `crates/tympan-export/tests/png.rs:265` |
| TYM-G45 | A line that ends at a dashed border meets ink and not a gap. | drawing quality | `tests/audit/tests/borders.rs:361` | Pixel test with a planted fault | own code `tests/audit/tests/borders.rs` (421) | `scripts/gate`, by hand before landing | A line ends in air | `tests/audit/tests/borders.rs:403` |
| TYM-G46 | Every baseline stands on a whole unit and a plain box is centred by its capitals. | drawing quality | `tests/audit/tests/standing.rs:77` | Audit over the corpus | own code `tests/audit/tests/standing.rs` (212) | `scripts/gate`, by hand before landing | Lettering looks low or soft | `tests/audit/tests/standing.rs:138` |
| TYM-G47 | A picture without its paper shows the same figure on another ground. | drawing quality | `tests/audit/tests/bare.rs:212` | Pixel comparison with the opaque picture, with a planted fault | own code `tests/audit/tests/bare.rs` (311) | `scripts/gate`, by hand before landing | A patch of paper on a dark page | `tests/audit/tests/bare.rs:291` |
| TYM-G48 | A theme changes colours and never the geometry. | drawing quality | `tests/audit/tests/themes.rs:130` | Scenes compared over themes | own code `tests/audit/tests/themes.rs` (189) | `scripts/gate`, by hand before landing | A box moves in the dark picture | `tests/audit/tests/themes.rs:174` |
| TYM-G49 | In a stepped figure nothing moves from one frame to the next, and every frame is checked. | stability under edits | `docs/guide/frames.md:4` | Frames compared pixel by pixel; an Alloy model of the projection | own code `tests/audit/tests/frames.rs` (146), `spec/SceneAlgebra.als` (275); other tool | the full run by hand; `scripts/gate` checks only that the record is fresh | A box jumps between frames | `tests/audit/tests/frames.rs:86`; `bounded.toml:24` |
| TYM-G50 | Text in the built-in kit passes the contrast limits in both themes. | legibility and contrast | `crates/tympan-kit/tests/kit.rs:285` | Tests of the formula and of every pair of roles | own code `crates/tympan-kit/tests/kit.rs` (1144) | `scripts/gate`, by hand before landing | A pair under the limit | `crates/tympan-kit/tests/kit.rs:285`; `crates/tympan-kit/tests/kit.rs:233` |
| TYM-G51 | A figure or a house kit with pale text or a faint line gets a warning that names the theme. | legibility and contrast | `diagnostics.toml:392` | Contrast computed in each run | own code `crates/tympan-engine/tests/taste.rs` (351), `crates/tympan/tests/kit_check.rs` (152) | every run of the product; its tests in `scripts/gate` | W002 or W026 | `crates/tympan-engine/tests/taste.rs:212`; `crates/tympan/tests/kit_check.rs:114` |
| TYM-G52 | The hues of the built-in kit stay apart for readers with each kind of colour blindness. | legibility and contrast | `crates/tympan-kit/tests/kit.rs:521` | A simulation of colour vision in a test of the kit | own code `crates/tympan-kit/tests/kit.rs` (1144) | `scripts/gate`, by hand before landing | Two hues closer than the limit | `crates/tympan-kit/tests/kit.rs:521` |
| TYM-G53 | Type that is too small at the size a figure is shown is warned of. | legibility and contrast | `diagnostics.toml:492` | A rule in each run, decided by a proved kernel function | own code `crates/tympan/tests/legible.rs` (200); tauten; other tool | every run of the product; its tests in `scripts/gate` | W014 | `crates/tympan/tests/legible.rs:51` |
| TYM-G54 | A figure that reads badly gets a warning, by rules W022 to W041. | reading quality | `docs/spec/reading.md:19-38` | Rules in the engine, with fixtures; limits are to be set from a benchmark | own code `crates/tympan-engine/tests/reading_rules.rs` (271) | every run of the product; its tests in `scripts/gate` | A warning; one rule of the group is an error | `docs/spec/reading.md:8-38` |
| TYM-G55 | A reading rule becomes an error only with a record of its cure rate and its rate of false alarms. | process rule | `docs/spec/reading.md:8-15` | A script compares the catalogue with the record table | own code `scripts/check_reading_record.py` (148) | `scripts/gate`, by hand before landing | A promoted rule with no row | `scripts/gate:79` |
| TYM-G56 | Whether a figure is good is decided by a blind reader on held-out briefs. | reading quality | `benchmark/README.md:3-8` | A benchmark of 40 briefs with a rubric; its own document says it is not in the gate and has no result yet | own code `benchmark/run` (376), `benchmark/test_run.py` (195) | by hand; no gate runs it | A rubric defect in an `ok` figure | `benchmark/README.md:3-8` |
| TYM-G57 | Every fix that is offered was applied and checked first. | repair correctness | `AGENTS.md:56` | Tests over every refused example | own code `crates/tympan-engine/tests/fixes.rs` (690) | `scripts/gate`, by hand before landing | An offered edit that does not help | `crates/tympan-engine/tests/fixes.rs:85` |
| TYM-G58 | `fix` never leaves a figure worse, and never adds an exception. | repair correctness | `docs/guide.md:273` | A property test over gallery and fixtures; a TLA+ model of the loop | own code `crates/tympan-engine/tests/fix_command.rs` (513), `spec/FixLoop.tla` (298); other tool | the full run by hand; `scripts/gate` checks only that the record is fresh | More findings after than before | `crates/tympan-engine/tests/fix_command.rs:429`; `bounded.toml:61` |
| TYM-G59 | The repair loop ends, and publishes once at the end. | termination | `bounded.toml:56` | TLA+ with five mutants | other tool; own code `spec/FixLoop.tla` (298) | the full run by hand; `scripts/gate` checks only that the record is fresh | An endless loop or a half-repaired source | `bounded.toml:73` |
| TYM-G60 | `arrange` writes only a layout that passes, and keeps the boxes it was told to keep. | repair correctness | `bounded.toml:80` | TLA+ and Alloy models of the design; tests of the binary | other tool; own code `spec/ArrangeSearch.tla` (214), `spec/ArrangeGrid.als` (174), `crates/tympan/tests/arrange.rs` (193) | the full run by hand; `scripts/gate` checks only that the record is fresh | A kept box moves | `bounded.toml:87`; `crates/tympan/tests/arrange.rs:155` |
| TYM-G61 | The alignment search keeps its budget and never takes a worse layout. | termination | `bounded.toml:119` | TLA+ and Alloy models | other tool; own code `spec/AlignmentSearch.tla` (87), `spec/AlignmentAlgebra.als` (125) | the full run by hand; `scripts/gate` checks only that the record is fresh | A search without end | `bounded.toml:127` |
| TYM-G62 | Peer boxes are made the same size without falling under their least size, and the lines of a fan use one grammar. | drawing quality | `bounded.toml:48` | Two Alloy models of the design, with two mutants each | other tool; own code `spec/ProportionHarmonization.als` (75), `spec/ConnectorGrammar.als` (69) | the full run by hand; `scripts/gate` checks only that the record is fresh | Uneven peers | `bounded.toml:50`; `bounded.toml:44` |
| TYM-G63 | Laws A0 to A5 of the perceptual world model hold within the bounds of the model. | design invariant | `docs/rfcs/2026-12-31-tympan-model-and-completeness-basis.md:213-222` | An Alloy model with six checks, calibrated by a script | other tool; own code `models/relational` (872) | by hand; no gate runs it | A counterexample in the analyser | `models/relational/TympanPercept.als:483`; the orphan test of `scripts/bounded` looks only under `spec/` (`scripts/bounded:76-84`) |
| TYM-G64 | Concurrent MCP requests write nothing after a cancel and leave no part of a set of frames. | design invariant | `bounded.toml:99` | A TLA+ model; the charter says the shipped server is not the one modelled | other tool; own code `spec/McpServer.tla` (261) | the full run by hand; `scripts/gate` checks only that the record is fresh | A late write | `docs/foundation/world-charter.md:268`; tympan-dev/tympan#536 |
| TYM-G65 | The MCP server answers every tool and every error in the stated form. | machine-readable contract | `crates/tympan/tests/mcp.rs:42` | A scripted session with the binary | own code `crates/tympan/tests/mcp.rs` (336) | `scripts/gate`, by hand before landing | A wrong reply | `crates/tympan/tests/mcp.rs:42` |
| TYM-G66 | A label or a title does not choose the side of a line, and a line keeps its way when another is added. | stability under edits | `docs/spec/decisions.md:33-35` | Example tests of pairs of sources | own code `crates/tympan-engine/tests/stability.rs` (167) | `scripts/gate`, by hand before landing | An unrelated line is routed anew | `crates/tympan-engine/tests/stability.rs:152` |
| TYM-G67 | An override moves only what it names. | stability under edits | `crates/tympan-layout/tests/overrides.rs:1` | Tests of placement | own code `crates/tympan-layout/tests/overrides.rs` (276), `crates/tympan-engine/tests/overrides.rs` (118) | `scripts/gate`, by hand before landing | A neighbour moves | `crates/tympan-engine/tests/overrides.rs:84` |
| TYM-G68 | `check --before` names every change that was made and nothing else. | change report truth | `crates/tympan-engine/tests/changes.rs:87` | Tests of pairs of sources for each kind of figure | own code `crates/tympan-engine/tests/changes.rs` (544) | `scripts/gate`, by hand before landing | A moved box that is not listed | `crates/tympan-engine/tests/changes.rs:87` |
| TYM-G69 | `md render` a second time changes nothing, and `md check` finds each stale or foreign image. | idempotence | `docs/foundation/world-charter.md:226` | Test of the binary | own code `crates/tympan/tests/md.rs` (451) | `scripts/gate`, by hand before landing | A page that changes on each run | `crates/tympan/tests/md.rs:88` |
| TYM-G70 | Every finding of the kernel reaches the report, with names, place and amount. | diagnostic contract | `crates/tympan-engine/tests/report_findings.rs:580` | One test and one golden for each geometry code | own code `crates/tympan-engine/tests/report_findings.rs` (741) | `scripts/gate`, by hand before landing | A finding that is lost or says nothing | `crates/tympan-engine/tests/report_findings.rs:580` |
| TYM-G71 | A code is never reused, and every code has a catalogue entry and a fixture. | diagnostic contract | `AGENTS.md:54` | Tests of the catalogue (125 codes) and a fixture for each source and kit code; that a code keeps its meaning is review | own code `crates/tympan-engine/tests/report_catalogue.rs` (241), `crates/tympan-source/tests/codes.rs` (285), `crates/tympan-kit/tests/kit.rs` (1144) | `scripts/gate`, by hand before landing | Two codes with one name | `crates/tympan-engine/tests/report_catalogue.rs:67` |
| TYM-G72 | The report matches its published JSON Schema. | machine-readable contract | `crates/tympan-engine/tests/report_catalogue.rs:111` | A schema test in both directions, and tauten's lock of serialised types | own code `crates/tympan-engine/tests/report_catalogue.rs` (241); tauten | `scripts/gate`, by hand before landing | A consumer cannot read a report | `crates/tympan-engine/tests/report_catalogue.rs:228`; `tauten-persisted.lock` |
| TYM-G73 | The figure and kit schemas name exactly the keys the reader takes. | machine-readable contract | `crates/tympan/tests/schema.rs:100` | Tests that compare schema, reader and specification | own code `crates/tympan/tests/schema.rs` (574) | `scripts/gate`, by hand before landing | A key in one and not in the other | `crates/tympan/tests/schema.rs:553` |
| TYM-G74 | The words listed in a report are the words in the picture, in both directions. | picture matches its source | `tests/audit/tests/texts.rs:368` | Audit over the whole corpus | own code `tests/audit/tests/texts.rs` (856) | `scripts/gate`, by hand before landing | A drawn word not in the report | `tests/audit/tests/texts.rs:368` |
| TYM-G75 | The reading of a figure agrees with the placed scene on sides, rows and groups. | picture matches its source | `tests/audit/tests/reading.rs:84` | Audit over the corpus | own code `tests/audit/tests/reading.rs` (258) | `scripts/gate`, by hand before landing | The reading says left and the box is right | `tests/audit/tests/reading.rs:84` |
| TYM-G76 | A picture built from the drawing plan alone is the picture, or the plan is refused by name. | machine-readable contract | `diagnostics.toml:430` | A second builder draws from the plan and compares | own code `tests/audit/tests/plan.rs` (1210), `crates/tympan-engine/tests/plan.rs` (636) | `scripts/gate`, by hand before landing | A step that is missing from the plan | `tests/audit/tests/plan.rs:1000`; `crates/tympan-engine/tests/plan.rs:166` |
| TYM-G77 | Every example of the guide runs as the guide says, and the guide names every key. | documentation truth | `crates/tympan/tests/guide.rs:197` | Tests that run the guide | own code `crates/tympan/tests/guide.rs` (318) | `scripts/gate`, by hand before landing | An example that is refused | `crates/tympan/tests/guide.rs:267` |
| TYM-G78 | Every part of the guide is short enough to load whole. | documentation truth | `crates/tympan/tests/guide.rs:258` | A size limit in a test | own code `crates/tympan/tests/guide.rs` (318) | `scripts/gate`, by hand before landing | A topic over the limit | `crates/tympan/tests/guide.rs:258` |
| TYM-G79 | A missing glyph is an error that names the character. | nothing accepted and ignored | `crates/tympan-text/tests/text.rs:387` | Tests of the shaper | own code `crates/tympan-text/tests/text.rs` (754) | `scripts/gate`, by hand before landing | An empty box in the picture | `crates/tympan-text/tests/text.rs:387` |
| TYM-G80 | A mathematical label is set by the rules of its font, with all ink inside its rectangle. | drawing quality | `crates/tympan-text/tests/math.rs:104` | Tests of the setter | own code `crates/tympan-text/tests/math.rs` (644) | `scripts/gate`, by hand before landing | A script over its base | `crates/tympan-text/tests/math.rs:104` |
| TYM-G81 | A kit file and a symbol file that do not fit the rules are refused by a code of their own. | nothing accepted and ignored | `crates/tympan-kit/tests/kit.rs:590` | One fixture for each K code; symbols are drawn and measured | own code `crates/tympan-kit/tests/kit.rs` (1144), `crates/tympan-kit/tests/symbol.rs` (468), `crates/tympan-kit/tests/symbol_bounds.rs` (151) | `scripts/gate`, by hand before landing | Ink outside the bounds of a symbol | `crates/tympan-kit/tests/symbol_bounds.rs:118` |
| TYM-G82 | A kit font is the file the kit names, by its digest. | supply chain and licence | `crates/tympan-kit/tests/kit.rs:614` | A SHA-256 check when a kit is read | own code `crates/tympan-kit/tests/kit.rs` (1144) | every run of the product; its tests in `scripts/gate` | K002 | `crates/tympan-kit/tests/kit.rs:837` |
| TYM-G83 | The kernel has no dependencies, floats, casts, indexing or closures. | code discipline | `AGENTS.md:42-46` | Lints and the translation itself; the table of what does not translate is prose | other tool; tauten | the full run by hand; `scripts/gate` checks only that the record is fresh | Charon or Aeneas fails, which a plain build does not show | `AGENTS.md:92-108` |
| TYM-G84 | Stage crates do not depend on each other, and only the engine joins them. | architecture boundary | `AGENTS.md:47` | Component table in the tauten configuration | tauten | `scripts/gate`, by hand before landing | A tauten finding | `tauten.v2.toml` |
| TYM-G85 | Each outside crate is listed for the component that uses it. | architecture boundary | `AGENTS.md:78` | TAU-M004 | tauten | `scripts/gate`, by hand before landing | A tauten finding | `tauten.v2.toml:8` |
| TYM-G86 | Functions, files and types stay under size budgets, and no exception file is added. | code discipline | `AGENTS.md:88-90` | Structure budgets | tauten | `scripts/gate`, by hand before landing | A tauten finding | `tauten.v2.toml:160` |
| TYM-G87 | A lint is silenced only with a reason, and never in the kernel. | code discipline | `AGENTS.md:60` | Lints denied as warnings | other tool | `scripts/gate`, by hand before landing | A clippy error | `Cargo.toml`; `scripts/gate:53` |
| TYM-G88 | The translated Lean in the repository is the translation of the present Rust. | proof integrity | `proofs/gate.sh:4` | The proof gate translates again and compares; a record holds the digest of 75 inputs | own code `proofs/gate.sh` (76), `proofs/extract.sh` (97), `proofs/record.py` (176); tauten | the full run by hand; `scripts/gate` checks only that the record is fresh | The record is stale | `scripts/gate:71` |
| TYM-G89 | No theorem rests on an axiom beyond Lean's three standard ones. | proof integrity | `proofs/Audit.lean` | An audit in Lean | own code `proofs/Audit.lean` (182) | the full run by hand; `scripts/gate` checks only that the record is fresh | An axiom is named | `proofs/claims.json`; `proofs/Audit.lean` |
| TYM-G90 | A claim counts only if its theorem fails when the function is changed. | proof integrity | `proofs/Calibrate.lean:5` | 66 claims and 264 changes to the function, run inside Lean by a tauten module | tauten; own code `proofs/Calibrate.lean` (280) | the full run by hand; `scripts/gate` checks only that the record is fresh | A change that no theorem notices | `proofs/Calibrate.lean:2`; `proofs/claims.json` |
| TYM-G91 | A bounded model counts only with a pass, a probe that is reached and two mutants that fail. | proof integrity | `scripts/bounded:97-115` | A runner and a record checked offline, with a self-test | own code `scripts/bounded` (718) | the full run by hand; `scripts/gate` checks only that the record is fresh | A model with nothing behind it is refused | `scripts/gate:73` |
| TYM-G92 | The decimal writer is exact for every value it can print. | arithmetic exactness | `crates/tympan-export/src/decimal.rs:125` | A test over the full range, ignored in the gate and run by the proof script | own code `crates/tympan-export/src/decimal.rs` (162) | by hand; no gate runs it | A coordinate that reads back as another | `scripts/proofs:32` |
| TYM-G93 | Dependencies have allowed licences, one version each, and no known advisory. | supply chain and licence | `deny.toml` | `cargo deny`, offline | other tool | `scripts/gate`, by hand before landing | A denied crate | `scripts/gate:51` |
| TYM-G94 | Each outside asset comes with its licence and a line in the notice file. | supply chain and licence | `AGENTS.md:63` | None found for assets in the repository; the release script gathers notices of linked crates | own code `scripts/release.py` (533) | a reviewer, by rule | An asset without a licence | `scripts/release.py:310`; `NOTICE.md` |
| TYM-G95 | The installer writes one file, and only after the digest matches. | build and release integrity | `install.sh` | Tests against a local release host | own code `scripts/test_release.py` (172), `install.sh` (120) | `scripts/gate`, by hand before landing | A wrong archive is installed | `scripts/gate:75` |
| TYM-G96 | The release binary is static and runs in eight Linux distributions. | build and release integrity | `scripts/release.py:388` | The release script runs it in containers | own code `scripts/release.py` (533) | `scripts/release.py`, by hand, before a release | A distribution that cannot run it | `scripts/release.py:217`; `scripts/release.py:388` |
| TYM-G97 | A release comes from a clean tree with a passed gate, and a published tag is never moved. | build and release integrity | `scripts/release.py:444` | The release script | own code `scripts/release.py` (533) | `scripts/release.py`, by hand, before a release | The release stops | `scripts/release.py:240`; `scripts/release.py:444` |
| TYM-G98 | Every RFC has complete front matter and is in the index. | process rule | `docs/rfcs/README.md` | A script with a self-test | own code `scripts/rfc_frontmatter.py` (104) | `scripts/gate`, by hand before landing | A missing field | `scripts/gate:77` |
| TYM-G99 | A change to what is drawn shows renders before and after, at 1x and 2x. | review required by rule | `AGENTS.md:52-53` | Pull request template | none | a reviewer, by rule | A change of look nobody saw | `.github/PULL_REQUEST_TEMPLATE.md` |
| TYM-G100 | A rendering defect is closed only with a fixture that reproduces it. | review required by rule | `AGENTS.md:52` | Convention and review | none | a reviewer, by rule | The defect comes back | `AGENTS.md:52` |
| TYM-G101 | Figures, fixtures and documents use invented subjects, with no local paths. | process rule | `AGENTS.md:58` | None; review | none | a reviewer, by rule | A private name in a fixture | `AGENTS.md:58` |
| TYM-G102 | An agent never records a proposal as the owner's answer, and never removes a feature on its own. | process rule | `AGENTS.md:123-128` | None; convention | none | nobody | A decision the owner did not make | `AGENTS.md:123-128` |
| TYM-G103 | Documents, catalogue and changelog change together with behaviour. | documentation truth | `AGENTS.md:65-66` | Partly the guide and schema tests; the rest is review | none | a reviewer, by rule | Prose that the code contradicts | `docs/foundation/world-charter.md:253-272`; tympan-dev/tympan#535 |

## 3. Needs without machinery

| ID | Need | Asked for where | Check that would catch it, according to the source | Known machinery in this workspace that addresses it |
|---|---|---|---|---|
| TYM-N01 | Every item of the source is painted, with its words, hue, sign and fill. | tympan-dev/tympan#543 | A test that removes one item's paint and sees the run refused; the check in `covered.rs` in the other direction | none; `covered.rs` covers paint to item only |
| TYM-N02 | Two lines that meet at one port do not read as one line. | tympan-dev/tympan#542 | A kernel rule with its proof | none; the relational model has the rule and the code has not |
| TYM-N03 | Two items with the same words can be told apart, or are refused. | tympan-dev/tympan#544 | A test for the behaviour chosen | none |
| TYM-N04 | A zone's backdrop is held to a checked item, so that a fault of a zone can fail a figure. | tympan-dev/tympan#503, tympan-dev/tympan#461, tympan-dev/tympan#462 | A theorem over the whole scene in both directions, with a mutant; a detector for strangers inside a zone | none |
| TYM-N05 | Every relation the source declares can be read from the finished picture alone. | tympan-dev/tympan#506; `docs/foundation/world-charter.md:125-128` | Property tests that take the drawing without names, decode members, ends, order and values, and compare them with the source | none |
| TYM-N06 | What is painted, checked and written fits one model: no paint without a checked item, no write without a passing report. | tympan-dev/tympan#539 | A structural model, with replay of what it finds | none |
| TYM-N07 | `fix` and `arrange` run twice equal one run. | tympan-dev/tympan#537; `docs/foundation/world-charter.md:229` | A test over the corpus that runs each twice and compares the source | none |
| TYM-N08 | The tool draws every figure of a stated class up to a stated size, or refuses it with a listed code. | tympan-dev/tympan#518 | A generator of the class, fed to the binary | the audit's generator measures soundness and not acceptance (`tests/audit/tests/support/generate.rs`) |
| TYM-N09 | Every view can stand in every cell, or the refused pairs are listed. | tympan-dev/tympan#516, tympan-dev/tympan#538, tympan-dev/tympan#515 | A small model that lists views and cells and looks for a refused pair, replayed on the binary | none |
| TYM-N10 | A small edit moves little: what moves is measured, then bounded. | tympan-dev/tympan#513, tympan-dev/tympan#464 | A measure over pairs of sources, then a bound in the gate | `crates/tympan-engine/tests/stability.rs` holds single cases |
| TYM-N11 | The order of declarations does not change the figure. | tympan-dev/tympan#512 | Property tests that permute declarations and compare scenes and bytes | none |
| TYM-N12 | A theorem counts only when production code calls the function it is about. | tympan-dev/tympan#505 | A check in the gate that walks from production code to each proved function, with a planted dead function | unknown; the search for callers in tauten was not read here |
| TYM-N13 | Every finding names its place in the source. | tympan-dev/tympan#508 | A test over every fixture of a finding that no place is missing | none; `grep -rn 'location: None' crates/*/src` gives 16 lines |
| TYM-N14 | A label sits nearer to its own line than to any other. | tympan-dev/tympan#504 | A kernel theorem, after a search of generated figures for a witness | none |
| TYM-N15 | The look of a kit is checked: whole pixels at 1x and 2x, weight of strokes, distance of hues under colour blindness, rhythm of gaps. | tympan-dev/tympan#494; `docs/foundation/look/REPORT.md:371-387` | Checks on a kit, with the numbers of the review | partly `crates/tympan-kit/tests/kit.rs`, for the built-in kit only |
| TYM-N16 | One SVG is crisp at 1x, 2x and 3x in a browser. | tympan-dev/tympan#487 | A test on the geometry of every gallery figure | none |
| TYM-N17 | A figure is set again for the width and type size of its host, and is checked there. | tympan-dev/tympan#507 | unknown; the issue names a protocol between host and tool | `print_size_holds`, used by frisket |
| TYM-N18 | The reading names everything that is drawn and carries meaning. | tympan-dev/tympan#466 | A test that fails when a kind of item has no words | none |
| TYM-N19 | The audit runs over other seeds as a routine. | tympan-dev/tympan#298 | One command over a range of seeds that goes on past a failure; not part of the gate | `AUDIT_SEED` is read by the audit; runs are by hand |
| TYM-N20 | It is shown that the gate catches a stale render, and every committed image is covered by a test or has a reason. | tympan-dev/tympan#101 | Change one kit value by a pixel, see the gate fail; list images no test looks at | `crates/tympan/tests/gallery.rs` covers the gallery |
| TYM-N21 | A figure, kit and report written today still work in a year, or the tool says what to change. | tympan-dev/tympan#100 | A corpus of old files in the gate that fails on an unrecorded difference | tauten's lock of serialised types covers shape and not meaning |
| TYM-N22 | A change of toolchain or crate does not move a pixel unseen. | tympan-dev/tympan#99 | A byte comparison of the gallery renders after each update | `scripts/release.py compare A B` compares two binaries |
| TYM-N23 | The gate runs on every change, and `main` needs its result. | tympan-dev/tympan#31 | A build server with a required status | `ci-infra` runs gates for other projects |
| TYM-N24 | Output bytes are the same on ARM and macOS, or the promise says where it holds. | tympan-dev/tympan#333 | How a release is qualified on a platform the gate does not run on is an open question there | none; PNG bytes are promised only for Linux x86_64 (`docs/rfcs/2026-12-23-architecture.md:131-133`) |
| TYM-N25 | The rules for curves also hold at a line's own ends. | tympan-dev/tympan#532 | The rules that `docs/spec/kernel.md:107-119` says are left out | none |
| TYM-N26 | The ports stated by a custom shape are used, or refused. | tympan-dev/tympan#525, tympan-dev/tympan#453 | A fixture, and no exceptions left in `every_key` | none |
| TYM-N27 | A model describes the program that ships. | tympan-dev/tympan#536 | unknown; the issue asks whether the model is deleted or rewritten | none |
| TYM-N28 | Statements in documents and messages agree with the code. | tympan-dev/tympan#535 | The issue corrects eight by hand; no check is named | none |
| TYM-N29 | A warning that nobody can act on does not appear. | tympan-dev/tympan#514 | A count over the gallery of warnings that say no cure was found | none |
| TYM-N30 | The checker runs on figures it did not draw. | tympan-dev/tympan#43 | Read rectangles from a foreign SVG and run the kernel | none |
| TYM-N31 | Every MCP tool has a schema for its output. | tympan-dev/tympan#511 | A schema in the list of tools, and replies tested against it | `crates/tympan/tests/schema.rs` does this for reports and sources |
| TYM-N32 | Places and findings can be read from a pipe, one JSON object on a line. | tympan-dev/tympan#509 | unknown | unknown |
| TYM-N33 | A failing figure can be seen, marked as failing. | tympan-dev/tympan#510 | unknown | none |
| TYM-N34 | One model of content gives several views by filter, collapse, focus and change. | tympan-dev/tympan#517 | unknown | none |
| TYM-N35 | Right-to-left and East Asian text is set. | tympan-dev/tympan#45 | none stated; today a missing glyph is an error | none |
| TYM-N36 | A figure as PDF, and colours beyond the common gamut. | tympan-dev/tympan#46 | none stated | none |
| TYM-N37 | Theorem T7 of the founding RFC. | tympan-dev/tympan#2 | A proof | none |
| TYM-N38 | New tauten findings for uses through a re-export have a way out. | tympan-dev/tympan#545 | A switch between strict and lenient, or a rule that follows re-exports, in tauten | tauten TAU-M002 |
| TYM-N39 | The Alloy model of the perceptual laws is run by something. | `docs/rfcs/2026-12-31-tympan-model-and-completeness-basis.md:274-278` | Mutants and probes as in `scripts/bounded` | `scripts/bounded`, which does not look at `models/` |
| TYM-N40 | Proved code that is dead is found. | `docs/rfcs/2026-12-31-tympan-model-and-completeness-basis.md:293` | The source says that no mechanical check prevents it | see tympan-dev/tympan#505 |
| TYM-N41 | The benchmark of briefs has a result, and its blind reader is measured against the owner's marks. | `benchmark/README.md:3-8` | 90 % of warned figures cured and under 5 % false alarms on the held-out third (`docs/spec/reading.md:8-15`) | `benchmark/run`, not run to a result |
| TYM-N42 | Whether a figure is clear or beautiful. | `docs/rfcs/2026-12-23-architecture.md:68` | "Not checkable. The gallery review is a human judgement" | none |

## 4. Faults found that no existing check caught

Each was reported `ok`, or drawn wrongly, by a build that passed its gate. Rows say where an audit added later, or run with another seed, found the fault. All are closed unless marked open.

| ID | Fault | Issue | Check that would have caught it, according to the issue | Evidence |
|---|---|---|---|---|
| TYM-F01 | A heading symbol was not an item of the checked scene, so lines ran over it. | tympan-dev/tympan#75 | An overlap detector that reads the SVG's own geometry (`tests/audit`) found it | the issue |
| TYM-F02 | Ink that touches with no gap passed, because rectangles are half-open. | tympan-dev/tympan#76 | An overlap detector that reads the SVG's own geometry (`tests/audit`) found it; the issue wants closed rectangles or a least gap in the kernel | the issue |
| TYM-F03 | Two lines of one label overlapped. | tympan-dev/tympan#77, tympan-dev/tympan#287, tympan-dev/tympan#301 | An overlap detector that reads the SVG's own geometry (`tests/audit`) found it; two of the three with other seeds | the issue |
| TYM-F04 | An arrowhead covered the bend of its own line at a small width or under a heavy stroke. | tympan-dev/tympan#78, tympan-dev/tympan#305 | An overlap detector that reads the SVG's own geometry (`tests/audit`) found it | the issue |
| TYM-F05 | Boxes and labels were drawn on the border of their container. | tympan-dev/tympan#82 | An overlap detector that reads the SVG's own geometry (`tests/audit`) found it | the issue |
| TYM-F06 | A symbol crossed the border of its box in a narrow file. | tympan-dev/tympan#104 | An overlap detector that reads the SVG's own geometry (`tests/audit`) found it, in one of 4,000 generated figures | the issue |
| TYM-F07 | An edge label moved into a foreign container passed. | tympan-dev/tympan#118 | The audit with another seed and 50,000 figures | the issue |
| TYM-F08 | A kit without side padding set a symbol against its words. | tympan-dev/tympan#208 | The audit of generated kits, which kept its padding at 2 or more until the repair | the issue |
| TYM-F09 | A round corner was drawn across words. | tympan-dev/tympan#215 | unknown; the issue says the checker takes the inside of a border for a rectangle | the issue |
| TYM-F10 | Edges of one trunk drew a head on another's start. | tympan-dev/tympan#278, tympan-dev/tympan#302, tympan-dev/tympan#303, tympan-dev/tympan#304 | The kernel rule and the audit had the same exemption, so neither saw it; other seeds found three of the four | the issue |
| TYM-F11 | A container's symbol met a child box under an odd kit. | tympan-dev/tympan#288 | The audit with another seed | the issue |
| TYM-F12 | An edit that does not touch a line moved the line, or moved boxes it does not name. | tympan-dev/tympan#109, tympan-dev/tympan#110, tympan-dev/tympan#115 | No check is named; #109 was found by hand, #115 while a figure was written from the guide | the issue |
| TYM-F13 | A return lane jogged between boxes and left its label far off. | tympan-dev/tympan#111 | unknown | the issue |
| TYM-F14 | A route ran in the title gap, against the title. | tympan-dev/tympan#123 | The figure as a fixture | the issue |
| TYM-F15 | The placer set words nearer to another line than to their own. | tympan-dev/tympan#274 | Met in a test figure | the issue |
| TYM-F16 | Running time was not bounded for some inputs (no detail here). | tympan-dev/tympan#79, tympan-dev/tympan#353 | A limit on time in the audit; its inputs were smaller than the case | the issue |
| TYM-F17 | The geometry report started a line at the wrong place. | tympan-dev/tympan#309 | A fixture with a head at each end | the issue |
| TYM-F18 | A dashed border had gaps when the figure was moved down. | tympan-dev/tympan#362 | Pixels of tables that were moved, committed and generated | the issue |
| TYM-F19 | A timeline bar too short for its words read as empty; a comparison of timelines did not work; words of a sequence frame crossed a bar. | tympan-dev/tympan#397, tympan-dev/tympan#398, tympan-dev/tympan#399, tympan-dev/tympan#400 | Tests over every sequence of the gallery, and fixtures | the issue |
| TYM-F20 | Shapes such as `document`, `pill` and `oval` refused lines that other boxes take. | tympan-dev/tympan#401, tympan-dev/tympan#402 | A class that crosses outlines with edges, according to the charter | `docs/foundation/world-charter.md:195-197` |
| TYM-F21 | Two identical edges passed without a finding. | tympan-dev/tympan#403 | A fixture for the finding and one for the near miss | the issue |
| TYM-F22 | A missing glyph was named one at a time. | tympan-dev/tympan#407 | unknown | the issue |
| TYM-F23 | Curves were not in the scene the kernel checks. | tympan-dev/tympan#430 | A fixture with a curve through a box, and the pixel audit | the issue |
| TYM-F24 | Notes of zones and callouts were accepted and not painted. | tympan-dev/tympan#440 | Found while every place that holds text was listed for tympan-dev/tympan#439; the two-way comparison of texts now covers it | the issue |
| TYM-F25 | The built-in kit broke the tool's own rules on corners and contrast. | tympan-dev/tympan#441, tympan-dev/tympan#442, tympan-dev/tympan#443 | The kit's defaults run through the tool's own rules | the issue |
| TYM-F26 | A box over several columns wrapped its words at the width of one. | tympan-dev/tympan#444 | The warning W034 showed it | the issue |
| TYM-F27 | A subtitle was left out of the size of the canvas. | tympan-dev/tympan#447 | Found during a refactoring | the issue |
| TYM-F28 | A negative fraction lost its sign. | tympan-dev/tympan#448 | Found by reading the code | the issue |
| TYM-F29 | A band hid the gridlines of a chart. | tympan-dev/tympan#449 | Found during a refactoring | the issue |
| TYM-F30 | Ticks fell between whole values; running words used column figures; a two-sided colour ramp was dark at both ends. | tympan-dev/tympan#490, tympan-dev/tympan#491, tympan-dev/tympan#522 | Fixtures | the issue |
| TYM-F31 | Keys were accepted and had no effect. | tympan-dev/tympan#463, tympan-dev/tympan#453 | A test through every key in every place; it now exists with nine exceptions. #453 is open | the issue |
| TYM-F32 | Two curves that run together passed as a crossing; the theorem said less than the comments. | tympan-dev/tympan#523 | A theorem about the angle along the curves, with this pair as mutant and fixture | the issue |
| TYM-F33 | The plan wrote the title twice and lost the subtitle. | tympan-dev/tympan#528 | Those figures as fixtures | the issue |
| TYM-F34 | Without paper, the halo of a point cut through the panel under it. | tympan-dev/tympan#529 | The audit found it on a new gallery figure | the issue |
| TYM-F35 | Open: a zone drawn round a stranger, and a zone that hides another, pass. | tympan-dev/tympan#461, tympan-dev/tympan#462 | A theorem for the whole scene, in both directions, with a mutant | the issue |
| TYM-F36 | Open: two edges that meet at one port pass and read as one line. | tympan-dev/tympan#542 | A kernel rule; the relational model has it | the issue |
| TYM-F37 | Open: two boxes with the same words pass. | tympan-dev/tympan#544 | A test for the behaviour chosen | the issue |
| TYM-F38 | Open: an arranged child stands level with its parent, and an inserted step lands last. | tympan-dev/tympan#464 | none named | the issue |

## 5. Stated wishes about the tooling itself

- "`cargo clippy` and `cargo test` accept code that Charon and Aeneas cannot use." (`AGENTS.md:94`). The list of what fails is a table kept by hand (`AGENTS.md:97-104`).
- "Never weaken a theorem, a mutant or a test to pass; say what is proved and what is only tested" (`AGENTS.md:45-46`).
- "There is no ratchet, and none is added" (`AGENTS.md:88`).
- "never self-confessing flags" in negative controls of a model (`docs/rfcs/2026-12-31-tympan-model-and-completeness-basis.md:274-278`).
- "No mechanical check prevents proved dead code" (`docs/rfcs/2026-12-31-tympan-model-and-completeness-basis.md:293`). Issue title: "A theorem counts only when production calls the function it is about" (tympan-dev/tympan#505).
- On the bounded models: "Ask of each: which defect did it catch? Drop those with no answer" (`docs/foundation/review/REPORT.md:769`).
- "State these on the README beside 'proved'", of what the proofs do not cover (`docs/foundation/review/REPORT.md:766`).
- "`ok` must mean 'you need not look'" (`docs/foundation/review/REPORT.md:643`).
- "Nothing is accepted and ignored" (`docs/foundation/review/REPORT.md:650`).
- "Structural, for a model" and "Numbers, not for Alloy": each planned check in the charter is split this way, and a counterexample of the model is replayed on the binary (`docs/foundation/world-charter.md:118-121`, `:180-182`).
- The charter says of its own planned check that it is "expected to fail on zones until `#503`" (`docs/foundation/world-charter.md:118-119`).
- Issue title: "Running `fix` or `arrange` twice changes nothing more" (tympan-dev/tympan#537). The charter wants this as a test and says "Property tests on the shipped binary, not Alloy" (`docs/foundation/world-charter.md:231`).
- The audit with other seeds "is not part of `scripts/gate`: the gate stays as long as it is" (tympan-dev/tympan#298).
- Code that reads through a re-export gives 16 new TAU-M002 findings on tauten's unreleased main (tympan-dev/tympan#545).

## 6. Seams

| Other side | What passes | What checks it today |
|---|---|---|
| frisket | `tympan-kernel`, `-model`, `-kit`, `-text` and `-engine` as crates, pinned by git tag `v0.12.2`; finished drawings; the proved test of print size | Tests in frisket compare each mark of a gallery figure in a PDF with the SVG. No test in Tympan runs frisket |
| Markdown pages and GitHub | Pairs of images and a picture block with a digest | `md check` reports missing, stale and foreign images; nothing checks how the host scales them (`docs/foundation/world-charter.md:61`) |
| Agents, over MCP or the command line | Reports in JSON, a guide, schemas | `crates/tympan/tests/mcp.rs`, `schema.rs`, `guide.rs`; output schemas for MCP tools are wanted (tympan-dev/tympan#511) |
| Drawing apps | A drawing plan (draft schema) | `tests/audit/tests/plan.rs` rebuilds the picture; nothing checks what an app draws |
| The project website | Renders, version numbers, claim counts, the installer | A check in the website's own build compares version and claim strings (`website/build.py`, line 413, in `tympan-dev/tympan-dev.github.io` at `fd33840`) |
| tauten | Container images v2.10.0 for the check and for the proofs; library constructs; a Lean module for calibration | The version is pinned in `Cargo.toml` and `scripts/tauten-check`; a planned change is tracked in tympan-dev/tympan#545 |
| Charon, Aeneas, Lean | Translation and proof | Trusted; listed in `proofs/TRUST.md` |
| HarfRust, skrifa, zeno, png | Shaping, outlines, pixels, files | Golden files and the pixel audit |
| D2 and Typst | Baselines in the gallery | Kept as pictures; not compared by a rule |

**Scripts held as copies in tympan and frisket** (from `wc -l` and `diff` on both pinned commits; "changed" counts the `<` and `>` lines):

| File | Lines in tympan | Lines in frisket | Changed |
|---|---|---|---|
| `scripts/bounded` | 718 | 718 | 30 |
| `scripts/proofs` | 81 | 76 | 17 |
| `scripts/tauten-check` | 52 | 48 | 8 |
| `scripts/rfc_frontmatter.py` | 104 | 97 | 23 |
| `scripts/labels.sh` | 25 | 22 | 7 |
| `scripts/gate` | 85 | 28 | 73 |
| `proofs/record.py` | 176 | 176 | 6 |
| `proofs/gate.sh` | 76 | 67 | 23 |
| `proofs/extract.sh` | 97 | 97 | 0 |
| `proofs/refresh.sh` | 26 | 26 | 2 |
| `proofs/Audit.lean` | 182 | 182 | 0 |
| `spec/Dockerfile.bounded` | 33 | 33 | 0 |
| `clippy.toml` | 54 | 53 | 3 |
| `deny.toml` | 28 | 33 | 13 |

Nothing compares the copies. The differences in `scripts/bounded` are names, the prefix of environment variables and file names in the self-test.

## 7. What the front end changes

Tympan has no keys, focus or live screen, so there is no key map. The guarantees are about a still picture and about reports.

| What the person sees | Held by | Rows |
|---|---|---|
| Nothing overlaps or is cut off | Proof over the scene; test against the finished picture | TYM-G01 to TYM-G08, TYM-G16, TYM-G19 |
| Strokes are whole pixels in PNG | Proof of snapping; test against pixels | TYM-G11, TYM-G44 |
| SVG is crisp at 1x to 3x | Nothing; wanted | TYM-N16 |
| Contrast in each theme | Test of the kit; check in each run | TYM-G50, TYM-G51 |
| Colours apart for colour-blind readers | Test, built-in kit only; not checked for each figure (`docs/foundation/world-charter.md:302-303`) | TYM-G52 |
| Type large enough where shown | Check in each run at the stated width | TYM-G53 |
| Alignment, centring, baselines | Test over the corpus | TYM-G46 |
| The look as a whole | A person; the benchmark has no result | TYM-G56, TYM-N42 |
| Themes and frames do not move things | Test against scenes and pixels | TYM-G48, TYM-G49 |
| Words in the report are the words drawn | Test over the corpus | TYM-G74 |
| Text for a screen reader | `md` needs an `alt` or a title; no other check found | none |

There is no file or test named for a look-plate or a key canon (`grep -rni 'look-plate\|key canon'` finds none).

## 8. Machinery list

| Machinery | Path | Lines | Guarantees served | Runs when |
|---|---|---|---|---|
| Writes of output files | `crates/tympan/src/files.rs` | 396 | TYM-G31, TYM-G34 | each run |
| Proofs over the translated kernel | `proofs/Proofs` | 23396 | TYM-G01, TYM-G02, TYM-G03, TYM-G04, TYM-G05, TYM-G06, TYM-G07, TYM-G08, TYM-G09, TYM-G10, TYM-G11, TYM-G12, TYM-G13, TYM-G14, TYM-G15 | hand; record read by the gate |
| Mutants inside Lean | `proofs/Calibrate.lean` | 280 | TYM-G01, TYM-G02, TYM-G03, TYM-G04, TYM-G05, TYM-G06, TYM-G07, TYM-G08, TYM-G09, TYM-G10, TYM-G11, TYM-G12, TYM-G13, TYM-G14, TYM-G15, TYM-G90 | hand |
| Axiom audit | `proofs/Audit.lean` | 182 | TYM-G89 | hand |
| Proof runner and record | `proofs/record.py` | 176 | TYM-G88 | hand and gate |
| Proof gate, with drift test | `proofs/gate.sh` | 76 | TYM-G88 | hand |
| Translation script | `proofs/extract.sh` | 97 | TYM-G88 | hand |
| Entry to the proofs | `scripts/proofs` | 81 | every row with Lean | hand and gate |
| Runner and record of bounded models | `scripts/bounded` | 718 | TYM-G91 | hand and gate |
| Runner of tauten in a container | `scripts/tauten-check` | 52 | every row whose owner is tauten and that the gate runs | gate |
| Overlap detector | `tests/audit/tests/support/overlap.rs` | 1901 | TYM-G03, TYM-G16 | gate |
| SVG reader for the audit | `tests/audit/tests/support/svg.rs` | 901 | TYM-G16 | gate |
| Generator of figures | `tests/audit/tests/support/generate.rs` | 481 | TYM-G16 | gate |
| Runner with limits | `tests/audit/tests/support/run.rs` | 139 | TYM-G37, TYM-G38 | gate |
| Soundness audit | `tests/audit/tests/soundness.rs` | 859 | TYM-G16 | gate |
| Pixel audit | `tests/audit/tests/pixels.rs` | 1654 | TYM-G19 | gate |
| Rebuild from the plan | `tests/audit/tests/plan.rs` | 1210 | TYM-G76 | gate |
| Comparison of words | `tests/audit/tests/texts.rs` | 856 | TYM-G74 | gate |
| Hostile input | `tests/audit/tests/hostile.rs` | 746 | TYM-G37, TYM-G38 | gate |
| Dashed borders | `tests/audit/tests/borders.rs` | 421 | TYM-G45 | gate |
| Odd kits | `tests/audit/tests/kits.rs` | 382 | TYM-G21 | gate |
| Transparent pictures | `tests/audit/tests/bare.rs` | 311 | TYM-G47 | gate |
| Themes | `tests/audit/tests/themes.rs` | 189 | TYM-G48 | gate |
| Frames | `tests/audit/tests/frames.rs` | 146 | TYM-G49 | gate |
| Baselines and centring | `tests/audit/tests/standing.rs` | 212 | TYM-G46 | gate |
| Determinism | `tests/audit/tests/determinism.rs` | 129 | TYM-G24 | gate |
| Paint inside checked items | `crates/tympan-engine/src/covered.rs` | 452 | TYM-G18 | each run |
| Every key | `crates/tympan-engine/tests/every_key.rs` | 169 | TYM-G29 | gate |
| Kernel oracle | `crates/tympan-kernel/tests/check_props.rs` | 370 | TYM-G09 | gate |
| Route oracle | `crates/tympan-kernel/tests/route_props.rs` | 1107 | TYM-G06 | gate |
| Gallery digests | `crates/tympan/tests/gallery.rs` | 581 | TYM-G42 | gate |
| Schema against reader | `crates/tympan/tests/schema.rs` | 574 | TYM-G73 | gate |
| Guide runner | `crates/tympan/tests/guide.rs` | 318 | TYM-G77, TYM-G78 | gate |
| Record of reading rules | `scripts/check_reading_record.py` | 148 | TYM-G55 | gate |
| RFC front matter | `scripts/rfc_frontmatter.py` | 104 | TYM-G98 | gate |
| Release script | `scripts/release.py` | 533 | TYM-G26, TYM-G27, TYM-G94, TYM-G96, TYM-G97 | release, by hand |
| Installer tests | `scripts/test_release.py` | 172 | TYM-G95 | gate |
| Benchmark of briefs | `benchmark/run` | 376 | TYM-G56 | hand |
| Perceptual model and its calibration | `models/relational` | 872 | TYM-G63 | hand; no gate |
| TLA+ and Alloy models | `spec` | 1578 | TYM-G49, TYM-G58, TYM-G59, TYM-G60, TYM-G61, TYM-G62, TYM-G64 | hand; record read by the gate |
| Gate | `scripts/gate` | 85 | every row that the gate runs | hand |

Tauten constructs in use (from `grep` over `crates/`): 23 `#[tauten::pure]`, 8 `refined`, 5 `startup`, 3 `persisted`, 3 `ensures`, 1 `requires`; the read and write capabilities in the command crate. No use of `must_finish` was found. Tauten rules named in the repository: TAU-E001, TAU-S050, TAU-S051, TAU-P001, TAU-P002, TAU-M002, TAU-M004, TAU-R006, TAU-H001.

Not found: a property-test or fuzzing library (generators are written by hand), a concurrency explorer, a budget on speed apart from the limits of the hostile audit, mutation testing of the Rust code, signed receipts.

## 9. Unknown

| What | What would settle it |
|---|---|
| Whether the gate passes at this commit | A run of `scripts/gate` |
| Whether the bounded models and the Lean proofs pass today | `scripts/bounded run` and `scripts/proofs` |
| Whether each of the 66 proved functions is called by production code | The check asked for in tympan-dev/tympan#505 |
| How long the gate takes | A timed run |
| Whether the calibration of `models/relational` was ever run on the present file | A record; none is kept |
| Which committed images no test covers | The list asked for in tympan-dev/tympan#101 |
| Why `proofs/README.md` and `proofs/TRUST.md` say 29 claims where `proofs/claims.json` holds 66 | The owner of the text |
| Whether any bounded model caught a fault in the code | Its history; no issue read here says so |
