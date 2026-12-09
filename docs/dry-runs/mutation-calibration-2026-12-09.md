# Test-suite mutation calibration (#126, step 1)

This is a **measurement checkpoint**, not a release gate or an accepted RFC. The evidence is about Cargo package tests noticing a mutation. None of these numbers measures Lean theorem calibration, the number of bugs in shipped binaries, or the quality of an adopter’s whole workspace suite.

## Inputs and measurement

| Disposable checkout | Commit | Changed crate |
|---|---|---|
| Strop | `ef777130e9dd01459340cbc48e6faae5d98bce07` | `strop-kernel` |
| Gripsack | `c4916bc4c1fd182f8df8cc4600d87c52401cd621` | `gripsack-kernel` |
| tauten | `e0cd58bad07f7192db22670cc6560ae90c88be83` | `tauten-check` |

AMD Ryzen 9 9950X3D, 32 logical CPUs, Linux `6.18.58.1-microsoft-standard-WSL2`. Standalone Docker container from existing local image `sha256:ecc680fe8e4c6d40a2eed9ec51cbd0495bc90b6c7be1096779176b4903a3b54e`; Alpine x86_64-musl, rustc 1.98.0 (`88d9e12ae`), cargo 1.98.0 (`797e8a9bc`), `cargo install --locked cargo-mutants@27.1.0`. No tools image was built. CPU quota `400000/100000`, memory and memory+swap limit 6442450944 bytes. `CARGO_TARGET_DIR` unset; each parallel worker builds its own copy. `CARGO_BUILD_JOBS=1`, `RUST_TEST_THREADS=1`, cargo-mutants jobserver capped at four. Tests use `Cargo.lock` and the prepared offline Cargo registry/git cache; neither network nor tool installation is timed. Cases run sequentially. No screening out slow or failing mutants.

**Cost definition.** Wall is monotonic elapsed time around the cargo-mutants invocation (includes selection, baseline, builds and tests). CPU-minutes are the change in the measurement container’s `cpu.stat:usage_usec` divided by 60 million, not wall × jobs. For a PR lane appended serially, the incremental critical path is the measured wall time; a lane overlapped with other gates need not add that much. No combined PR pipeline was timed. Each cell is one observation per cache condition, not a median or an upper bound. Cold means no target artifacts, **not** a cold machine or registry. A second in-place invocation has the same disposable checkout's own warm target; it reruns every selected mutant. Other sessions ran #135 and unrelated build/proof jobs on this host. The load average exceeded 90 during the timeout probe. Compare costs conditionally; don't infer speedups from small differences.

**Reproduce selection:** in each checkout, `cargo mutants -p PACKAGE --list --json` gives the full inventory. Commands used `--no-shuffle --cargo-arg=--locked --jobserver-tasks=4`. For the changed-line pair, use `--in-place --in-diff PATCH --timeout 20` on a disposable checkout only. The synthetic base had one extra leading space on a production expression; the right-hand side of the unified diff is exactly the pinned source. The three expressions are the final `best` in `boundary::deepest`, the return expression in `cooldown::replace`, and the boolean expression in `scan::Range::contains`. There are no other changes in these runs. This probes the selection, not the frequency of such diffs in real PRs.

## Scope and keys

The draft key is `(package, workspace-relative file, enclosing function, operation description)`, dropping *only* the `:line:column:` between the filename and description in the tool’s `name`. A collision means two or more generated sites have this key. These are **listed** sites, before compilation, not surviving mutants.

| Package | Sites | Distinct keys | Keys shared by ≥2 sites | Sites under shared keys |
|---|---:|---:|---:|---:|
| strop-kernel | 1,031 | 703 | 177 | 505 |
| gripsack-kernel | 1,513 | 1,240 | 177 | 450 |
| tauten-check | 1,468 | 1,171 | 128 | 425 |

This last inventory spans the entire crate; tauten’s **scanner gate** does not. Its two selections are the four `--file` filters and the separate `proofs/inputs.rs --re` filter in `scripts/gate`, with `.cargo/mutants.toml` applied to both. Strop's proposed interim release lane is `strop-kernel` + `strop-bridge` ([strop#527](https://github.com/stropdev/strop/issues/527)). No equivalent public lane is assumed for Gripsack: the trial selects its kernel only. In all cases a mutant is tested against the package's Rust tests, not every reverse-dependent crate.

## Changed-line pilot

| Package (selected) | Cold wall s / CPU min | Warm wall s / CPU min | Result |
|---|---:|---:|---|
| strop-kernel (3) | 6.86 / 0.12 | 4.82 / 0.08 | 3 missed in each, including `deepest → None` |
| gripsack-kernel (5) | 110.04 / 2.18 | 106.31 / 2.02 | All five cooldown mutants missed in each; unoptimized tests |
| tauten-check (7) | 95.50 / 2.71 | 20.92 / 0.33 | **Unmutated tests timed out at 20s**, exit 4 both times; no mutant outcome |

Strop: on the original package suite all three generated `deepest` body replacements survive. In a disposable copy, assert the depth for an explicit workspace root and a nonempty path; it is `Some(0)`. `--re 'deepest -> Option<usize> with None'` then passes its unmutated baseline and reports one caught mutant (`None` vs `Some(0)`). Change only that test to evaluate and discard the result: the same mutant survives; `--in-diff` of that test edit selects nothing and exits 0. An empty run is not evidence of a clean crate. This is a specific assertion for [strop#490](https://github.com/stropdev/strop/issues/490), not completion of that issue.

[Raw invocation ledger](mutation-calibration/runs.tsv) and [per-site observations](mutation-calibration/observations.tsv.gz): `gzip -dc observations.tsv.gz` gives TSV (invocation, tool observation, package, unmodified location-bearing name, build and test seconds). `Listed` means discovery only. `runs.tsv` includes UTC start, raw elapsed and CPU seconds, one-minute host load at each end, test optimization level, process exit, selected and observed counts, SHA-256 of the tool's original `outcomes.json` (or `--list --json` stdout), and exact argv. `-` means unavailable or not applicable. Neither a timeout of the unmutated baseline nor zero selected counts as a pass. The selector, test source and package are project-owned; only observational data is committed here.
