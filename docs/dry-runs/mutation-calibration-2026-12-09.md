# Test-suite mutation calibration (#126, step 1)

This is a **measurement checkpoint**, not a release gate or an accepted RFC. The evidence is about Cargo package tests noticing a mutation. None of these numbers measures Lean theorem calibration, the number of bugs in shipped binaries, or the quality of an adopter’s whole workspace suite.

## Inputs and measurement

| Disposable checkout | Commit | Changed crate |
|---|---|---|
| Strop | `ef777130e9dd01459340cbc48e6faae5d98bce07` | `strop-kernel` |
| Gripsack | `c4916bc4c1fd182f8df8cc4600d87c52401cd621` | `gripsack-kernel` |
| tauten | `e0cd58bad07f7192db22670cc6560ae90c88be83` | `tauten-check` |

AMD Ryzen 9 9950X3D, 32 logical CPUs, Linux `6.18.58.1-microsoft-standard-WSL2`. Standalone Docker container from existing local image `sha256:ecc680fe8e4c6d40a2eed9ec51cbd0495bc90b6c7be1096779176b4903a3b54e`; Alpine x86_64-musl, rustc 1.98.0 (`88d9e12ae`), cargo 1.98.0 (`797e8a9bc`), `cargo install --locked cargo-mutants@27.1.0`. No tools image was built. CPU quota `400000/100000`, memory and memory+swap limit 6442450944 bytes. `CARGO_TARGET_DIR` unset; each parallel worker builds its own copy. `CARGO_BUILD_JOBS=1`, `RUST_TEST_THREADS=1`, cargo-mutants jobserver capped at four. Tests use `Cargo.lock` and the prepared offline Cargo registry/git cache; neither network nor tool installation is timed. Cases run sequentially. No screening out slow or failing mutants.

**Verdicts only.** These runs overlapped #135 and other heavy builds. Their wall time, CPU use and per-site durations have been discarded. The one-minute host load exceeded 90 on 32 logical CPUs. The data can tell us which tests failed or survived, not how much a lane costs or what timeout to set. Under the owner's reduced scope there is no cold/warm matrix. Use CI history first; at most one local observation per selection on one crate, alone on the machine. At pickup, other projects were running proofs; no local mutation job was started.

**Reproduce selection:** in each checkout, `cargo mutants -p PACKAGE --list --json` gives the full inventory. Commands used `--no-shuffle --cargo-arg=--locked --jobserver-tasks=4`. For the changed-line pair, use `--in-place --in-diff PATCH --timeout 20` on a disposable checkout only. The synthetic base had one extra leading space on a production expression; the right-hand side of the unified diff is exactly the pinned source. The three expressions are the final `best` in `boundary::deepest`, the return expression in `cooldown::replace`, and the boolean expression in `scan::Range::contains`. There are no other changes in these runs. This probes the selection, not the frequency of such diffs in real PRs.

## Cost by selection: what the available evidence supports

For **one crate** (`tauten-check`), use Tauten's successful Actions gate history as a reference, not the concurrent pilot. The [PR gate log at `83bf2ef4`](https://github.com/tauten-dev/tauten/actions/runs/47478841978) shows 223 + 62 scanner sites taking about 39 + 14 min. Over the last nine successful PR gates the scanner stage took **tens of minutes** (median 24 min, range 21–68 min); the scanner files covered changed between these runs. The RC runs the same gate selections; sharding is not a separate measured saving. This is neither a full crate run nor a threshold for adopters.

| Selection on `tauten-check` | What ran / what is known about cost |
|---|---|
| Changed production line / tests-only diff | 7 selected for the positive line probe; 0 selected for the tests-only change. No uncontended duration. Selecting nothing is not zero-cost qualification. |
| Changed crate | 1,468 listed sites; not timed. Discovery is not execution and a site count does not predict test duration. |
| Full sharded | No valid per-shard or end-to-end timing. Do not divide a serial time by the shard count. |
| RC scanner scope | CI history above: tens of minutes, not a whole-crate campaign. The two RC selections at this calibration pin are 223 + 64 sites. |

## Scope and keys

The draft key is `(package, workspace-relative file, enclosing function, operation description)`, dropping *only* the `:line:column:` between the filename and description in the tool’s `name`. A collision means two or more generated sites have this key. These are **listed** sites, before compilation, not surviving mutants.

| Package | Sites | Distinct keys | Keys shared by ≥2 sites | Sites under shared keys |
|---|---:|---:|---:|---:|
| strop-kernel | 1,031 | 703 | 177 | 505 |
| gripsack-kernel | 1,513 | 1,240 | 177 | 450 |
| tauten-check | 1,468 | 1,171 | 128 | 425 |

This last inventory spans the entire crate; tauten’s **scanner gate** does not. Its two selections are the four `--file` filters and the separate `proofs/inputs.rs --re` filter in `scripts/gate`, with `.cargo/mutants.toml` applied to both. Strop's proposed interim release lane is `strop-kernel` + `strop-bridge` ([strop#527](https://github.com/stropdev/strop/issues/527)). No equivalent public lane is assumed for Gripsack: the trial selects its kernel only. In all cases a mutant is tested against the package's Rust tests, not every reverse-dependent crate.

## Changed-line pilot

| Package (selected) | Observed result |
|---|---|
| strop-kernel (3) | All three missed, including `deepest → None`. |
| gripsack-kernel (5) | All five cooldown mutants missed, including the repeat with optimized tests. |
| tauten-check (7) | At a 20-second deadline the **unmutated tests** timed out twice (exit 4); no mutant outcome. The completed 180-second-deadline probe caught all seven. Neither probe establishes a default timeout. |

Completed RC selections: the Strop kernel + bridge run selected 1,075 sites: 836 caught, 190 missed, 19 unviable and 30 timed out. Those timeouts are not kills or evidence of nontermination. The two Tauten scanner selections judged 223 and 64 sites: 197 and 64 caught, 26 and 0 unviable, no misses or timeouts. The Gripsack RC container stopped before writing a final run record. Of 1,513 selected, 582 have individual outcomes: 383 caught, 135 missed, 41 unviable and 23 timed out. The other 931 are **unjudged**, not clean. The invocation has no observed exit code.

Strop: on the original package suite all three generated `deepest` body replacements survive. In a disposable copy, assert the depth for an explicit workspace root and a nonempty path; it is `Some(0)`. `--re 'deepest -> Option<usize> with None'` then passes its unmutated baseline and reports one caught mutant (`None` vs `Some(0)`). Change only that test to evaluate and discard the result: the same mutant survives; `--in-diff` of that test edit selects nothing and exits 0. An empty run is not evidence of a clean crate. This is a specific assertion for [strop#490](https://github.com/stropdev/strop/issues/490), not completion of that issue.

[Raw invocation ledger](mutation-calibration/runs.tsv) and [per-site observations](mutation-calibration/observations.tsv.gz): `gzip -dc observations.tsv.gz` gives TSV (invocation, tool observation, package, unmodified location-bearing name). `Listed` means discovery only. `runs.tsv` includes test optimization level, process exit, selected and observed counts, SHA-256 of the tool's original `outcomes.json` (or `--list --json` stdout), and exact argv. [The collector](mutation-calibration/collect.py) reads finished invocations without launching a test. Pass `--interrupted gripsack-rc-cold-0-all` to include the saved individual outcomes from the stopped container; its exit column explicitly says `interrupted`. Runs with a CLI error before selection have no mutant observations. `-` means unavailable or not applicable. Neither a timeout of the unmutated baseline nor zero selected counts as a pass. The selector, test source and package are project-owned; only observational data is committed here.

Gripsack: the host merges server cooldowns in `gripsack-host/src/net/http/request.rs` (inside `and_modify` on an existing host). A new unknown reset must replace an old known limit; it applies for the rest of the command rather than guessing an earlier expiry. On the kernel package suite at the pin, replacing `cooldown::replace` by `false` was missed. In a copy, one assertion for `(old_known, new_known, new_later) = (true, false, false)` kills that mutant. Discard the return value instead: the baseline passes, the named mutant survives and the diff of only that test selects nothing. This does **not** establish a defect in the original function or a gap in host integration tests. Proposed adopter issue (`tauten`): exercise this transition at the kernel boundary, also preserving an existing unknown cooldown and only extending a known one when the new deadline is later; link #126. The adopter owns the fixture, semantics and any equivalence rationale.

A selector surprise: `gripsack-strong` asked for `--re 'cooldown.rs.*with false'`; 27.1.0 actually selected ten sites. The named mutant was caught by the new assertion; **two other sites** were missed, so the *invocation* exited 2. All nine extras are struct field deletions in `converge.rs`. Use the recorded names, not a presumed selected set inferred from the filter or the exit code. Subsequent scoped controls include the relevant `--file` as well.

**Same-count swap, different keys.** `--file crates/gripsack-kernel/src/cooldown.rs` enumerated and ran all five sites in both variants. A checks the positive transition above. B checks two *different* observations: an existing unknown is retained against a new known limit (`false,true,false → false`), and a later known limit replaces an earlier one (`true,true,true → true`). All three inputs are reachable shapes of the host caller's `later` flag. A and B each caught three and missed two; no compile failures or timeouts. Both missed `&& → ||`. A missed the constant `true`, caught in B; B missed `delete !`, caught in A. The per-crate count **over the judged selection** stayed two, while the keyed multiset changed. Not a pair of full-workspace survivor counts. This control distinguishes a count from an identity without assuming every missed site is a real defect.

**Same-key swap.** In Strop’s `admission::same_resource`, three adjacent `&&` sites all have the same location-free key. Add only a unit test comparing an all-zero resource with another resource and asserting they differ. In A the second resource's `(root, root_incarnation, path, path_incarnation)` is `(0,1,1,1)`; in B it is `(1,1,1,0)`. This is tested with the complete package suite for each of the three generated `&& → ||` mutants. A: survivors at lines 19 and 20, caught at 18. B: survivors at 18 and 19, caught at 20. Both have exactly two copies of the same survivor key. Neither a count by crate **nor a count by location-free key** detects the swap. Requiring a uniquely identifiable site, or refusing ambiguous debt, would avoid accepting this swap; no proposed new matching rule was implemented or validated here.

**tauten positive/negative.** `scan::Range::contains`, `end` comparison `< → <=`: with the original suite the test `comment_starting_exactly_at_a_literal_end_is_a_comment` fails. The unmutated suite passes. In the copy, replace only its length assertion by reading and discarding the length. The same mutant now passes the whole `tauten-check` suite. `--in-diff` of that test-only line (in `src/scan.rs`, not a `tests/` directory) still selects zero. The filename alone does not make a test assertion a changed production line.

**Shift control and filter check.** Insert exactly one unrelated `// Calibration: unrelated line shift.` line at the top of `boundary.rs`, `cooldown.rs` or `scan.rs` respectively, relist the *whole package*, then restore. The entire key multiset was identical each time. In the edited files, all 25, 5 and 57 sites respectively moved down exactly one line; every other location was unchanged. This tests one benign edit per project, not stability across refactors or tool upgrades. The scanner release scope at this pin lists 223 + 64 sites, Strop's kernel plus bridge 1,075, Gripsack's selected kernel 1,513.

`cargo mutants -p gripsack-kernel --list --json --exclude-re '.*'` still listed the same nine `converge.rs` struct-field deletions. The pinned tool pushes `Genre::StructField` directly in `src/visit.rs::visit_expr_struct`; don't assume every `exclude_re` was applied. Separately, with `--no-config` we ran the `scan.rs::stronger` equality tie normally excluded by tauten: baseline passed and the mutant survived. It is **one reviewed equivalent**, not a newly missed defect; its justification remains in `.cargo/mutants.toml`. `exclude_re` is cheap for a small reviewed list, but doesn't rerun an excluded site to show it is *still* equivalent or even exists. Listing hundreds of unadjudicated sites as regex exclusions hides them from the suite; an aggregate threshold also missed both swap controls. These are concrete limits of a list-only recipe. No measured package was a core-tier package with hundreds of **reviewed** exceptions, so that adopter-maintenance cost is not a measurement here.
