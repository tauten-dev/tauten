---
rfc: "2027-01-01-every-lowering-of-indexing"
title: "deny_indexing sees every lowering of indexing"
status: accepted
implementation: partial
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/274"
milestone: "1 · Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: `deny_indexing` sees every lowering of indexing

## Summary

With `deny_indexing`, `TAU-U004` reported `v[i]` on a `Vec` and passed `s[i]` on a
slice or array, because rustc compiles the two differently. The driver now records
every indexing expression as a fact of its own, whichever way it is compiled, and the
rule reads only that fact. `deny_indexing` also works without `deny_panics`, where it
was silently ignored.

While testing this, a second wrong pass turned up that concerns every rule: rustc's
optimizations removed code from async bodies before the driver read them. The driver now
turns them off.

`assert!`, the inside of macros, and arithmetic stay as they are in this change. The owner
has since decided on each; see the [amendment](#amendment-of-1-january-2027-accepted-not-yet-implemented).

## Motivation

rustc turns an element access on a slice or array into a bounds check (an `Assert`
terminator in MIR). Everything else, such as `Vec`, maps and all ranges, becomes a call
of `Index::index` or `IndexMut::index_mut`. The rule looked at calls.

In `crates/tauten-driver/tests/panic_lowerings.rs`, on `main` at `7dc1825`, 12 of 38
functions that index are reported. An adopter that sets `deny_indexing` and describes
its baseline as "zero indexing" has had no check of its slices.

## Behaviour

```text
error[TAU-U004]: production item `app::pick` has a panicking path `index into slice` (1 site(s))
```

| Reported | Not reported |
|---|---|
| `s[i]`, `s[0]`, `&s[i]`, `s[i] = x` on a slice | `s.get(i)`, `s.get(a..b)`, iterators |
| `a[i]` on an array, also if the compiler could compute the index: `a[1 + 1]`, `a[LAST - 1]`, `let i = 0; a[i]` | `a[0]`, `a[LAST]` or `a[const { LAST - 1 }]` on an array, if in bounds |
| `v[i]`, `v[i] += x`, `map[&k]`, any other type with `Index` | patterns such as `[first, .., last]` |
| `x[a..b]`, `x[a..]` and `x[..]` on slices, arrays, `Vec`, `str` | the initializer of a `const` or `static` and `const { .. }` blocks, where a panic is a compile error |
| each step of `m[i][j]` and `b.rows[i][j]` | the inside of a macro, as before; its arguments are reported |
| through references, `Box`, `Rc`, or a type's own `Deref` | |
| in closures, `async fn` and `const fn` | |

What an existing project can notice:

- New `TAU-U004` findings, if it sets `deny_indexing`. They can be ratcheted.
- `deny_indexing = true` has an effect without `deny_panics = true`.
- Two panics that start at the same place, as in `x.unwrap().unwrap()` or `m[i][j]`,
  count as two. They counted as one, so a second could be added without the ratchet
  noticing. An existing ratchet entry may have to grow.
- The initializer of a `static` is no longer reported, like that of a `const`.
- The message says "has a panicking path" instead of "calls panicking path", and JSON
  has `index into <type>` as the `callee` of an indexing site.
- Findings of any rule in async bodies, in branches that are never taken because of a
  constant. They were missed, more of them with `-- --release`.
- Facts format 5. Facts of an older version are extracted again.

### Amendment of 1 January 2027 (accepted, not yet implemented)

The owner's answers change three rows of the table above. The table describes `main` until
the issue named here is done; then the row below replaces it.

| Superseded | Replaced by | Issue |
|---|---|---|
| `x[..]` is reported on slices, arrays, `Vec` and `str` | `x[..]` is not reported on slices, arrays, `Vec`, `String` and `str`. Ranges with a bound stay reported | [#347](https://github.com/tauten-dev/tauten/issues/347) |
| The inside of a macro is not reported | The inside of a macro defined in the same crate is reported. Other macros stay as they are | [#346](https://github.com/tauten-dev/tauten/issues/346) |
| `assert!`, `assert_eq!`, `assert_ne!` are not reported (they are not in the table; 2.1.0 left them out) | `deny_panics` reports them | [#345](https://github.com/tauten-dev/tauten/issues/345) |

## Proof obligations

- **Kernel, theorems and calibration:** none change. `ratchet_check` decides the
  counts as before.
- **Tested and unproved:** that every indexing expression becomes a fact, and which of
  them are in bounds. `proofs/TRUST.md` already names the driver's extraction as
  trusted, and `docs/RULES.md` lists what the rule does not see.

## Design

**One fact.** `ItemFacts::index_sites` holds the kind of value indexed, whether the
expression comes from a macro, and its place. It has two sources: a bounds check, and a
call whose callee is a method of the compiler's own `Index` or `IndexMut` trait. The
second replaces a match on printed paths.

**In bounds.** The length of an array is a constant in the bounds check. The index is
one if it is a constant, or a temporary that is written once in the whole body, with a
constant. Results of calls and mutable borrows count as writes; otherwise
`a[if c { 0 } else { f() }]` would pass. Nothing more is tried: `let i = 0; a[i]` is
reported, and so is `a[1 + 1]`.

**Optimization.** The driver reads a body as it is before rustc's optimizations. For async
bodies rustc has already discarded that form, because it needs the optimized one to compute
the size of the future. They were therefore read after optimization, which depends on the
profile. On `main`, `if on { x.unwrap() }` after `let on = false` was lost in every profile,
and after `let i = 1; if i > 5` with `opt-level` 1 or more. The driver now sets rustc's
`mir-opt-level` to 0 for the workspace. `check` produces no program, so nothing gets slower.

**Switches.** Indexing is denied by `deny_indexing`, written panics and unwraps by
`deny_panics`. Neither needs the other.

## Compatibility and reversibility

Configuration and ratchet files keep their formats. Reverting needs only another
extraction.

## Alternatives

- **Look for the indexing step in places (`ProjectionElem::Index`) instead of the
  bounds check.** One expression can appear in several statements, and would be counted
  more than once.
- **Clippy's `indexing_slicing`.** It agrees (see Evidence), but has no ratchet, no
  startup exemption and no per-project configuration in `tauten.v2.toml`.
- **Evaluate `a[LAST - 1]`.** Its addition or cast has its own overflow check and
  temporaries, so this needs constant propagation in the driver. Writing
  `a[const { LAST - 1 }]` has the compiler do it.
- **Read async bodies before rustc optimizes them.** It would not depend on an unstable
  option, but means asking for every body before the analysis that reports type errors.
- **Report constant indexes too.** Simpler, but it reports code that cannot panic.

## Evidence and tests

`panic_lowerings.rs` has one function for each row above. 27 changes to the
implementation, each dropping or inverting one decision, each fail a test.

`the_profile_does_not_change_the_findings` runs all these functions with `dev`, `--release`
and `opt-level` 1, 3 and "s". `an_effect_in_a_constant_branch_of_an_async_function_is_found`
has the same for an effect.

Adopters, at their `main`:

| | collet | tympan |
|---|---:|---:|
| Sets `deny_indexing` today | yes | no |
| Sites before, with it set | 0 | 30 |
| Sites after | 0 | 51 |
| New sites | 0 | 21 |
| Functions reported, before and after | 0, 0 | 16, 18 |

For tympan, Clippy's `indexing_slicing` and `string_slice` find the same places, apart
from 13 uses of `x[..]`, which they do not report.

Switching on the questions below would add, in collet and tympan: 0 and 0 findings for
`assert!` and the crates' own macros; 309 and 1081 sites for overflow; 223 and 103 for
division and remainder, constant divisors included.

### Limits

- **Which rules read code whose form depended on the profile?** Every rule that reads
  function bodies, for async bodies: effects, panics, dropped handles, unsafe code. The
  others were read before optimization, and did not change. Now the optimization of the
  profile changes nothing that the tests can see. It is not proved that no pass at level 0
  ever removes code.
- **What a profile still changes:** code under `cfg(debug_assertions)`, and with
  `panic = "abort"` whether a function can unwind (`TAU-U003`).
- **Tests** are not reported, even with `--all-targets`, and doc tests are never compiled.

## Rollout

One change, in the next release.

## Unresolved questions

None. The owner answered them on 1 January 2027; the questions and answers are in the
[decision log](#decision-log).

## Decision log

- **2027-01-01:** drafted with the implementation.
- **2027-01-01: accepted by the owner**, who was given the questions below with their
  recommendations and answered in two messages:

> love all the tauten recommendations

> everything else as recommended, you are unblocked from my side, well done <3

  The design as drafted is on `main` (#332). Answers 1, 2 and 4 go beyond it and are not
  implemented, so `implementation` is `partial`.

### The questions and the owner's answers

1. **Owner question: should `deny_panics` report `assert!`, `assert_eq!` and
   `assert_ne!`?** They were left out on purpose in 2.1.0
   ([#240](https://github.com/tauten-dev/tauten/issues/240)).
   *Recommendation, as put to the owner:* yes. They panic in release
   builds like `panic!`, and `if !x { panic!() }` is reported.
   *Strongest point against:* an assertion states an invariant. Denying it teaches
   people to drop the check or to write `debug_assert!`, and both hide the fault.
   **Answer (owner, 2027-01-01):** as recommended: yes. **Not implemented**:
   [#345](https://github.com/tauten-dev/tauten/issues/345).
2. **Owner question: should the inside of a project's own `macro_rules!` count?**
   Also left out on purpose, together with macros of other crates.
   *Recommendation, as put to the owner:* yes, for macros defined in the
   same crate. Otherwise any finding can be removed by moving the code into a macro.
   *Strongest point against:* the finding is at the use, and the repair is elsewhere. A
   macro from another member of the workspace would still be missed.
   **Answer (owner, 2027-01-01):** as recommended: yes, for macros defined in the same crate. **Not
   implemented**: [#346](https://github.com/tauten-dev/tauten/issues/346).
3. **Owner question: should arithmetic be covered?** Overflow, and division and
   remainder by zero, also compile to an `Assert`.
   *Recommendation, as put to the owner:* not under `deny_panics`, but by
   a switch of its own, in a separate issue, with division first. Division by zero panics
   in every build, and overflow only with overflow checks.
   *Strongest point against:* until then `deny_panics` passes code that can panic, and
   its name does not say so.
   **Answer (owner, 2027-01-01):** as recommended: a switch of its own, later:
   [#340](https://github.com/tauten-dev/tauten/issues/340).
4. **Owner question: should `x[..]` stay reported?** It cannot panic on the standard
   types.
   *Recommendation, as put to the owner:* stop reporting it for slices,
   arrays, `Vec`, `String` and `str`. It is 13 of tympan's 51 sites, and a finding that is
   wrong costs trust.
   *Strongest point against:* it has always been reported, `as_slice()` says the same,
   and every exemption is one more case that can be wrong.
   **Answer (owner, 2027-01-01):** as recommended: no longer reported for slices, arrays, `Vec`,
   `String` and `str`. **Not implemented**:
   [#347](https://github.com/tauten-dev/tauten/issues/347).
5. **Owner question: should `check` refuse, or warn, if the profile optimizes?**
   *Recommendation, as put to the owner:* neither. The driver sets the level
   itself, so the findings are the same, and `check -- --release` is the right way to check
   code that differs under `cfg(debug_assertions)`.
   *Strongest point against:* this rests on an unstable option of rustc. If a new toolchain
   changes what level 0 does, only the tests would tell, and a warning would be honest
   without them.
   **Answer (owner, 2027-01-01):** as recommended: neither a refusal nor a warning.
