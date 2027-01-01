---
rfc: "2027-01-01-refined-values-stay-checked"
title: "A refined value is built and changed only through its predicate"
status: draft
implementation: in-progress
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/333"
milestone: "1 · Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
---

# RFC: A refined value is built and changed only through its predicate

## Summary

`#[refined]` refuses derives and attribute macros that could build or change a value, and
inner types that can change behind a shared reference. It emits a struct with one named
field instead of a tuple struct, which also stops derives written above the attribute and
`Self(x)` in the type's own module.

## Motivation

On `main` at `f182028`, `#[refined(value >= 1)] #[derive(Default)] struct P(u8);` gives
`P(0)` ([#333](https://github.com/tauten-dev/tauten/issues/333)), and nothing states that
the inner type must not have interior mutability
([#336](https://github.com/tauten-dev/tauten/issues/336)). Versions 0.0.2 and 0.0.3 had
fixed both; the 2.0 rewrite lost the fixes, because their tests were not carried over.

The old fix looked only at derives below the attribute. One written above it runs first and
is gone from what the macro receives, so it was never refused.

## Behaviour

| Written on a refined type | Result |
|---|---|
| Below the attribute, a derive of `Copy` | accepted |
| Below the attribute, a derive of a trait that every refined type has | accepted, without effect |
| Above the attribute, a derive of such a trait | error from rustc: implemented twice |
| Any other derive below the attribute, also through `cfg_attr` | error from the macro |
| A derive or attribute macro above it that writes `P(x)` or `self.0` | error from rustc: `P` is not a tuple struct |
| An attribute macro below it, other than three markers of tauten | error from the macro |
| `#[rustfmt::skip]` below it | accepted |
| `Self(x)`, `self.0`, `P { 0: x }` in the module of the type | error from rustc |
| A `pub` field, attributes on the field, generics | error from the macro |
| `Cell`, `RefCell`, atomics, locks, a type of the project or another refined type, at any depth of the inner type | error: not `Frozen` |
| `.len()` in the predicate, and a method `len` that the project adds to the inner type | the standard length |
| `.len()` of a type without a standard length | error: no length |
| `impl Default` by hand with `lit` or `try_new` | accepted |

Of four adopters, one stops compiling: 20 places in 7 files read `self.0` and have to
say `self.get()`. None derives anything on a refined type, and all inner types are integers
or `String`. With that edit, every crate of the four that defines a refined type compiles.

## Proof obligations

None: no decision logic changes. The evidence is rustc's and the tests'.

## Design

**Allowed, not forbidden, attributes.** The list names what is harmless, so an unknown
derive is refused. Accepted derives and markers are emitted under their full path, so
`use other::Macro as Copy` does not get in.

**One named field.** A derive sees the tokens `struct P(u8)` and writes code for a tuple
struct. That code cannot fit a struct with a named field, whatever trait it is for. rustc
reports the error at the derive.

**The same shape outside.** The driver reports the field as `0`, so a recorded
`tauten-persisted.lock` still matches and emitted Lean does not change. `Debug` prints
`P(5)` as before.

**`Frozen`** is a sealed trait: integers, `bool`, `char`, strings, paths, and standard
collections and pointers of these. It also excludes a `Clone` of the project's own, which
the derived `Clone` would call and which could return another value.

Its supertrait is private, so a project cannot implement it. That excludes refined types
too. The macro expands in the project, so whatever it could write to call its own type
`Frozen`, a project could write for a type with a `Cell` inside. 0.0.3 allowed it, and so
did the first version of this change. An `unsafe` implementation by the macro would be
refused in every crate with `#![forbid(unsafe_code)]`. None of seven adopters puts one
refined type into another.

**`.len()` is a trait of tauten**, sealed in the same way, and the macro calls it by its
full path. As a method call it could find a method of the project first: for a `Box<str>`,
one in a trait that the project implements for `Box<str>` comes before that of `str`. Such
a method can answer differently later.

## Compatibility and reversibility

A library of this version with an older checker reports the new field name as a changed
shape (`TAU-P001`). That combination was never guaranteed to work. Reverting needs no
change in adopters: `get` and `try_new` stay.

## Alternatives

- **Keep the tuple struct and add a second, private field.** `self.0` would keep working,
  so no adopter would change. But a derive above the attribute that hands out
  `&mut self.0` would compile.
- **Put the type in a generated module.** It would close the last gap, naming the field.
  But it changes the path of every refined type, which locks and component patterns use.
- **Assert that the type does not implement `Default`.** It also refuses correct
  implementations by hand, which an adopter has, and knows only the traits it lists.

## Evidence and tests

`crates/tauten/tests/refined_closed.rs` compiles one small program per route with one
`cargo check`, and compares the error. It adds no dependency and takes about a second once
built. The persisted shape and the emitted Lean have tests in `tauten-driver`.

### Limits

`unsafe` code, a derive above the attribute that writes `unsafe` code, an attribute macro
above it that removes it, and code in the type's module, or a module inside it, that names
the field on purpose. `proofs/TRUST.md` lists them, and a test pins each.

Arithmetic in a predicate can wrap in a release build, where the Lean predicate does not
([#369](https://github.com/tauten-dev/tauten/issues/369)). This change does not touch that.

## Rollout

One change to `tauten`, `tauten-macros` and `tauten-driver`, in the next release.

## Unresolved questions

1. **Owner question: may `self.0` stop compiling in the next release?** It is a major version
   ([#349](https://github.com/tauten-dev/tauten/issues/349)).
   *Recommendation (not a decision; the owner decides):* yes. It is the only way found that
   stops a derive above the attribute from changing the value, and it stops `Self(x)`, the
   easiest way to skip the check by mistake. The compiler names each place, and the
   edit is one word.
   *Strongest point against:* reading `self.0` was correct code, and 20 correct places in
   one adopter must change for a hole that none of them has.
2. **Owner question: should a project be able to declare its own type `Frozen`, refined types
   included?** Neither is possible now. It could be an `unsafe` trait, whose
   implementations a rule of `check` reports.
   *Recommendation (not a decision; the owner decides):* not now. No adopter needs it, and
   nothing could check the promise.
   *Strongest point against:* `Vec<Item>` or `Vec<Percent>` with at least one element is a
   reasonable refined type, and it compiled before.
3. **Owner question: should `check` report the remaining gaps?** The driver sees every
   place where a struct is built, and could report those of a refined type outside the
   functions that the macro wrote ([#368](https://github.com/tauten-dev/tauten/issues/368)).
   *Recommendation (not a decision; the owner decides):* yes, as a rule of its own in a
   later change.
   *Strongest point against:* whoever names the field or writes `unsafe` knows that the
   check is skipped, and `TAU-E001` already limits `unsafe` calls.

## Decision log

- **2027-01-01:** drafted with the implementation.
