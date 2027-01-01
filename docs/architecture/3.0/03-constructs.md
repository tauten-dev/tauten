# 3 Constructs

Map: [3.0](../3.0.md). Exact definitions: [wiki page 3](../../wiki/3.0/3.0-03-Constructs.md).

**Defined as.** A construct is a type with an invariant, its introduction forms and its operations. A closure rule over the facts shows that the program has no other way to make or change a value. Only the pair is reported as a guarantee.

## What 2.x has, and what failed

2.x has all six: `#[refined]`, the capability types, `#[must_finish]`, `Brand`, `Pool`/`Handle`, `StateCell`/`Stamped`, and the staged write (in 3.0 a library kernel over the directory's requests). The inventory of 2.x found that several had a type and no check (brand, staged write, the machine traits), and two had a proof and no rule (pool, cell). The faults:

| Fault | What was open |
|---|---|
| [#333](https://github.com/tauten-dev/tauten/issues/333), [#387](https://github.com/tauten-dev/tauten/issues/387), [#389](https://github.com/tauten-dev/tauten/issues/389) | a derive, a lying clone, a dropped `pub` field: the macro sees only its own tokens |
| [#336](https://github.com/tauten-dev/tauten/issues/336) | interior mutability inside a refined value |
| [#368](https://github.com/tauten-dev/tauten/issues/368) | construction and mutation beside the constructor |
| [#388](https://github.com/tauten-dev/tauten/issues/388), [#369](https://github.com/tauten-dev/tauten/issues/369) | the predicate's meaning depended on what was in scope and on the build mode |
| [#379](https://github.com/tauten-dev/tauten/issues/379) | a crate that takes tauten's name replaces the checks a macro relies on |
| [#273](https://github.com/tauten-dev/tauten/issues/273), [#339](https://github.com/tauten-dev/tauten/issues/339), [#367](https://github.com/tauten-dev/tauten/issues/367) | a stamp, a handle, an id accepted by an issuer that did not issue it |
| [#361](https://github.com/tauten-dev/tauten/issues/361) | production code making a test fake |

Every one is a failure of closure. So in 3.0 the closure rule is one rule for all constructs, written against the facts, and the macros do no checking that the rule could do.

## Interface

The library crate `tauten` (no dependency on the compiler), with `tauten-macros`:

```rust
#[tauten::refined(|v: &Inner| predicate)]   pub struct Name(Inner);
    // generates: try_new(Inner) -> Result<Name, Refused>; lit::<const V>() -> Name; get(&self) -> &Inner
#[tauten::plain("reason")]                  pub struct Raw(u64);       // a counted relaxation
#[tauten::obligation(finish = [commit, abandon])] pub struct Tx { .. }

pub mod cap {                                // capabilities; made only in `main`
    pub struct ReadDir; pub struct WriteDir; pub struct Subprocess; pub struct Clock; pub struct Entropy; pub struct Environment;
    pub enum Ambient { Arg(usize), Env(&'static str), Fixed(&'static str) }   // the n-th argument of the process, an environment variable, a fixed path
    impl WriteDir { pub fn open_ambient(from: Ambient) -> io::Result<WriteDir>; }     // the only way to get one
    pub mod fs {                             // the vocabulary of a directory: data, returned by a kernel
        pub enum Request { Read { dir: Slot, name: EntryName }, List { dir: Slot },
                           Write { dir: Slot, name: EntryName, bytes: Bytes }, SyncData { dir: Slot, name: EntryName },
                           Rename { dir: Slot, from: EntryName, to: EntryName }, Remove { dir: Slot, name: EntryName },
                           SyncEntries { dir: Slot } }
        pub enum Answer  { Done, Bytes(Bytes), Names(Names), Failed(FsError) }
    }
    pub mod publish { pub struct Publish { pub dir: Slot, pub name: EntryName, pub bytes: Bytes } }   // a library kernel over `fs`
}
pub mod brand { pub fn with_brand<R>(f: impl for<'b> FnOnce(Brand<'b>) -> R) -> R;
                impl<'b, X> BrandedVec<'b, X> { pub fn new(brand: Brand<'b>) -> Self; pub fn push(&mut self, x: X) -> Id<'b>; } }
pub mod pool  { pub struct Issuer; impl<X> Pool<X> { pub fn new(issuer: &mut Issuer) -> Self;
                pub fn insert(&mut self, x: X) -> Handle<X>; pub fn get(&self, h: &Handle<X>) -> Option<&X>; } }
```

Each construct is declared to the checker by one table in the library, from which the closure rule, the list of allowed traits and the documentation are generated:

```rust
pub struct ConstructDef { pub marker_trait: DefPath, pub intro: &'static [Origin], pub ops: &'static [Origin],
                          pub allowed_traits: &'static [DefPath], pub frozen: bool }
```

Test fakes (an in-memory directory, a manual clock) are in a separate crate, `tauten-testing`. A rule forbids a non-test unit from depending on it, by package identity ([#361](https://github.com/tauten-dev/tauten/issues/361)).

Carried from the open 2.x pull requests: the closed form of `#[refined]` and its entry tests (#342), the pool without `Clone` and with issuer identity (#360), the proofs-gate tests (#351), and the tests of #381 and #386.

## Tested against itself

- For each construct, every known way round it as a planted crate: each derive above and below the attribute, `cfg_attr`, a hand-written impl, a field write in the same module, a cell in the inner type, a trait object that clones, `transmute`, a union read, `mem::forget` of an obligation, a drop on an unwinding path, a second vector from one brand, a handle offered to another pool and to a clone. The route list of the 2.x fix for `#[refined]` is the seed.
- A crate named `tauten` that is not tauten, and a dependency renamed in the manifest: the first is not recognised, the second works.
- Metamorphic: add any trait impl outside the allowed list to a construct type; the run must go red.

## Cost

Tier a. The closure rule is a join of `make`, `impl` and `part` against a short table.

## Limits

One build configuration; `unsafe` byte casts; the invariant is the author's; a product's own type in the role of a construct is not recognised; a directory chosen by a command at run time has no route yet: the mathematics names narrowing functions, and no request in the capability vocabulary narrows a capability (open). Wiki page, 3.6.

## If the author does not use it

A bare scalar, string or collection at a boundary is red (Rule B), and the message shows the refined type with the field's own type filled in, and `plain` as the counted alternative.
