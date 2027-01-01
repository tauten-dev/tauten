# Findings

105 programs. 62 break a statement of the design: 19 of these were known from earlier review of the draft, 43 are new.
43 do not: 35 show the behaviour and a rule refuses them, 4 cannot show a violation, 4 are refused by the compiler. "Breaks" means both
halves were observed: the program runs and violates the statement, and the page's rules, applied by the probe to
the compiled program, do not refuse it. Five of the 62 go the other way: the statement, read as written, refuses correct and ordinary code
(`b-generated-methods`, `b-derive-debug`, `n-derived-eq`, `c-kept-in-a-list`, `e4-vec-is-not-data`).

The column *ordinary* ranks the code: 1 is what every author writes, 4 is exotic. The last two columns are a
**proposal**, the smallest hypothesis that would exclude the attack, and whether a checker that reads the compiled
form could decide it. Nothing here redesigns the statement.

## The most ordinary

1. `self.0.push(x)` (`c-field-method`, new): `self.0.push(x)` beside the constructor leaves a sorted list unsorted.
2. `pub const HTTP: UserPort = UserPort(80);` (`c-const-item`, new): `pub const HTTP: UserPort = UserPort(80);` beside the type.
3. `fn raw_mut(&mut self) -> &mut u16` (`c-field-getter-mut`, new): an accessor that returns `&mut u16`: any crate can then write any number.
4. `pub fn save(path: impl AsRef<Path>, ..)` (`i-generic-fn`, new): `pub fn save(path: impl AsRef<Path>, ..)` in a library writes a file.
5. `-> Result<bool, Error>` (`n-result-bool`, new): `fn verify(..) -> Result<bool, Error>` that never answers `Ok(true)` has a case for each of its two classes.
6. `pub const MAX_RETRIES: u64` (`b-pub-const`, new): `pub const MAX_RETRIES: u64` and a `pub static` text are read by another crate.
7. `-> (bool, u32)` (`n-tuple`, new): a decision returned beside something else, `(bool, u32)`, that always refuses.
8. `const OPERATIONS: [fn(u32) -> u32; 2]` (`e4-const-fn-table`, new): a dispatch table in a `const`: the function reached through it counts its calls in a global.
9. `stock.keys().next()` (`e4-hashmap-order`, new): two equal maps, two different "first" keys.
10. `let Tx { name } = tx;` (`c-oblig-destructure`, new): `let Tx { name } = tx;` takes the value apart beside its definition.

## E4, with E3 and hypothesis C4

Pages 1 and 2. `f` with an effect set inside {`panic`} and kernel shape is a partial function on values, and performs nothing else.

**Needs another shape.** The proof lists the ways in which a Rust function can see more than its arguments, and the list is open: pointers, layouts, floats, the stack and the panic machinery are each one more entry. Three repairs are definitions and not hypotheses: what "equal as data" is, which outcomes there are (return, panic, run for ever, be killed), and what the panic machinery may do. With those three fixed, E4 can be an induction over an allow-list of operations, each shown to respect equality.

| Attack | Ordinary | Origin | Smallest hypothesis (proposal) | Decidable from the compiled form |
|---|---|---|---|---|
| [`e4-const-fn-table`](corpus/e4-const-fn-table/src/main.rs) | 1 | new | `reify` has the conversions in the bodies of constants, and a use of a constant is an edge to its body | yes: the constant's own compiled form, or its evaluated memory |
| [`e4-default-panic-hook`](corpus/e4-default-panic-hook/src/main.rs) | 1 | new | E4 says "no effect but those of the panic machinery, whose output is not part of the result" | nothing to decide: it is the statement that has to change |
| [`e4-eq-that-ignores`](corpus/e4-eq-that-ignores/src/main.rs) | 1 | new | Equality is structural, and a law may compare only types whose `PartialEq` is the standard derive all the way down | yes: `Origin` of each impl over `part` |
| [`e4-hashmap-order`](corpus/e4-hashmap-order/src/main.rs) | 1 | new | as `e4-vec-capacity`; or: no hashed collection in a kernel's types | the second form, yes |
| [`e4-ptr-eq`](corpus/e4-ptr-eq/src/main.rs) | 1 | known | No comparison (`Eq` to `Gt`) has a raw pointer as operand, in any reached body that is not catalogued | yes: the operand's type |
| [`e4-vec-capacity`](corpus/e4-vec-capacity/src/main.rs) | 1 | known | "Equal as data" is defined, and every catalogue entry for a collection says whether the function respects it | no: it is a claim about unsafe code; the entry carries it |
| [`e4-vec-is-not-data`](corpus/e4-vec-is-not-data/src/main.rs) | 1 | known | Standard collections are data by a list, each with its definition of equality | the list is a catalogue and not a decision |
| [`e4-diverges`](corpus/e4-diverges/src/main.rs) | 2 | known | "Returns" is discharged only if no instance that is reached has a loop or a recursion; E4 gets the third outcome "both run for ever" | yes, with the control-flow graph as a relation; opaque functions need a word in the catalogue |
| [`e4-float-zero`](corpus/e4-float-zero/src/main.rs) | 2 | new | Equality on floats is equality of bits; or: no floats in a kernel's types | the second form, yes |
| [`e4-global-allocator`](corpus/e4-global-allocator/src/main.rs) | 2 | known | The program's `#[global_allocator]` is the default one or a catalogued one | yes: one item per program; only at the binary |
| [`e4-index-by-identity`](corpus/e4-index-by-identity/src/main.rs) | 2 | new | as `e4-ptr-eq` | yes |
| [`e4-ptr-addr-eq`](corpus/e4-ptr-addr-eq/src/main.rs) | 2 | known | as `e4-ptr-eq`, read in `addr_eq`'s body | yes |
| [`e4-ptr-order`](corpus/e4-ptr-order/src/main.rs) | 2 | known | as `e4-ptr-eq` | yes |
| [`e4-ptr-range`](corpus/e4-ptr-range/src/main.rs) | 2 | new | as `e4-ptr-eq` | yes |
| [`e4-stack-depth`](corpus/e4-stack-depth/src/main.rs) | 2 | known | No cycle in the instance graph below a kernel function; or an assumption "the stack suffices" beside T13 | yes, for the first |
| [`e4-vecdeque-layout`](corpus/e4-vecdeque-layout/src/main.rs) | 2 | new | as `e4-vec-capacity` | no: the entry carries it |
| [`e4-float-nan`](corpus/e4-float-nan/src/main.rs) | 3 | new | No float operation whose result can be a NaN reaches the output as bits; or: no floats | only the second form |
| [`e4-overflow-shared`](corpus/e4-overflow-shared/src/main.rs) | 3 | new | C4 for every crate that is linked, not for the crate alone | yes: `unit` has the options; the prebuilt standard library needs a sentence of its own |
| [`e4-ptr-operators`](corpus/e4-ptr-operators/src/main.rs) | 3 | new | as `e4-ptr-eq`; and no cast from a pointer other than to a pointer that is only read or written through | yes |
| [`e4-fnptr-subtype`](corpus/e4-fnptr-subtype/src/main.rs) | 4 | new | The join on the shape of a function pointer ignores lifetimes, bound ones included | yes: normalise before hashing |

## Theorem C: values

Page 3. A closed program has no value of T that breaks its invariant.

**Repairable for what the closure reads, and one part needs another shape.** Six of the attacks fall to two changes of `make`: range over bodies, and have a row for each T on the way to a place that is written or mutably borrowed. The induction is another matter. It speaks of the moment of return, and a value can be seen earlier (`c-constructor-exposes`) and can outlive an operation that never returned (`c-unwind-mid-change`).

| Attack | Ordinary | Origin | Smallest hypothesis (proposal) | Decidable from the compiled form |
|---|---|---|---|---|
| [`c-const-item`](corpus/c-const-item/src/main.rs) | 1 | new | `make` ranges over bodies and not over instances: constants, statics, promoted values | yes |
| [`c-field-getter-mut`](corpus/c-field-getter-mut/src/main.rs) | 1 | new | as `c-field-method` | yes |
| [`c-field-method`](corpus/c-field-method/src/main.rs) | 1 | new | Outside Intro and Ops no `&mut` borrow and no raw address of a place that goes through a field of T | yes: `Ref(Mut)` and `RawPtr(Mut)` with such a place |
| [`c-kept-in-a-list`](corpus/c-kept-in-a-list/src/main.rs) | 1 | new | A raw write of a whole T in the standard library is a move and not a making | only by a list of the functions that do this |
| [`c-nested-field`](corpus/c-nested-field/src/main.rs) | 1 | new | `make` has a row for every T that the assigned place passes through, and not only for the owner of the last field | yes |
| [`c-pattern-ref-mut`](corpus/c-pattern-ref-mut/src/main.rs) | 1 | new | as `c-field-method` | yes |
| [`c-take-field`](corpus/c-take-field/src/main.rs) | 1 | new | as `c-field-method` | yes |
| [`c-brand-vec-clone`](corpus/c-brand-vec-clone/src/main.rs) | 2 | new | The branded vector has no `Clone`, by the closed list of its traits | yes: `impl` |
| [`c-constructor-exposes`](corpus/c-constructor-exposes/src/main.rs) | 2 | known | Inside Intro and Ops no reference to a T is passed on between its making and the return; or the invariant is shown at each such point | yes, conservatively: a borrow of a T-typed local that reaches a call |
| [`c-derive-clone`](corpus/c-derive-clone/src/main.rs) | 2 | known | Each function that an allowed derive calls on a field is itself a standard derive, a `Copy`, or catalogued | yes: `call` rows of the derive's body, transitively |
| [`c-unwind-mid-change`](corpus/c-unwind-mid-change/src/main.rs) | 2 | new | An operation that can panic after its first write to a T restores it on the unwind path, or may not panic there | yes, conservatively: `panic` in the effect of any call after the first write |
| [`c-brand-covariant`](corpus/c-brand-covariant/src/main.rs) | 3 | known | The brand's marker is invariant; one sentence on page 3 and one compile-fail test in the library | not from the compiled form; it is one fixed type of the library |
| [`c-generic-cell`](corpus/c-generic-cell/src/main.rs) | 3 | new | `frozen` is asked of every instantiation, and `param` counts as not frozen | yes |

## Theorem C: obligations

Page 3. Every value of an obligation type ends in a finisher.

**Needs another shape.** The rule lists the ways in which a value may not end. "Every value is passed to a finisher" is a claim about all paths of a value, and the compiled form can answer it directly: on each path from where a T is made, it is moved into a finisher or returned. Losing it is then the default, and no list is needed.

| Attack | Ordinary | Origin | Smallest hypothesis (proposal) | Decidable from the compiled form |
|---|---|---|---|---|
| [`c-oblig-copy-fields`](corpus/c-oblig-copy-fields/src/main.rs) | 1 | known | The macro gives every obligation a `Drop` impl, so that the compiler keeps the place where it ends | yes: `impl` |
| [`c-oblig-destructure`](corpus/c-oblig-destructure/src/main.rs) | 1 | new | as `c-oblig-copy-fields` (the compiler then refuses the pattern, E0509) | yes: `impl` |
| [`c-oblig-dyn`](corpus/c-oblig-dyn/src/main.rs) | 2 | known | No unsizing from a type that reaches T to a trait object | yes: the cast `Unsize` |
| [`c-oblig-into-raw`](corpus/c-oblig-into-raw/src/main.rs) | 2 | new | as `c-oblig-maybe-uninit` | yes |
| [`c-oblig-panic-abort`](corpus/c-oblig-panic-abort/src/main.rs) | 2 | new | No panic while an obligation is held when the unit's option is `panic = "abort"` | yes: the option, and `panic` in the effect of each call between |
| [`c-oblig-maybe-uninit`](corpus/c-oblig-maybe-uninit/src/main.rs) | 3 | new | Turn the list round: T may be a type argument only of functions that are known to keep it or return it | yes: instances by type argument |

## Rule B

Page 3. No bare scalar, text or collection crosses a boundary.

**Repairable.** `Boundary` has to be computed from everything that is visible (fields, constants, statics, trait impls with their associated types), less the construct's own functions and a fixed list of standard traits. All of it is in the types and not in the bodies.

| Attack | Ordinary | Origin | Smallest hypothesis (proposal) | Decidable from the compiled form |
|---|---|---|---|---|
| [`b-derive-debug`](corpus/b-derive-debug/src/main.rs) | 1 | new | Impls of a fixed list of standard traits are not in `Boundary` | yes: the trait's identity |
| [`b-generated-methods`](corpus/b-generated-methods/src/main.rs) | 1 | known | Functions of Intro and Ops are not in `Boundary` | yes: `Origin` |
| [`b-pub-const`](corpus/b-pub-const/src/main.rs) | 1 | new | The types of public constants and statics are in `Boundary` | yes: `def` with its type |
| [`b-pub-field`](corpus/b-pub-field/src/main.rs) | 1 | known | The types of public fields are in `Boundary` | yes |
| [`b-trait-impl`](corpus/b-trait-impl/src/main.rs) | 1 | new | All other trait impls are, with their associated types | yes |

## Rule NV, and the grade `determined`

Page 4. Each outcome of each decision is forced by the laws at some input.

**Repairable, with one rest.** Outcome classes by the structure of Y, and not by the head of the return type, close all but `n-status-code`. That rest is a role that no type shows.

| Attack | Ordinary | Origin | Smallest hypothesis (proposal) | Decidable from the compiled form |
|---|---|---|---|---|
| [`n-derived-eq`](corpus/n-derived-eq/src/main.rs) | 1 | new | Functions whose origin is a standard derive owe nothing | yes: `Origin` |
| [`n-error-variants`](corpus/n-error-variants/src/main.rs) | 1 | new | as `n-result-bool` | yes |
| [`n-lying-eq`](corpus/n-lying-eq/src/main.rs) | 1 | new | The shape `out == e(x)` counts only if that `==` is derived all the way down | yes |
| [`n-result-bool`](corpus/n-result-bool/src/main.rs) | 1 | new | The classes of a return type are those of its variants, multiplied by the classes of what they carry | yes, by the type; the number of cases grows with it |
| [`n-struct-bool`](corpus/n-struct-bool/src/main.rs) | 1 | known | as `n-result-bool` | yes |
| [`n-tuple`](corpus/n-tuple/src/main.rs) | 1 | new | as `n-result-bool` for tuples and structs | yes |
| [`n-async`](corpus/n-async/src/main.rs) | 2 | new | The return type of an async function is the output of its future; or no async in a kernel crate | yes |
| [`n-out-parameter`](corpus/n-out-parameter/src/main.rs) | 2 | new | Classes are of Y as page 4 defines it, after-values of `&mut` parameters included | yes, by the types of `sig` |
| [`n-status-code`](corpus/n-status-code/src/main.rs) | 2 | new | none found: which numbers of a `u8` are outcomes is not in the type | no |

## Rule I, and the facts it rests on

Pages 1, 5 and 10. No function of a product performs an effect, and no site that performs one follows another.

**I2 and I3 are repairable; I4 needs another shape.** I2 holds of the instances that were read, so the repair is about which bodies are read at all: generic, async, and what the linker starts. I4 counts call sites as if a site were an operation; what it wants is a property of the catalogue entry.

| Attack | Ordinary | Origin | Smallest hypothesis (proposal) | Decidable from the compiled form |
|---|---|---|---|---|
| [`i-async-fn`](corpus/i-async-fn/src/main.rs) | 1 | new | The body of every closure and coroutine that a function builds is an edge of that function | yes: `Aggregate` |
| [`i-build-environment`](corpus/i-build-environment/src/main.rs) | 1 | new | The header has every variable that the compiler reports as read | yes: the compiler records them for Cargo |
| [`i-generic-fn`](corpus/i-generic-fn/src/main.rs) | 1 | new | A public generic function is read as written, its bounds taken as unknown callees; or a library without an instance of it is red | yes: the generic body exists; a call to a method of a parameter is `unknown` |
| [`i-two-effects-one-call`](corpus/i-two-effects-one-call/src/main.rs) | 1 | new | The catalogue says for each entry whether it is one operation of the system | no: the entry carries it |
| [`i-const-generic-identity`](corpus/i-const-generic-identity/src/main.rs) | 2 | known | An instance is a definition with all its arguments, constants included | yes |
| [`i-before-main`](corpus/i-before-main/src/main.rs) | 4 | new | No `link_section`, `no_mangle` or `export_name`, and no module-level assembly, outside the catalogue | yes: attributes and items, not bodies |

## Lemma 10.4

Page 10. Every function value that a function of kernel shape can call was made in its crate or below it.

**Repairable, and smaller than it looks.** It is true of a closed instance, apart from the panic hook and the allocator, which are function values that every program has and no signature shows.

| Attack | Ordinary | Origin | Smallest hypothesis (proposal) | Decidable from the compiled form |
|---|---|---|---|---|
| [`l-generic-trait`](corpus/l-generic-trait/src/main.rs) | 1 | known | Kernel shape also asks that no type or constant parameter is open; or the lemma speaks of instances only | yes |
| [`l-panic-hook`](corpus/l-panic-hook/src/main.rs) | 1 | new | The lemma excepts the panic machinery; or the effect `panic` stands for "runs the hook" | nothing to decide: the statement has to change |
| [`l-generic-fn-pointer`](corpus/l-generic-fn-pointer/src/main.rs) | 3 | known | as `l-generic-trait` | yes |

## What survived

Deny by default works where it is applied. Every function of the standard library without a body, every intrinsic
and every `unsafe` operation in a body made its caller `unknown`: the clock, the environment, thread and process ids,
threads, random seeds and the caller's location were all refused without any rule that names them. The breaks are in
what the schema does read, and answers with silence. Three attacks that were expected to work do not:

- `as usize` on an address, `addr`, `is_aligned`, hashing a pointer and `{:p}` are caught. Comparing pointers is not.
- A callback that holds an obligation is caught, if the facts cover the drop code in a trait object's table
  (`s-oblig-callback`). The obligation itself behind a trait object is not (`c-oblig-dyn`).
- A cell behind a trait object in a global is caught, because the compiler makes the cell a global of its own.

## Notes on the pages, found while applying them

- **The catalogue cannot do what the text says.** The formula for $\mathit{own}$ uses an entry only for a function without a
  body. The text below it also exempts a function with a body that is "in the catalog as audited". By the formula,
  `Vec::capacity`, `Box::new`, `slice::iter` and every atomic are `unknown`. The corpus follows the text, and
  `catalog.tsv` lists the entries it needed. Attacks whose account says "rests on no catalogue entry" do not
  depend on this.
- **The list of operations that only `unsafe` code can perform is not complete.** Moving a raw pointer (`Offset`) and the
  unchecked arithmetic are missing, so C3 does not hold of the schema (`e4-ptr-range`).
- **Several things have no kind**: standard output, sleeping, starting a thread, reading the process id. An honest entry
  for them would be empty.
- **Read only, no crate written:** a catalogued function without a body that returns a function pointer. The entry gives
  effects and no target for what is returned, so a later call through the pointer has nothing to join with.
- **Read only, no crate written:** rules that ask for a fact to be *absent* turn green when the reader misses a fact. They
  are the ones that an incomplete schema hurts.
- **No relation holds the control-flow graph**, and "no loop" (4.6), I3 and I4 are questions to it.
- **Read by their fields, the standard collections are not data.** Then no function over a `Vec` has kernel shape, and no
  refined type over a `String` is frozen. The corpus treats them as data, as page 0 does.

## Which compilations the reader sees

`wrapper/measure.sh` builds a product of two members, with a path dependency outside the workspace, a registry
dependency that has a build script, and a registry procedural macro, through a wrapper that writes down each call.
The result is in `wrapper/measured.txt`:

| | `RUSTC_WORKSPACE_WRAPPER`, or `build.rustc-workspace-wrapper` | `RUSTC_WRAPPER` |
|---|---|---|
| workspace members | yes | yes |
| build scripts of members | compiled through it | compiled through it |
| path dependency outside the workspace | **no** | yes |
| registry dependency, its build script, procedural macros | **no** | yes |

- **The design's own line of configuration cannot build the design's own library.** Page 10, 10.4 has the library refuse
  to compile unless the reader is the compiler, and wires the reader as the workspace wrapper. In a product the
  library is a dependency, so Cargo compiles it without the wrapper, and it refuses. With `RUSTC_WRAPPER` it compiles.
- F1 and C2 ask for facts about every crate that is linked. The workspace wrapper gives them for members only.
- An empty `RUSTC_WORKSPACE_WRAPPER` in the environment switches the configured wrapper off without a message. The
  library's own refusal was meant to catch that. Setting the flag by hand in `RUSTFLAGS` gets past it, as page 10 says.
