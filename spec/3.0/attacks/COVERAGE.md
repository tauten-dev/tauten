# Coverage: what the compiled form can hold, and what the design has a fact for

Evidence for one decision: whether the reader lists what is dangerous, as page 1 does, or lists what is
allowed and calls everything else `unknown`. The decision is taken: the lists of what is allowed are in
[`../fragment/`](../fragment/), and this page is the evidence that they started from. The second table of this page is a walk through the language and the
standard library; the first is complete by construction, because `probe/src/variants.rs` matches every variant of
the pinned compiler without a wildcard, and `run.sh` fails if one has no line here.

Each line gives the **worst** case that was found for it:

| Verdict | Means | Compiled form | Language and library |
|---|---|---|---|
| covered | a fact holds it and a rule reads that fact | 27 | 31 |
| no row | no relation of page 1 holds it, or only for some of its uses | 53 | 24 |
| row, no rule | a relation holds it, and no rule asks the question that matters | 12 | 13 |
| cannot break | safe code cannot use it against E4, C, rule B, rule I, rule NV or Lemma 10.4 | 59 | 8 |
| | total | 151 | 76 |

Names in backticks that start with `e4-`, `c-`, `b-`, `n-`, `i-`, `l-` or `s-` are attacks of this corpus. "Not run"
marks a verdict that was reached by reading only. No other verdict that names no attack was run either.

## The compiled form

### StatementKind

| Construct | Verdict | Why |
|---|---|---|
| `StatementKind::Assign` | no row | `make` has the assignment to a field of T; a write below that field or through a `&mut` to it is no row of T: `c-nested-field`, `c-pattern-ref-mut` |
| `StatementKind::FakeRead` | cannot break | erased before the program runs |
| `StatementKind::SetDiscriminant` | no row | changes which variant a value is; page 1 does not name it. Here the compiler produces it only inside coroutines |
| `StatementKind::StorageLive` | cannot break | storage only; safe code cannot observe it |
| `StatementKind::StorageDead` | cannot break | storage only; safe code cannot observe it |
| `StatementKind::PlaceMention` | cannot break | erased before the program runs |
| `StatementKind::AscribeUserType` | cannot break | erased before the program runs |
| `StatementKind::Coverage` | cannot break | erased before the program runs |
| `StatementKind::Intrinsic` | row, no rule | see `NonDivergingIntrinsic` |
| `StatementKind::ConstEvalCounter` | cannot break | erased before the program runs |
| `StatementKind::Nop` | cannot break | erased before the program runs |
| `StatementKind::BackwardIncompatibleDropHint` | cannot break | erased before the program runs |

### NonDivergingIntrinsic

| Construct | Verdict | Why |
|---|---|---|
| `NonDivergingIntrinsic::Assume` | cannot break | `unsafe` only; a false assumption is undefined behaviour, which C3 is about |
| `NonDivergingIntrinsic::CopyNonOverlapping` | no row | `unsafe` only: a write through a raw pointer that is neither `deref_raw` nor an assignment. C3 needs a row for it |

### Rvalue

| Construct | Verdict | Why |
|---|---|---|
| `Rvalue::Use` | cannot break | moves or copies; the operand decides |
| `Rvalue::Repeat` | cannot break | copies a value that exists |
| `Rvalue::Ref` | no row | a `&mut` borrow of a field of T is the commonest way past Theorem C: `c-field-method`, `c-field-getter-mut`, `c-take-field` |
| `Rvalue::ThreadLocalRef` | covered | `static`, if the reader counts it as the use of a global; page 1 does not say. Nightly only in a product |
| `Rvalue::RawPtr` | no row | the address of a value becomes a value: `e4-ptr-order` |
| `Rvalue::Cast` | no row | see `CastKind` |
| `Rvalue::BinaryOp` | no row | see `BinOp` |
| `Rvalue::UnaryOp` | cannot break | see `UnOp` |
| `Rvalue::Discriminant` | cannot break | a function of the value |
| `Rvalue::Aggregate` | no row | see `AggregateKind` |
| `Rvalue::CopyForDeref` | cannot break | moves or copies; the operand decides |
| `Rvalue::WrapUnsafeBinder` | cannot break | unstable, and made by `unsafe` code |
| `Rvalue::Reborrow` | no row | unstable: a second form of `&mut` borrow, for user types. Not run |

### TerminatorKind

| Construct | Verdict | Why |
|---|---|---|
| `TerminatorKind::Goto` | no row | no relation holds the control-flow graph, and three rules ask for it: "no loop" (4.6), I3 and I4. `e4-diverges` shows that the body's own graph is not enough |
| `TerminatorKind::SwitchInt` | no row | as `Goto`; "has a branch" (4.6) asks for it too |
| `TerminatorKind::UnwindResume` | cannot break | the end of a path that a `panic` row began |
| `TerminatorKind::UnwindTerminate` | cannot break | the end of a path that a `panic` row began |
| `TerminatorKind::Return` | cannot break |  |
| `TerminatorKind::Unreachable` | cannot break |  |
| `TerminatorKind::Drop` | row, no rule | `drop` and `call`; a trait object hides the type that ends: `c-oblig-dyn`. Under `panic = "abort"` the path is not there: `c-oblig-panic-abort` |
| `TerminatorKind::Call` | row, no rule | `call` or `indirect`. A reference to an unfinished T in its arguments is read by no rule: `c-constructor-exposes`; an unwind out of it neither: `c-unwind-mid-change` |
| `TerminatorKind::TailCall` | no row | a call that is not a `Call` (unstable `become`). A reader that matches on `Call` misses the edge; the count of F3 finds it only if it counts both |
| `TerminatorKind::Assert` | covered | `op` |
| `TerminatorKind::Yield` | no row | a suspended body keeps its locals, obligations included, for as long as somebody else likes. Not run |
| `TerminatorKind::CoroutineDrop` | cannot break |  |
| `TerminatorKind::FalseEdge` | cannot break | gone before the optimised form |
| `TerminatorKind::FalseUnwind` | cannot break | gone before the optimised form |
| `TerminatorKind::InlineAsm` | covered | `op`, `asm`; module-level assembly is in no body |

### CastKind

| Construct | Verdict | Why |
|---|---|---|
| `CastKind::PointerExposeProvenance` | covered | `ptr_to_int`, `random`: `e4-ptr-as-usize` |
| `CastKind::PointerWithExposedProvenance` | covered | `int_to_ptr`, `unknown` |
| `CastKind::ReifyFnPointer` | no row | `reify`, unless the conversion is in the body of a `const`: `e4-const-fn-table` |
| `CastKind::UnsafeFnPointer` | cannot break | the result can be called only in `unsafe` code |
| `CastKind::ClosureFnPointer` | no row | `reify`, unless the conversion is in the body of a `const`: `e4-const-fn-table` |
| `CastKind::MutToConstPointer` | no row | an address stays an address and is then compared: `e4-ptr-operators` |
| `CastKind::ArrayToPointer` | no row | an address stays an address and is then compared: `e4-ptr-operators` |
| `CastKind::Unsize` | covered | `reify`, one row per entry of the table. (In a `const` body it has the gap of `ReifyFnPointer`. Not run) |
| `CastKind::IntToInt` | cannot break | a function of the value. What `as` cuts off is a matter for a law |
| `CastKind::FloatToInt` | cannot break | a function of the value. What `as` cuts off is a matter for a law |
| `CastKind::FloatToFloat` | no row | the bits of a NaN are not fixed by the input, as in `e4-float-nan`. Not run for this cast |
| `CastKind::IntToFloat` | cannot break | a function of the value. What `as` cuts off is a matter for a law |
| `CastKind::PtrToPtr` | no row | an address stays an address and is then compared: `e4-ptr-operators` |
| `CastKind::FnPtrToPtr` | no row | the address of a function; two copies of one function can differ. Not run |
| `CastKind::Transmute` | covered | `transmute`, `unknown` |
| `CastKind::BoxDerefTransmute` | cannot break | how the compiler writes `*` of a `Box` |
| `CastKind::Subtype` | no row | changes the type of a function pointer, and with it the key of the join: `e4-fnptr-subtype` |

### AggregateKind

| Construct | Verdict | Why |
|---|---|---|
| `AggregateKind::Array` | cannot break |  |
| `AggregateKind::Tuple` | cannot break |  |
| `AggregateKind::Adt` | covered | `make` |
| `AggregateKind::Closure` | covered | flag `closure` |
| `AggregateKind::Coroutine` | no row | no row says that this function made that body: `i-async-fn`, `n-async` |
| `AggregateKind::CoroutineClosure` | no row | as `Coroutine`. Not run |
| `AggregateKind::RawPtr` | cannot break | the pointer cannot be read in safe code; comparing it is `BinOp` |

### BinOp

| Construct | Verdict | Why |
|---|---|---|
| `BinOp::Add` | no row | on floats the bits of a NaN are not fixed by the inputs: `e4-float-nan`. On integers a function of the values |
| `BinOp::AddUnchecked` | no row | `unsafe` only, and not on the list of 1.3 that is said to have every such operation |
| `BinOp::AddWithOverflow` | cannot break | a function of the values; the `Assert` after it has the row |
| `BinOp::Sub` | no row | on floats the bits of a NaN are not fixed by the inputs: `e4-float-nan`. On integers a function of the values |
| `BinOp::SubUnchecked` | no row | `unsafe` only, and not on the list of 1.3 that is said to have every such operation |
| `BinOp::SubWithOverflow` | cannot break | a function of the values; the `Assert` after it has the row |
| `BinOp::Mul` | no row | on floats the bits of a NaN are not fixed by the inputs: `e4-float-nan`. On integers a function of the values |
| `BinOp::MulUnchecked` | no row | `unsafe` only, and not on the list of 1.3 that is said to have every such operation |
| `BinOp::MulWithOverflow` | cannot break | a function of the values; the `Assert` after it has the row |
| `BinOp::Div` | no row | on floats the bits of a NaN are not fixed by the inputs: `e4-float-nan`. On integers a function of the values |
| `BinOp::Rem` | no row | on floats the bits of a NaN are not fixed by the inputs: `e4-float-nan`. On integers a function of the values |
| `BinOp::BitXor` | cannot break | a function of the values |
| `BinOp::BitAnd` | cannot break | a function of the values |
| `BinOp::BitOr` | cannot break | a function of the values |
| `BinOp::Shl` | cannot break | a function of the values |
| `BinOp::ShlUnchecked` | no row | `unsafe` only, and not on the list of 1.3 that is said to have every such operation |
| `BinOp::Shr` | cannot break | a function of the values |
| `BinOp::ShrUnchecked` | no row | `unsafe` only, and not on the list of 1.3 that is said to have every such operation |
| `BinOp::Eq` | no row | on raw pointers it reads addresses: `e4-ptr-eq`, `e4-ptr-order`, `e4-ptr-operators` |
| `BinOp::Lt` | no row | on raw pointers it reads addresses: `e4-ptr-eq`, `e4-ptr-order`, `e4-ptr-operators` |
| `BinOp::Le` | no row | on raw pointers it reads addresses: `e4-ptr-eq`, `e4-ptr-order`, `e4-ptr-operators` |
| `BinOp::Ne` | no row | on raw pointers it reads addresses: `e4-ptr-eq`, `e4-ptr-order`, `e4-ptr-operators` |
| `BinOp::Ge` | no row | on raw pointers it reads addresses: `e4-ptr-eq`, `e4-ptr-order`, `e4-ptr-operators` |
| `BinOp::Gt` | no row | on raw pointers it reads addresses: `e4-ptr-eq`, `e4-ptr-order`, `e4-ptr-operators` |
| `BinOp::Cmp` | cannot break | a function of the values |
| `BinOp::Offset` | no row | `unsafe` only, and not on the list of 1.3: `slice::as_ptr_range` does it and its caller has an empty effect set, `e4-ptr-range` |

### UnOp

| Construct | Verdict | Why |
|---|---|---|
| `UnOp::Not` | cannot break | a function of the value |
| `UnOp::Neg` | cannot break | a function of the value |
| `UnOp::PtrMetadata` | cannot break | a function of the value |

### Operand

| Construct | Verdict | Why |
|---|---|---|
| `Operand::Copy` | cannot break |  |
| `Operand::Move` | no row | moving the fields out ends a value with no `drop` row: `c-oblig-destructure` |
| `Operand::Constant` | no row | the value of a `const` appears with no row of how it was made or what it points to: `c-const-item`, `e4-const-fn-table` |
| `Operand::RuntimeChecks(UbChecks)` | cannot break | the same for every call in one build |
| `Operand::RuntimeChecks(ContractChecks)` | cannot break | the same for every call in one build |
| `Operand::RuntimeChecks(OverflowChecks)` | no row | the overflow check of a generic function is that of the crate that compiled the copy: `e4-overflow-shared` |

### ProjectionElem

| Construct | Verdict | Why |
|---|---|---|
| `ProjectionElem::Deref` | no row | `deref_raw` for raw pointers; a write through a `&mut` into T has none: `c-pattern-ref-mut` |
| `ProjectionElem::Field` | no row | the last field has a row, keyed by its own type; the T above it has none: `c-nested-field` |
| `ProjectionElem::Index` | no row | an element of an array inside T, as `Field`. Not run |
| `ProjectionElem::ConstantIndex` | no row | an element of an array inside T, as `Field`. Not run |
| `ProjectionElem::Subslice` | no row | an element of an array inside T, as `Field`. Not run |
| `ProjectionElem::Downcast` | cannot break |  |
| `ProjectionElem::OpaqueCast` | cannot break |  |
| `ProjectionElem::UnwrapUnsafeBinder` | cannot break | unstable, `unsafe` only |
| `ProjectionElem::PhantomDeref` | cannot break |  |

### AssertKind

| Construct | Verdict | Why |
|---|---|---|
| `AssertKind::BoundsCheck` | covered | `op`, `assert(k)` |
| `AssertKind::Overflow` | covered | `op`, `assert(k)` |
| `AssertKind::OverflowNeg` | covered | `op`, `assert(k)` |
| `AssertKind::DivisionByZero` | covered | `op`, `assert(k)` |
| `AssertKind::RemainderByZero` | covered | `op`, `assert(k)` |
| `AssertKind::ResumedAfterReturn` | covered | `op`, `assert(other)` |
| `AssertKind::ResumedAfterPanic` | covered | `op`, `assert(other)` |
| `AssertKind::ResumedAfterDrop` | covered | `op`, `assert(other)` |
| `AssertKind::MisalignedPointerDereference` | covered | `op`, `assert(other)` |
| `AssertKind::NullPointerDereference` | covered | `op`, `assert(other)` |
| `AssertKind::NullReferenceConstructed` | covered | `op`, `assert(other)` |
| `AssertKind::InvalidEnumConstruction` | covered | `op`, `assert(other)` |

### TyKind

| Construct | Verdict | Why |
|---|---|---|
| `TyKind::Bool` | covered | rule NV |
| `TyKind::Char` | row, no rule | flag `scalar`; rule B asks only about functions: `b-pub-const`, `b-pub-field`, `b-trait-impl` |
| `TyKind::Int` | row, no rule | flag `scalar`; rule B asks only about functions: `b-pub-const`, `b-pub-field`, `b-trait-impl` |
| `TyKind::Uint` | row, no rule | flag `scalar`; rule B asks only about functions: `b-pub-const`, `b-pub-field`, `b-trait-impl` |
| `TyKind::Float` | row, no rule | flag `scalar`; "equal as data" is not defined for it: `e4-float-zero` |
| `TyKind::Adt` | row, no rule | `part`; a struct escapes rule NV (`n-struct-bool`), a collection shows more than its value (`e4-vec-capacity`, `e4-hashmap-order`) |
| `TyKind::Foreign` | no row | unstable: a foreign type has no flag. Not run |
| `TyKind::Str` | row, no rule | flag `text`; crosses in a static and in a `Deref`: `b-pub-const`, `b-trait-impl` |
| `TyKind::Array` | covered | flag `coll` |
| `TyKind::Pat` | cannot break | unstable, inside the standard library |
| `TyKind::Slice` | covered | flag `coll` |
| `TyKind::RawPtr` | covered | flag `rawptr`; the standard collections all have it: `e4-vec-is-not-data` |
| `TyKind::Ref` | row, no rule | `part`; a reference is data and has an identity: all of `e4-ptr-*` |
| `TyKind::FnDef` | cannot break | the type is the function; the instance knows it |
| `TyKind::FnPtr` | no row | flag `fnptr`; calls are joined by a type that a cast changes: `e4-fnptr-subtype` |
| `TyKind::UnsafeBinder` | cannot break | unstable, made by `unsafe` code |
| `TyKind::Dynamic` | row, no rule | flag `dyn`; `part` ends here: `c-oblig-dyn` |
| `TyKind::Closure` | covered | flag `closure` |
| `TyKind::CoroutineClosure` | no row | no flag: `i-async-fn`, `n-async` |
| `TyKind::Coroutine` | no row | no flag: `i-async-fn`, `n-async` |
| `TyKind::CoroutineWitness` | cannot break |  |
| `TyKind::Never` | cannot break |  |
| `TyKind::Tuple` | row, no rule | `part`; no outcome classes: `n-tuple` |
| `TyKind::Alias` | covered | resolved before the facts; an `impl Trait` in a signature is not on rule B's list, so it is refused |
| `TyKind::Param` | no row | flag `param` where the signature shows it; a parameter that only the body uses, and every constant parameter, has no row: `l-generic-trait`, `i-const-generic-identity`, `i-generic-fn` |
| `TyKind::Bound` | cannot break | not in a compiled body |
| `TyKind::Placeholder` | cannot break | not in a compiled body |
| `TyKind::Infer` | cannot break | not in a compiled body |
| `TyKind::Error` | cannot break | not in a compiled body |

## Language and library

| Feature | Verdict | Why |
|---|---|---|
| `core::ptr::eq`, `addr_eq`, `from_ref` | no row | `e4-ptr-eq`, `e4-ptr-addr-eq`, `e4-index-by-identity` |
| `<`, `max`, `Ord::cmp` on pointers | no row | `e4-ptr-order`, `e4-ptr-operators`, `e4-ptr-range` |
| `as usize`, `addr`, `is_aligned`, `{:p}`, hashing an address | covered | `e4-ptr-as-usize`, `e4-ptr-addr-method`, `e4-ptr-align`, `e4-ptr-format`, `e4-ptr-hash`; the last four only while nobody audits them as harmless |
| trait objects in arguments, `Any`, downcasting | covered | `s-any` |
| trait objects as owners | row, no rule | `c-oblig-dyn` |
| trait objects with default methods | covered | `reify` names the method that is in the table |
| trait objects in a global | covered | `s-static-dyn-cell`, only because the compiler forbids a cell in the initializer's temporary |
| function pointers in arguments | covered | flag `fnptr` |
| function pointers in a `const` table | no row | `e4-const-fn-table` |
| function pointers registered at run time | covered | `s-once-lock` |
| function pointers returned by a trait method | no row | `l-generic-fn-pointer` |
| closures in arguments | covered | `s-closure-argument` |
| closures that own something | covered | `s-oblig-callback`, which also refuses correct code |
| closures that borrow a field | no row | `c-field-method`, second function |
| coroutines, `async` | no row | `i-async-fn`, `n-async` |
| `impl Trait` in argument position | no row | `i-generic-fn` |
| `impl Trait` in return position | covered | not on rule B's list |
| generic functions, trait methods of a parameter | no row | `l-generic-trait`, `i-generic-fn` |
| constant parameters | no row | `i-const-generic-identity` |
| associated constants, `const` items | no row | `c-const-item`, `b-pub-const` |
| `const` with interior mutability | cannot break | `s-const-cell` |
| `const fn` run by the compiler | no row | `e4-float-nan` |
| statics with a cell, `OnceLock`, `LazyLock`, `Mutex` | covered | `s-atomic-static`, `s-once-lock`, `s-lazy-lock` |
| thread-locals | covered | `s-thread-local`, as `unknown` |
| references to statics without a cell | row, no rule | `e4-ptr-eq`: `&A` and `&B` equal as data, two addresses |
| `&'static mut` from `Box::leak` | covered | on the obligation's list; for E4 a `&mut` is an argument like any other |
| unions behind safe interfaces, `MaybeUninit` | no row | `c-oblig-maybe-uninit` |
| ZSTs, `!`, `PhantomData` | cannot break | a marker's variance is another matter: `c-brand-covariant` |
| lifetimes, variance | no row | `c-brand-covariant`; erased, as page 3 says |
| `Rc`, `Arc`, `Weak` identity and counts | covered | `s-rc-count`: not data |
| `Vec`, `String` capacity; `VecDeque` layout | row, no rule | `e4-vec-capacity`, `e4-vecdeque-layout` |
| `HashMap`, `HashSet` order and `Debug` | row, no rule | `e4-hashmap-order` |
| `RandomState` made inside | covered | `s-random-state` |
| `Cow`, and any variant that `==` ignores | row, no rule | `e4-eq-that-ignores` |
| `TypeId`, `type_name`, `size_of`, `align_of` | cannot break | `s-type-facts`; they differ between builds, and the header names the build |
| `Location::caller`, `#[track_caller]` | covered | `s-caller-location`, as an intrinsic without a body |
| `catch_unwind` | covered | `s-catch-unwind`; it lets a broken T out: `c-unwind-mid-change` |
| unwinding through `Drop`, `thread::panicking` | covered | `s-panicking` |
| panic hooks | row, no rule | `e4-default-panic-hook`, `l-panic-hook`: `panic` has a row, and no rule knows that it runs code |
| `panic = "abort"` | no row | `c-oblig-panic-abort` |
| `mem::forget`, `ManuallyDrop::new` | covered | `s-oblig-forget` |
| `Box::into_raw`, other ways to keep a value from its drop | no row | `c-oblig-into-raw` |
| values without drop code | no row | `c-oblig-copy-fields` |
| taking a value apart by a pattern | no row | `c-oblig-destructure`; with drop code the compiler refuses: `s-destructure-with-drop` |
| `mem::swap`, `replace` on a whole T | cannot break | `s-mem-swap` |
| `mem::take`, `swap`, `replace` on a field of T | no row | `c-take-field` |
| storing T in a collection | covered | `c-kept-in-a-list`: covered too well, it refuses correct code |
| `Clone` that lies | row, no rule | `c-derive-clone`: the call is a row, and the closure does not read it |
| `PartialEq` that lies | row, no rule | `e4-eq-that-ignores`, `n-lying-eq` |
| `Ord`, `Hash`, `Borrow` that lie, and the collections that trust them | cannot break | wrong answers, but the same ones for the same input. Not run |
| `Deref` that lies, used in a predicate | covered | 3.3 refuses a predicate whose callees are not the standard library's |
| `Deref`, `From`, `Iterator`, `Display` as boundaries | row, no rule | `b-trait-impl` |
| iterators with a wrong `size_hint` or `len` | cannot break | safe code may not rely on them, and the standard library does not. Not run |
| `Default` | covered | `s-derive-default` |
| `From`, `Into`, `AsMut` for T | covered | traits not on the closed list; an inherent method with the same body passes: `c-field-getter-mut` |
| deserializing field by field | covered | `s-deserialize-by-field` |
| macros that expand to a second constructor | covered | `s-macro-door` |
| dispatch through autoref | cannot break | resolved by the compiler; the instance is a row |
| derives (`Debug`, `Hash`, `PartialEq`) | covered | covered too well: `b-derive-debug`, `n-derived-eq` |
| integer overflow modes | no row | `e4-overflow-shared` |
| `cfg!(debug_assertions)` | covered | F5: the facts and the artifact are one build |
| `as` casts that cut | cannot break | a function of the value |
| floats: `-0.0`, NaN | no row | `e4-float-zero`, `e4-float-nan` |
| recursion, stack overflow | no row | `e4-stack-depth`; no assumption among T1 to T14 either |
| loops that do not end | no row | `e4-diverges` |
| allocators | row, no rule | `e4-global-allocator`; the `try_` forms of allocation make its failure a value, which T13 assumes away |
| environment, arguments, current directory | covered | `s-environment`, `s-current-dir` |
| time | covered | `s-clock` |
| thread and process ids | covered | `s-thread-id`, `s-process-id`; no kind names them |
| threads, sleeping, standard output | covered | `s-threads`, `s-sleep-and-print`; no kind names them, so an honest catalogue entry would be empty |
| `std::hint`, processor features | covered | intrinsics without a body, and a cell in a global of the standard library. Not run |
| code that runs before `main` | no row | `i-before-main` |
| several effects in one call | row, no rule | `i-two-effects-one-call` |
| `env!`, `option_env!` | no row | `i-build-environment` |
| return types: tuple, struct, number, `&mut` parameter | row, no rule | `n-tuple`, `n-struct-bool`, `n-status-code`, `n-out-parameter` |
| return types: an answer inside `Ok` or `Err` | row, no rule | `n-result-bool`, `n-error-variants` |
