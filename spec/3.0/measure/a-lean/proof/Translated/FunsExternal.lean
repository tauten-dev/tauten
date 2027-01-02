-- Written by hand, from the translator's template: what each function of the standard library is taken to do. Trusted.
module
public import Aeneas
public import Translated.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open translated
noncomputable section
open scoped Classical

/-- The first two elements that differ decide. -/
def lexicographic {T : Type} (cmp : T → T → Result Ordering) : List T → List T → Result Ordering
  | a :: l, b :: m => do
    let o ← cmp a b
    if o = Ordering.eq then lexicographic cmp l m else ok o
  | _, _ => ok .eq

@[rust_fun "core::array::{core::cmp::Ord<[@T; @N]>}::cmp"]
def Array.Insts.CoreCmpOrd.cmp
  {T : Type} {N : Std.Usize} (cmpOrdInst : core.cmp.Ord T) :
  Array T N → Array T N → Result Ordering :=
  fun a b => lexicographic cmpOrdInst.cmp a.val b.val

@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
def Pair.Insts.CoreCmpPartialEqPair.eq
  {U : Type} {T : Type} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  (U × T) → (U × T) → Result Bool :=
  fun a b => do
    let same ← cmpPartialEqInst.eq a.1 b.1
    if same then cmpPartialEqInst1.eq a.2 b.2 else ok false

@[rust_fun
  "alloc::collections::btree::set::{core::cmp::PartialEq<alloc::collections::btree::set::BTreeSet<@T, @A>, alloc::collections::btree::set::BTreeSet<@T, @A>>}::eq"]
def alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
  {T : Type} {A : Type} (corecmpPartialEqInst : core.cmp.PartialEq T T)
  (coreallocAllocatorCloneInst : core.alloc.AllocatorClone A) :
  alloc.collections.btree.set.BTreeSet T A →
    alloc.collections.btree.set.BTreeSet T A → Result Bool :=
  fun a b => ok (decide (a.items = b.items))

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::contains"]
def alloc.collections.btree.set.BTreeSet.contains
  {T : Type} {A : Type} {Q : Type} (coreallocAllocatorCloneInst :
  core.alloc.AllocatorClone A) (coreborrowBorrowInst : core.borrow.Borrow T Q)
  (corecmpOrdInst : core.cmp.Ord T) (corecmpOrdInst1 : core.cmp.Ord Q) :
  alloc.collections.btree.set.BTreeSet T A → Q → Result Bool :=
  fun s q => ok (decide (∃ x ∈ s.items, coreborrowBorrowInst.borrow x = ok q))

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::is_subset"]
def alloc.collections.btree.set.BTreeSet.is_subset
  {T : Type} {A : Type} (coreallocAllocatorCloneInst :
  core.alloc.AllocatorClone A) (corecmpOrdInst : core.cmp.Ord T) :
  alloc.collections.btree.set.BTreeSet T A →
    alloc.collections.btree.set.BTreeSet T A → Result Bool :=
  fun a b => ok (decide (a.items ⊆ b.items))

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::is_superset"]
def alloc.collections.btree.set.BTreeSet.is_superset
  {T : Type} {A : Type} (coreallocAllocatorCloneInst :
  core.alloc.AllocatorClone A) (corecmpOrdInst : core.cmp.Ord T) :
  alloc.collections.btree.set.BTreeSet T A →
    alloc.collections.btree.set.BTreeSet T A → Result Bool :=
  fun a b => ok (decide (b.items ⊆ a.items))

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::is_empty"]
def alloc.collections.btree.set.BTreeSet.is_empty
  {T : Type} {A : Type} (coreallocAllocatorCloneInst :
  core.alloc.AllocatorClone A) :
  alloc.collections.btree.set.BTreeSet T A → Result Bool :=
  fun a => ok (decide (a.items = ∅))

@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqString.eq
  : String → String → Result Bool :=
  fun a b => ok (decide (a = b))

@[rust_fun
  "alloc::string::{core::cmp::PartialOrd<alloc::string::String, alloc::string::String>}::partial_cmp"]
def alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp
  : String → String → Result (Option Ordering) :=
  fun a b => ok (some (compare a b))

@[rust_fun
  "alloc::string::{core::cmp::Eq<alloc::string::String>}::assert_fields_are_eq"]
def alloc.string.String.Insts.CoreCmpEq.assert_fields_are_eq
  : String → Result Unit :=
  fun _ => ok ()

@[rust_fun "alloc::string::{core::cmp::Ord<alloc::string::String>}::cmp"]
def alloc.string.String.Insts.CoreCmpOrd.cmp
  : String → String → Result Ordering :=
  fun a b => ok (compare a b)

@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone : String → Result String :=
  fun a => ok a

@[rust_fun
  "alloc::vec::{core::iter::traits::collect::IntoIterator<&'a alloc::vec::Vec<@T>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter"]
def SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  {T : Type} (A : Type _) :
  alloc.vec.Vec T → Result (core.slice.iter.Iter T) :=
  fun v => SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter (alloc.vec.Vec.deref v)

