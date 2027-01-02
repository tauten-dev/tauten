-- Written by hand, from the translator's template: what a type of the standard library is taken to be. Trusted.
module
public import Aeneas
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

/-- A `BTreeSet` is the finite set of its elements. Trusted: that the `Ord` of the elements is a lawful order. -/
@[rust_type "alloc::collections::btree::set::BTreeSet"]
structure alloc.collections.btree.set.BTreeSet (T : Type) (A : Type) : Type where
  items : Finset T
