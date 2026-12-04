-- A hand-written stand-in for the Aeneas translation of own-kernel, in the
-- shape Aeneas emits: the fixture runs no extraction (see proofs/gate.sh).
-- tauten reads it only to bind each claim to its declarations.
-- [own_kernel]
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace own_kernel

/-- [own_kernel::half_pair]:
    Source: 'own-kernel/src/lib.rs', lines 8:0-15:1
    Visibility: public -/
def half_pair (values : Slice Std.U32) : Result Std.U32 := do
  let i := Slice.len values
  if i < 2#usize
  then ok 0#u32
  else
    let i1 ← Slice.index_usize values 0#usize
    let a ← i1 / 2#u32
    let i2 ← Slice.index_usize values 1#usize
    let b ← i2 / 2#u32
    a + b

/-- [own_kernel::triple]:
    Source: 'own-kernel/src/lib.rs', lines 19:0-21:1
    Visibility: public -/
def triple (a : Std.U32) : Result Std.U32 := do
  a * 3#u32

end own_kernel
