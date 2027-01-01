import Aeneas

/-! A second module of the library, because a check must not stop after the first. -/

open Aeneas Aeneas.Std Result

/-- [fixture::inner::last]:
    Source: 'src/inner.rs', lines 1:0-1:1 -/
def fixture.inner.last (x : Std.U32) : Result Std.U32 := ok x
