import AuditFixture.Later

/-!
# A small library that looks like an extraction by Aeneas

For `AuditTest.lean` only. It has an axiom that the tests have to see refused; no theorem
of tauten imports it.
-/

open Aeneas Aeneas.Std Result

namespace fixture

/-- [fixture::LIMIT]
    Source: 'src/lib.rs', lines 1:0-1:1 -/
@[global_simps, irreducible] def LIMIT : Result Std.U32 := ok 1#u32

/-- [fixture::step]: loop body 0:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def step_loop.body (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::step]: loop 0:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def step_loop (x : Std.U32) : Result Std.U32 := step_loop.body x

/-- [fixture::step]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def step (x : Std.U32) : Result Std.U32 := step_loop x

/-- [fixture::step_loop_guard]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def step_loop_guard (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::step::{impl core::ops::function::Fn<(u32,), u32> for fixture::step::{closure}}::call]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def step.closure.Insts.CoreOpsFunctionFn.call (x : Std.U32) : Result Std.U32 := ok x

/-! Functions with the names of what Aeneas and Lean make, without the text of one. -/

/-- [fixture::is_even_loop]: loop 0:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def is_even_loop_loop (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::is_even_loop]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def is_even_loop (x : Std.U32) : Result Std.U32 := is_even_loop_loop x

/-- [fixture::is_even]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def is_even (x : Std.U32) : Result Std.U32 := is_even_loop x

/-- [fixture::is_even::{impl core::ops::function::Fn<(u32,), u32> for fixture::is_even::{closure}}::call]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def is_even.closure.Insts.CoreOpsFunctionFn.call (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::step::{impl fixture::Inner for fixture::Counter}::inside]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def step.Counter.inside (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::step::closure]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def step.closure (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::mk]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def mk (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::rec]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def rec (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::_accept]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def _accept (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::closed]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
opaque closed (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::Counter] -/
structure Counter where
  value : Std.U32

/-- [fixture::{fixture::Counter}::bump]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
def Counter.bump (c : Counter) : Result Counter := ok c

def untold (x : Std.U32) : Result Std.U32 := ok x

/-- [fixture::foreign]:
    Source: 'src/lib.rs', lines 1:0-1:1 -/
axiom foreign : Std.U32 → Result Std.U32

end fixture

namespace AuditFixture

theorem step_total (x : Std.U32) : fixture.step x = ok x := rfl

theorem is_even_loop_total (x : Std.U32) : fixture.is_even_loop_loop x = ok x := rfl

theorem extra (x : Std.U32) : fixture.step x = ok x := rfl

end AuditFixture
