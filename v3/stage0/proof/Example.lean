import Statement
/-! Small runs, for the theorems that a colour is reached and that a wrong copy is refused. -/
open Aeneas Aeneas.Std Result
namespace translated.Example
open verdict hashes coverage

def hash (b : U8) : Hash256 := Array.make 32#usize (List.replicate 32 b)
def zero := hash 0#u8
def one := hash 1#u8
def vec {T : Type} (l : List T) (h : l.length ≤ 2 := by simp) : alloc.vec.Vec T := alloc.vec.Vec.from l (by scalar_tac)
def slice {T : Type} (l : List T) (h : l.length ≤ 2 := by simp) : Slice T := Slice.from l (by scalar_tac)
@[simp] theorem vec_val {T : Type} (l : List T) (h) : (vec l h).val = l := by simp [vec]
@[simp] theorem slice_val {T : Type} (l : List T) (h) : (slice l h).val = l := by simp [slice]
theorem zero_one : zero ≠ one := fun h => by
  have := congrArg (·.val[0]?) h
  simp [zero, one, hash, List.replicate] at this
def theRun : run.RunId := Array.make 16#usize (List.replicate 16 0#u8)
def another : run.RunId := Array.make 16#usize (List.replicate 16 1#u8)
theorem two_runs : another ≠ theRun := fun h => by
  have := congrArg (·.val[0]?) h
  simp [theRun, another, List.replicate] at this
def claim (c : Hash256) : ClaimId := ⟨zero, c, zero⟩
def theJob (p : Purpose) : Job := ⟨claim zero, .Tool, 0#u32, zero, p⟩
def header : Header := ⟨1#u32, zero, ⟨zero, zero, vec [], vec [], true, .Abort, zero, vec []⟩, theRun⟩
def wide : Grant := ⟨.All, .Kernel, vec []⟩
def narrow : Grant := ⟨.Sampled 1#u64 zero 0#u64, .Sampler, vec [zero]⟩
/-- One job, and no cache. -/
def plan (g : Grant) (p : Purpose := .Show) : Plan := ⟨header, false, vec [⟨theJob p, zero, g⟩]⟩
def file (e : Evidence) (p : Purpose := .Show) : Found := ⟨⟨theJob p, e⟩, zero, theRun⟩
def byKernel (assumed : Hashes) : Evidence := .Held .All .Kernel assumed
end translated.Example
