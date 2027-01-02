import Statement
/-! One small run, for the theorems that a colour is reached and that a wrong judge is refused. -/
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
def theJob : Job := ⟨⟨zero, zero, zero⟩, .Tool, 0#u32, zero, .Show⟩
/-- One job, which may show all. -/
def plan : Plan :=
  { header := ⟨1#u32, zero, ⟨zero, zero, vec [], vec [], true, .Abort, zero, vec []⟩, theRun⟩, cache := false
    jobs := vec [⟨theJob, zero, ⟨.All, .Kernel, vec []⟩⟩] }
def record (e : Evidence) : ValidRecord := ⟨⟨⟨theJob, e⟩, zero, theRun⟩, theRun⟩
def owed (c : Coverage) (allowed : Hashes) : Obligation := ⟨theJob.claim, .Need c (vec [.Kernel]) allowed⟩
end translated.Example
