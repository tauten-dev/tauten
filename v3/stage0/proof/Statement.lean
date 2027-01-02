import Translated.Funs
import Spec3.P06Interface
import Mathlib.Data.Finset.Sort
/-!
What is to be shown of the translated `verdict`: that it is the judge of `Spec3.P06Interface`, and that its reasons are the true ones.
In `Judge`, numbers stand for everything that the verdict only compares; `Names` is any such numbering. A coverage of the Rust is the
set of its points, and an empty one has none there. Nothing here depends on the body of a translated function.
-/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
noncomputable section
open verdict hashes coverage
abbrev job (r : ValidRecord) := r.found.record.job
abbrev ev (r : ValidRecord) := r.found.record.evidence

/-- No draw, or no run: no coverage. -/
def Empty : Coverage → Prop
  | .Sampled n _ _ => n.val = 0
  | .Replayed runs => runs.val = []
  | _ => False
/-- `Coverage::includes`, as a statement. -/
def Includes (a b : Coverage) : Prop := ¬ Empty a ∧ ¬ Empty b ∧ match a, b with
  | .All, _ => True
  | .Sampled n g s, .Sampled m g' s' => (g = g' ∧ s = s') ∧ m.val ≤ n.val
  | .Bounded n d, .Bounded m d' => d = d' ∧ m.val ≤ n.val
  | .Replayed runs, .Replayed wanted => wanted.val ⊆ runs.val
  | _, _ => False
/-- `meets`, as a statement. -/
def Meets : Evidence → Minimum → Prop
  | .Held c b a, .Need w bases allowed => Includes c w ∧ b ∈ bases.val ∧ a.val ⊆ allowed.val
  | _, _ => False
/-- The record is of this run, and it answers a job of its plan with its key. -/
def OfRun (plan : Plan) (r : ValidRecord) : Prop :=
  r.by = plan.header.run ∧ ∃ p ∈ plan.jobs.val, p.job = job r ∧ p.key = r.found.key

/-- The byte at `i`, as a number. -/
def byte (a : Hash256) (i : ℕ) : ℕ := (a.val[i]?).elim 0 (·.val)
/-- The first byte that differs decides. -/
def Before (a b : Hash256) : Prop := ∃ i < 32, (∀ j < i, byte a j = byte b j) ∧ byte a i < byte b i
/-- Sorted, no duplicates. In the Rust, `Hashes::checked` makes sure of it. -/
def Rising (l : List Hash256) : Prop := l.Pairwise Before
def Sorted : Evidence → Prop
  | .Held c _ a => Rising a.val ∧ match c with | .Replayed runs => Rising runs.val | _ => True
  | _ => True

/-- One input or run that a coverage is about. -/
inductive Point where
  | draw (generator : Hash256) (seed : U64) (i : ℕ)
  | value (domain : Hash256) (i : ℕ)
  | run (r : Hash256)

/-- Numbers for what is only compared; what is not equal gets another number. -/
structure Names where
  claim : ClaimId → ℕ
  issuer : Issuer → ℕ
  hash : Hash256 → ℕ
  bytes : alloc.vec.Vec U8 → ℕ
  point : Point → ℕ
  claim_inj : claim.Injective
  issuer_inj : issuer.Injective
  hash_inj : hash.Injective
  bytes_inj : bytes.Injective
  point_inj : point.Injective

def base : Base → ℕ
  | .Rule => Spec3.Judge.Base.rule
  | .Sampler => Spec3.Judge.Base.sampler
  | .Explorer => Spec3.Judge.Base.explorer
  | .Replayer => Spec3.Judge.Base.replayer
  | .Verifier => Spec3.Judge.Base.verifier
  | .Kernel => Spec3.Judge.Base.kernel
def fset (s : Finset ℕ) : Spec3.Judge.FSet := ⟨s.sort, s.sortedLT_sort.pairwise⟩
theorem mem_fset {s : Finset ℕ} {x} : x ∈ (fset s).items ↔ x ∈ s := Finset.mem_sort _
theorem fset_nil {s : Finset ℕ} (h : s ≠ ∅) : (fset s).items ≠ [] := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 h
  exact List.ne_nil_of_mem (mem_fset.2 hx)

variable (n : Names)
def points : Coverage → Option (Finset ℕ)
  | .Sampled k g s => some ((Finset.range k.val).image fun i => n.point (.draw g s i))
  | .Bounded k d => some ((Finset.range (k.val + 1)).image fun i => n.point (.value d i))
  | .Replayed runs => some (runs.val.toFinset.image fun r => n.point (.run r))
  | .All => none
def cov (c : Coverage) : Spec3.Judge.Cov := match points n c with
  | none => .all
  | some p => if h : p = ∅ then .all else .only (fset p) (fset_nil h)
def evidence : Evidence → Spec3.Judge.Ev
  | .Refuted w => .refuted (n.bytes w)
  | .Held c b a => .held (cov n c) (base b) (fset (a.val.toFinset.image n.hash))
def minimum : Minimum → Spec3.Judge.Min
  | .Waived => .waived
  | .Structural => .structural
  | .Need c bs a => .need (cov n c) (fset (bs.val.toFinset.image base)) (fset (a.val.toFinset.image n.hash))
def purpose : Purpose → Spec3.Judge.Purpose
  | .Show => .evidence
  | .FreshDraw => .fresh
  | .Replay h => .replay (n.hash h)
def jobOf (j : Job) : Spec3.Judge.Job := ⟨n.claim j.claim, n.issuer j.issuer, j.draw.val, n.hash j.configuration, purpose n j.purpose⟩
def recordOf (r : ValidRecord) : Spec3.Judge.Record := ⟨jobOf n (job r), evidence n (ev r)⟩
def obOf (o : Obligation) : Spec3.Judge.Ob := (n.claim o.claim, minimum n o.minimum)
def colour : Verdict → Spec3.Judge.Color
  | .Green _ => .green
  | .Red _ => .red

/-- What was covered is something. `validate` refuses the other records. -/
def Covers : Evidence → Prop
  | .Held c _ _ => ¬ Empty c
  | _ => True
def Asks : Minimum → Prop
  | .Need c _ _ => ¬ Empty c
  | _ => True


/-- **The colour**, for all records: green exactly when each is of this run and the judge says green. A green names the run and the tree. -/
def IsTheJudge : Prop := ∀ (n : Names) (error : RunError → ℕ) (plan : Plan) (owed : Slice Obligation)
    (rs : Slice ValidRecord) (errors : Slice RunError)
    (_ : errors.val.length + rs.val.length + plan.jobs.val.length + 1 + owed.val.length ≤ Usize.max)
    (_ : ∀ r ∈ rs.val, Covers (ev r)) (_ : ∀ r ∈ rs.val, Sorted (ev r)) (_ : ∀ o ∈ owed.val, Asks o.minimum),
    ∃ v, verdict.verdict plan owed rs errors = ok v ∧
      colour v = (if ∀ r ∈ rs.val, OfRun plan r then
        Spec3.Judge.judge (owed.val.map (obOf n)) (plan.jobs.val.map fun p => jobOf n p.job) (rs.val.map (recordOf n)) (errors.val.map error)
        else .red) ∧
      ∀ g, v = .Green g → g = ⟨plan.header.run, plan.header.tree⟩

/-- What each reason says of the inputs. -/
def Says (plan : Plan) (owed : List Obligation) (rs : List ValidRecord) (errors : List RunError) : Reason → Prop
  | .Error e => e ∈ errors
  | .NothingAskedFor => ∀ o ∈ owed, o.minimum = .Waived
  | .NotOfThisRun j => ∃ r ∈ rs, job r = j ∧ ¬ OfRun plan r
  | .NotConcluded j => (∃ p ∈ plan.jobs.val, p.job = j) ∧ ∀ r ∈ rs, job r ≠ j
  | .Conflict j => (∃ p ∈ plan.jobs.val, p.job = j) ∧ ∃ r ∈ rs, ∃ r' ∈ rs, job r = j ∧ job r' = j ∧ ev r ≠ ev r'
  | .Refuted c => (∃ o ∈ owed, o.claim = c) ∧ ∃ r ∈ rs, (job r).claim = c ∧ ∃ w, ev r = .Refuted w
  | .NotShown c => (∀ r ∈ rs, (job r).claim = c → ∀ w, ev r ≠ .Refuted w) ∧
      ∃ o ∈ owed, o.claim = c ∧ o.minimum ≠ .Waived ∧ o.minimum ≠ .Structural ∧ ∀ r ∈ rs, (job r).claim = c → ¬ Meets (ev r) o.minimum
/-- **The reasons**: a red has at least one, and they are exactly those that are true of the inputs. -/
def TheReasons : Prop := ∀ (plan : Plan) (owed : Slice Obligation) (rs : Slice ValidRecord) (errors : Slice RunError)
    (_ : errors.val.length + rs.val.length + plan.jobs.val.length + 1 + owed.val.length ≤ Usize.max) (red : alloc.vec.Vec Reason),
    verdict.verdict plan owed rs errors = ok (.Red red) → red.val ≠ [] ∧ ∀ x, x ∈ red.val ↔ Says plan owed.val rs.val errors.val x
end
end translated
