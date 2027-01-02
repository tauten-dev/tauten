import Translated.Funs
import Spec3.P07Ratchet
import Mathlib.Data.Finset.Sort
/-!
What stage 0 shows of the translated crate: `Everything`, at the end. Numbers stand in `Judge` for everything that is only compared;
`Names` is any such numbering. A coverage of the Rust is the set of its points. The types of the translation have no private fields, so
"code outside the crate can build it" is said here: `Made...` says that a value came from its constructor.
-/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
noncomputable section
open verdict hashes coverage

/-- No draw, or no run: no coverage. -/
def Empty : Points → Prop
  | .Sampled n _ _ => n.val = 0
  | .Replayed runs => runs.val = []
  | _ => False
/-- `Coverage::includes`, as a statement about the fields. -/
def Includes (a b : Points) : Prop := match a, b with
  | .All, _ => True
  | .Sampled n g s, .Sampled m g' s' => (g = g' ∧ s = s') ∧ m.val ≤ n.val
  | .Bounded n d, .Bounded m d' => d = d' ∧ m.val ≤ n.val
  | .Replayed runs, .Replayed wanted => wanted.val ⊆ runs.val
  | _, _ => False
/-- `meets`, as a statement about the fields. -/
def Meets : Evidence → Minimum → Prop
  | .Held c b a, .Need w bases allowed => Includes c w ∧ b ∈ bases.val ∧ a.val ⊆ allowed.val
  | _, _ => False

/-- The byte at `i`, as a number. -/
def byte (a : Hash256) (i : ℕ) : ℕ := (a.val[i]?).elim 0 (·.val)
/-- The first byte that differs decides. -/
def Before (a b : Hash256) : Prop := ∃ i < 32, (∀ j < i, byte a j = byte b j) ∧ byte a i < byte b i
/-- Sorted, no duplicates. In the Rust, `Hashes::checked` makes sure of it. -/
def Rising (l : List Hash256) : Prop := l.Pairwise Before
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
  run : run.RunId → ℕ
  claim_inj : claim.Injective
  issuer_inj : issuer.Injective
  hash_inj : hash.Injective
  bytes_inj : bytes.Injective
  point_inj : point.Injective
  run_inj : run.Injective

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
def points : Points → Option (Finset ℕ)
  | .Sampled k g s => some ((Finset.range k.val).image fun i => n.point (.draw g s i))
  | .Bounded k d => some ((Finset.range (k.val + 1)).image fun i => n.point (.value d i))
  | .Replayed runs => some (runs.val.toFinset.image fun r => n.point (.run r))
  | .All => none
def cov (c : Points) : Spec3.Judge.Cov := match points n c with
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
def recordOf (r : Record) : Spec3.Judge.Record := ⟨jobOf n r.job, evidence n r.evidence⟩
def obOf (o : Obligation) : Spec3.Judge.Ob := (n.claim o.claim, minimum n o.minimum)
def foundOf (f : Found) : Spec3.Judge.Found := ⟨recordOf n f.record, n.hash f.key, n.run f.run⟩
def grantOf (g : Grant) : Spec3.Judge.Grant := ⟨cov n g.cover, base g.base, fset (g.assumes.val.toFinset.image n.hash)⟩
/-- The run of a plan. The key and the grant of a job are those of its entry; for a job without an entry they are never asked for. -/
def runOf (plan : Plan) : Spec3.Judge.Run where
  nonce := n.run plan.header.run
  cache := plan.cache
  plan := plan.jobs.val.map fun p => jobOf n p.job
  key j := ((plan.jobs.val.find? fun p => jobOf n p.job = j).map fun p => n.hash p.key).getD 0
  grant j := ((plan.jobs.val.find? fun p => jobOf n p.job = j).map fun p => grantOf n p.grant).getD ⟨.all, 0, fset ∅⟩
def colour : Verdict → Spec3.Judge.Color
  | .Green _ => .green
  | .Red _ => .red

/-! ## What code outside the crate can build -/
def MadeSet (s : Hashes) : Prop := ∃ l, Hashes.checked l = ok (some s)
def MadeCover (c : Coverage) : Prop := ∃ p, (∀ runs, p = .Replayed runs → MadeSet runs) ∧ Coverage.checked p = ok (some c)
def MadeEvidence (e : Evidence) : Prop := ∀ c b a, e = .Held c b a → MadeCover c ∧ MadeSet a
def MadeMinimum (m : Minimum) : Prop := ∀ c b a, m = .Need c b a → MadeCover c ∧ MadeSet a
def MadePlan (plan : Plan) : Prop := ∃ header cache jobs, (∀ p ∈ jobs.val, MadeCover p.grant.cover ∧ MadeSet p.grant.assumes) ∧
  Plan.checked header cache jobs = ok (some plan)
/-- A list of values of 16 bytes or more that lies in memory. In Rust a slice takes at most `isize::MAX` bytes, which is less than this. -/
def InMemory {T : Type} (l : List T) : Prop := 16 * l.length ≤ Usize.max
structure Built (pl : Plan) (owed : List Obligation) (found : List Found) (errors : List RunError) : Prop where
  plan : MadePlan pl
  asks : ∀ o ∈ owed, MadeMinimum o.minimum
  shows : ∀ f ∈ found, MadeEvidence f.record.evidence
  fits : InMemory errors ∧ InMemory pl.jobs.val ∧ InMemory owed

/-! ## What is shown -/
/-- **The entry**: the colour of `Run.judge`, or red because a job is about a claim that nobody owes. A green names the run and the tree. -/
def IsTheJudge : Prop := ∀ (n : Names) (error : RunError → ℕ) (plan : Plan) (owed : Slice Obligation) (found : Slice Found)
    (errors : Slice RunError) (_ : Built plan owed.val found.val errors.val),
    ∃ v, verdict.verdict plan owed found errors = ok v ∧
      colour v = (if ∀ p ∈ plan.jobs.val, ∃ o ∈ owed.val, o.claim = p.job.claim then
        (runOf n plan).judge (owed.val.map (obOf n)) (found.val.map (foundOf n)) (errors.val.map error) else .red) ∧
      ∀ g, v = .Green g → g.run = plan.header.run ∧ g.tree = plan.header.tree
/-- **What lasts**: of a green, `Ratchet.lasting` of the records that were admitted, and each of them held. -/
def LastsFromGreen : Prop := ∀ (n : Names) (plan : Plan) (owed : Slice Obligation) (found : Slice Found) (errors : Slice RunError)
    (_ : Built plan owed.val found.val errors.val) (g : Green), verdict.verdict plan owed found errors = ok (.Green g) →
    g.lasting.val.map (fun l => (n.claim l.claim, evidence n l.evidence)) =
      (Spec3.Ratchet.lasting ((runOf n plan).admit (found.val.map (foundOf n)))).map (fun l => (l.record.job.claim, l.record.ev)) ∧
    ∀ l ∈ g.lasting.val, ∃ c b a, l.evidence = .Held c b a
/-- What a refusal of `validate` says of the record. -/
def Fails (plan : Plan) (f : Found) : Invalid → Prop
  | .NoSuchJob => ∀ p ∈ plan.jobs.val, p.job ≠ f.record.job
  | .AnotherKey => ∃ p ∈ plan.jobs.val, p.job = f.record.job ∧ p.key ≠ f.key
  | .AnotherRun => f.run ≠ plan.header.run ∧ ¬ (plan.cache ∧ f.record.job.purpose = .Show)
  | .AnotherBase => ∃ p ∈ plan.jobs.val, p.job = f.record.job ∧ ∃ c b a, f.record.evidence = .Held c b a ∧ b ≠ p.grant.base
  | .TooMuch => ∃ p ∈ plan.jobs.val, p.job = f.record.job ∧ ∃ c b a, f.record.evidence = .Held c b a ∧ ¬ Includes p.grant.cover c
  | .HidesAnAssumption => ∃ p ∈ plan.jobs.val, p.job = f.record.job ∧
      ∃ c b a, f.record.evidence = .Held c b a ∧ ¬ p.grant.assumes.val ⊆ a.val
/-- **The validation**: it lets a record through if and only if `Run.valid` does, and what it says of another one is so. -/
def ValidateIsValid : Prop := ∀ (n : Names) (plan : Plan) (f : Found) (_ : MadePlan plan) (_ : MadeEvidence f.record.evidence),
    ∃ r, validate plan f = ok r ∧ (r = .Ok () ↔ (runOf n plan).valid (foundOf n f) = true) ∧ ∀ i, r = .Err i → Fails plan f i
/-- What each reason says of the inputs. -/
def Says (plan : Plan) (owed : List Obligation) (rs : List Record) (errors : List RunError) : Reason → Prop
  | .Error e => e ∈ errors
  | .NothingAskedFor => ∀ o ∈ owed, o.minimum = .Waived
  | .NotOwed j => (∃ p ∈ plan.jobs.val, p.job = j) ∧ ∀ o ∈ owed, o.claim ≠ j.claim
  | .NotConcluded j => (∃ p ∈ plan.jobs.val, p.job = j) ∧ ∀ r ∈ rs, r.job ≠ j
  | .Conflict j => (∃ p ∈ plan.jobs.val, p.job = j) ∧ ∃ r ∈ rs, ∃ r' ∈ rs, r.job = j ∧ r'.job = j ∧ r.evidence ≠ r'.evidence
  | .Refuted c => (∃ o ∈ owed, o.claim = c) ∧ ∃ r ∈ rs, r.job.claim = c ∧ ∃ w, r.evidence = .Refuted w
  | .NotShown c => (∀ r ∈ rs, r.job.claim = c → ∀ w, r.evidence ≠ .Refuted w) ∧
      ∃ o ∈ owed, o.claim = c ∧ o.minimum ≠ .Waived ∧ o.minimum ≠ .Structural ∧ ∀ r ∈ rs, r.job.claim = c → ¬ Meets r.evidence o.minimum
/-- The records that `validate` lets through. -/
def admitted (plan : Plan) (found : List Found) : List Record := (found.filter fun f => validate plan f = ok (.Ok ())).map (·.record)
/-- **The reasons**: a red has at least one, and they are exactly those that are true of the inputs. -/
def TheReasons : Prop := ∀ (plan : Plan) (owed : Slice Obligation) (found : Slice Found) (errors : Slice RunError)
    (_ : Built plan owed.val found.val errors.val) (red : alloc.vec.Vec Reason), verdict.verdict plan owed found errors = ok (.Red red) →
    red.val ≠ [] ∧ ∀ x, x ∈ red.val ↔ Says plan owed.val (admitted plan found.val) errors.val x
/-- **The functions that owe nothing**: exactly those of `Judge.unchecked`, in their order. -/
def UncheckedIsExact : Prop := ∀ (n : Names) (about : ℕ → ℕ) (_ : ∀ c, about (n.claim c) = n.hash c.subject) (functions : Slice Hash256)
    (owed : Slice Obligation), ∃ out, unchecked functions owed = ok out ∧
      out.val.map n.hash = Spec3.Judge.unchecked (functions.val.map n.hash) about (owed.val.map (obOf n))
/-- **The comparisons** that a caller can ask for. -/
def Compares : Prop := ∀ n : Names,
  (∀ a b, MadeCover a → MadeCover b → ∃ r, Coverage.includes a b = ok r ∧ r = Spec3.Judge.covLe (cov n b) (cov n a)) ∧
  ∀ e m, MadeEvidence e → MadeMinimum m → ∃ r, meets e m = ok r ∧ r = Spec3.Judge.meets (evidence n e) (minimum n m)
/-- **The constructors**: each gives its argument back, for exactly the arguments that the definition can take. -/
def Constructors : Prop :=
  (∀ l, Hashes.checked l = ok (if Rising l.val then some l else none)) ∧
  (∀ c, Coverage.checked c = ok (if Empty c then none else some c)) ∧
  ∀ header cache jobs, Plan.checked header cache jobs =
    ok (if (jobs.val.map (·.job)).Nodup then some { header, cache, jobs } else none)
/-- So the key and the grant of each entry are those of its job in the run. -/
def EntriesHold : Prop := ∀ (n : Names) (plan : Plan), MadePlan plan → ∀ p ∈ plan.jobs.val,
    (runOf n plan).key (jobOf n p.job) = n.hash p.key ∧ (runOf n plan).grant (jobOf n p.job) = grantOf n p.grant
/-- What a value says of itself is what is in it. -/
def Accessors : Prop :=
  (∀ b, run.RunId.drawn b = ok b ∧ run.RunId.bytes b = ok b) ∧ (∀ s, Hashes.list s = ok (alloc.vec.Vec.deref s)) ∧
  (∀ c, Coverage.points c = ok c) ∧
  (∀ p, Plan.impl.header p = ok p.header ∧ Plan.impl.cache p = ok p.cache ∧ Plan.impl.jobs p = ok (alloc.vec.Vec.deref p.jobs)) ∧
  (∀ g, Green.impl.run g = ok g.run ∧ Green.impl.tree g = ok g.tree ∧ Green.impl.lasting g = ok (alloc.vec.Vec.deref g.lasting)) ∧
  ∀ l, Lasting.impl.claim l = ok l.claim ∧ Lasting.impl.evidence l = ok l.evidence
/-- **All of it.** A wrong copy of the crate is shown not to have this. -/
structure Everything : Prop where
  judge : IsTheJudge
  lasts : LastsFromGreen
  validate : ValidateIsValid
  reasons : TheReasons
  unchecked : UncheckedIsExact
  compares : Compares
  constructors : Constructors
  entries : EntriesHold
  accessors : Accessors
/-- It is not about nothing: there are such numbers, and values that the constructors made give a green with something that lasts, and a red. -/
def Reached : Prop := Nonempty Names ∧ (∀ n : Names, ∃ about : ℕ → ℕ, ∀ c, about (n.claim c) = n.hash c.subject) ∧
  (∃ plan owed found errors g, Built plan owed.val found.val errors.val ∧ verdict.verdict plan owed found errors = ok (.Green g) ∧
    g.lasting.val ≠ []) ∧
  ∃ plan owed found errors red, Built plan owed.val found.val errors.val ∧ verdict.verdict plan owed found errors = ok (.Red red)
end
end translated
