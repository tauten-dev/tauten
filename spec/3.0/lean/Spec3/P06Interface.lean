/-!
# The interface of the verdict

Every type and function that another module needs in order to speak about a verdict, and nothing else: coverage,
evidence, minimum, obligation, job, plan, record, run, and the signature of the judge. The orders are shown to be
orders in `P04Evidence`, the judge to meet its specification in `P06Verdict`, and the table of tiers is in `P12Cache`.

Numbers stand for everything the verdict only compares: a claim (its name: the kind, the subject and the name of the
statement), an issuer (the digest of an engine, or of the running tool), a base, an assumption, a counterexample,
and a **point**. A point is one input of a claim about inputs, and one run of a claim about runs.
-/
namespace Spec3.Judge

/-! ## Finite sets -/

/-- A finite set of numbers, written in one way only: as a list that rises strictly. So equal sets are equal. -/
structure FSet where
  items : List Nat
  rising : items.Pairwise (· < ·)
deriving DecidableEq

def FSet.insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x < y then x :: y :: l else if x = y then y :: l else y :: insert x l

theorem FSet.mem_insert {x y : Nat} {l : List Nat} : y ∈ FSet.insert x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insert]
  | cons z l ih =>
    simp only [insert]
    split
    · simp
    · split
      · rename_i h; subst h; simp
      · simp only [List.mem_cons, ih]; constructor <;> (intro h; rcases h with h | h | h <;> simp [h])

theorem FSet.insert_rising {x : Nat} {l : List Nat} (h : l.Pairwise (· < ·)) :
    (FSet.insert x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insert]
  | cons y l ih =>
    obtain ⟨hy, hl⟩ := List.pairwise_cons.1 h
    simp only [insert]
    split
    · rename_i hxy
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy
      · exact Nat.lt_trans hxy (hy z hz)
    · split
      · exact h
      · refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih hl⟩
        rcases mem_insert.1 hz with rfl | hz
        · omega
        · exact hy z hz

/-- The set of the members of a list. -/
def FSet.of (l : List Nat) : FSet :=
  ⟨l.foldr FSet.insert [], by
    induction l with
    | nil => exact .nil
    | cons x l ih => exact insert_rising ih⟩

instance : Membership Nat FSet := ⟨fun s x => x ∈ s.items⟩
instance (x : Nat) (s : FSet) : Decidable (x ∈ s) := inferInstanceAs (Decidable (x ∈ s.items))
instance : HasSubset FSet := ⟨fun s t => ∀ x, x ∈ s → x ∈ t⟩

/-- Is every member of `s` a member of `t`? -/
def FSet.sub (s t : FSet) : Bool := s.items.all t.items.contains

/-! ## Coverage, evidence, minimum -/

/-- On which points a claim was shown: on these and no others, or on all. The set is never empty, so a sampler
that drew nothing and an explorer that visited nothing have shown nothing. -/
inductive Cov where
  | only (points : FSet) (some : points.items ≠ [])
  | all
deriving DecidableEq

/-- The point is among those the claim was shown on. -/
def Cov.Has : Cov → Nat → Prop
  | .only s _, x => x ∈ s
  | .all, _ => True

/-- `a ⊑ b`: every point of `a` is a point of `b`. Sets are compared, and never their sizes. -/
def covLe : Cov → Cov → Bool
  | _, .all => true
  | .all, .only _ _ => false
  | .only s _, .only t _ => s.sub t

/-- What a result rests on first: the class of the engine. -/
abbrev Base := Nat
namespace Base
/-- a rule over the facts -/
def rule : Base := 0
def sampler : Base := 1
def explorer : Base := 2
/-- replays explored runs on the built artifact -/
def replayer : Base := 3
def verifier : Base := 4
/-- a proof checked by a proof kernel -/
def kernel : Base := 5
end Base

/-- The strengths that a policy and the pages speak of. -/
inductive Strength where | sampled | explored | verified | proved
deriving DecidableEq, Repr

/-- The bases that a minimum of this strength admits. It is the whole of the policy about engines: nothing orders the
engines themselves. -/
def Strength.admits : Strength → FSet
  | .sampled => .of [Base.sampler, Base.explorer, Base.verifier, Base.kernel]
  | .explored => .of [Base.explorer, Base.verifier, Base.kernel]
  | .verified => .of [Base.verifier, Base.kernel]
  | .proved => .of [Base.kernel]

/-- What an engine found out about a claim: a counterexample, or that it held on these points, by this base, under
these further assumptions. That nothing was found out is not evidence: then there is no record. -/
inductive Ev where
  | refuted (witness : Nat)
  | held (cover : Cov) (base : Base) (assumes : FSet)
deriving DecidableEq

/-- The word that a result prints for an evidence. `verified` and `proved` are kept for every point: a verifier that
covered only some points is printed as `explored`, with the points. -/
inductive Label where | refuted | analysed | sampled | explored | replayed | verified | proved | unknown
deriving DecidableEq, Repr

def Ev.label : Ev → Label
  | .refuted _ => .refuted
  | .held .all 4 _ => .verified
  | .held .all 5 _ => .proved
  | .held _ 0 _ => .analysed
  | .held _ 1 _ => .sampled
  | .held _ 2 _ | .held _ 4 _ | .held _ 5 _ => .explored
  | .held _ 3 _ => .replayed
  | _ => .unknown

/-- What is owed for a claim. `waived`: nothing, and the waiver is counted. `structural`: that the statement exists
and is well formed, which the derivation of what is owed has checked; no engine is asked. `need`: evidence that covers
at least `cover`, by one of the bases `admits`, under no assumption outside `allows`. -/
inductive Min where
  | waived
  | structural
  | need (cover : Cov) (admits allows : FSet)
deriving DecidableEq

/-- The evidence is enough for the minimum. Only a `need` is met, and only by evidence that held. -/
def meets : Ev → Min → Bool
  | .held k b e, .need km bm em => covLe km k && decide (b ∈ bm) && e.sub em
  | _, _ => false

/-- The order on evidence: every counterexample is below everything that held; of two that held, the stronger one
covers more, by the same base, under fewer assumptions. No policy enters. -/
def evLe : Ev → Ev → Bool
  | .refuted w, .refuted w' => w == w'
  | .refuted _, .held _ _ _ => true
  | .held _ _ _, .refuted _ => false
  | .held k b e, .held k' b' e' => covLe k k' && b == b' && e'.sub e

/-- The order on minimums: `waived`, then `structural`, then every `need`; a stronger `need` covers more, admits fewer
bases and allows fewer assumptions. -/
def Min.le : Min → Min → Bool
  | .waived, _ => true
  | _, .waived => false
  | .structural, _ => true
  | _, .structural => false
  | .need k b e, .need k' b' e' => covLe k k' && b'.sub b && e'.sub e

/-! ## Obligations, jobs, the plan -/

abbrev Claim := Nat
/-- An error of the run: a fact file missing, an engine that crashed or ran out of its own time. -/
abbrev Err := Nat
/-- This claim is owed, with at least this. -/
abbrev Ob := Claim × Min

inductive Purpose where
  /-- to meet the minimum -/
  | evidence
  /-- to look where no earlier run looked -/
  | fresh
  /-- to run one input again, on which an earlier run of the server saw the claim fail -/
  | replay (witness : Nat)
deriving DecidableEq

/-- What one engine is asked to do. -/
structure Task where
  issuer : Nat
  draw : Nat
  config : Nat
  purpose : Purpose
deriving DecidableEq

/-- A task for one claim. Two jobs are the same only if all five parts are: a second draw by the same sampler is
another job. -/
structure Job where
  claim : Claim
  task : Task
deriving DecidableEq

/-- The jobs that have to come to a conclusion. -/
abbrev Plan := List Job

/-- The plan, from what is owed, the policy's table of tasks, and the jobs that the server's ledger asks for again
(`Ledger.replays`). It is given no result of this run, so no result of this run can change it. A claim that is waived or
structural has no job of its own. -/
def plan (tasks : Claim → Min → List Task) (obs : List Ob) (again : List Job) : Plan :=
  (obs.flatMap fun o => match o.2 with
    | .need _ _ _ => (tasks o.1 o.2).map (Job.mk o.1)
    | _ => []) ++ again

/-! ## Records -/

/-- The conclusion of a job. -/
structure Record where
  job : Job
  ev : Ev
deriving DecidableEq

/-- The most that a job can show when it succeeds: what it was configured to cover, the one base its engine has, and
the assumptions that its result carries in any case. -/
structure Grant where
  cover : Cov
  base : Base
  assumes : FSet

def Grant.ev (g : Grant) : Ev := .held g.cover g.base g.assumes

/-- A record as it is found in a file, before anybody trusts it. -/
structure Found where
  record : Record
  key : Nat
  /-- of the run that wrote it -/
  nonce : Nat
deriving DecidableEq

/-- What is fixed before the first engine is started. -/
structure Run where
  nonce : Nat
  /-- does this tier read a cache? -/
  cache : Bool
  plan : Plan
  /-- the key that this run computes for a job -/
  key : Job → Nat
  grant : Job → Grant

/-- The record answers a job of this plan, for the input the job has now; it was written in this run, or comes from a
cache that this run reads and its job is neither a fresh draw nor a replay; and it claims no more than its job can
show. -/
def Run.valid (run : Run) (f : Found) : Bool :=
  decide (f.record.job ∈ run.plan) && f.key == run.key f.record.job &&
  (f.nonce == run.nonce || (run.cache && decide (f.record.job.task.purpose = .evidence))) &&
  evLe f.record.ev (run.grant f.record.job).ev

/-- The only way from a file to the judge. What is left out is printed as dropped. -/
def Run.admit (run : Run) (found : List Found) : List Record := (found.filter run.valid).map (·.record)

/-! ## The judge -/

inductive Color where | red | green
deriving DecidableEq, Repr

def refutes (R : List Record) (c : Claim) : Bool :=
  R.any fun r => r.job.claim == c && (match r.ev with | .refuted _ => true | _ => false)

/-- One obligation is satisfied. -/
def sat (R : List Record) (o : Ob) : Bool :=
  !refutes R o.1 && (match o.2 with
    | .need _ _ _ => R.any fun r => r.job.claim == o.1 && meets r.ev o.2
    | _ => true)

/-- How an obligation was not met. -/
inductive Failure where
  | refuted (witness : Nat)
  /-- a counterexample that the server could not run again from what was written down. The server says so when it keeps it -/
  | unresolved (witness : Nat)
  /-- this job about the claim has no conclusion, or two that differ -/
  | unanswered (task : Task)
  /-- every job has a conclusion and none is a counterexample, and what was shown is not enough -/
  | unmet
deriving DecidableEq

/-- The job has a conclusion, and no two that differ. -/
def answered (R : List Record) (j : Job) : Bool := R.any (fun r => decide (r.job = j)) &&
  R.all fun r => R.all fun r' => !decide (r.job = j) || !decide (r'.job = j) || decide (r.ev = r'.ev)

/-- Every required job about this claim is answered. -/
def decided (J : Plan) (R : List Record) (c : Claim) : Bool := J.all fun j => j.claim != c || answered R j

/-- **What a run did not see met**: for each obligation every counterexample to its claim, and every job about it that is not
answered; and where there is neither, that the minimum was not met. A counterexample hides no silent job. The colour of the
run, its errors and its end are not asked for. -/
def failures (obs : List Ob) (J : Plan) (R : List Record) : List (Claim × Failure) := obs.flatMap fun o =>
  (R.filterMap fun r => match r.ev with
    | .refuted w => if r.job.claim = o.1 then some (o.1, .refuted w) else none
    | _ => none) ++
  (J.filterMap fun j => if j.claim = o.1 && !answered R j then some (o.1, .unanswered j.task) else none) ++
  if !refutes R o.1 && decided J R o.1 && !sat R o then [(o.1, .unmet)] else []

/-- **The functions that owe nothing**, for the result to name: no claim is owed about them, or only waived ones. `about` gives
the function of a claim. -/
def unchecked (functions : List Nat) (about : Claim → Nat) (obs : List Ob) : List Nat :=
  functions.filter fun f => obs.all fun o => about o.1 != f || decide (o.2 = .waived)

/-- Every required job has a conclusion. -/
def concluded (J : Plan) (R : List Record) : Bool := J.all fun j => R.any fun r => r.job == j

/-- No job has two different conclusions. -/
def agree (R : List Record) : Bool := R.all fun r => R.all fun r' => !(r.job == r'.job) || r.ev == r'.ev

/-- Something was asked for. -/
def asked (obs : List Ob) : Bool := obs.any fun o => !(o.2 == .waived)

/-- The signature of a judge: what is owed, the plan, the admitted records, the errors of the run. -/
abbrev JudgeFn := List Ob → Plan → List Record → List Err → Color

/-- **The judge.** -/
def judge : JudgeFn := fun obs J R X =>
  if X.isEmpty && concluded J R && agree R && asked obs && obs.all (sat R) then .green else .red

/-- The judge as a run uses it: the plan is the run's, and the records are those it admits. -/
def Run.judge (run : Run) (obs : List Ob) (found : List Found) (X : List Err) : Color :=
  Judge.judge obs run.plan (run.admit found) X

/-- How a run ends. A run that passed the time its tier allows has no verdict: it is not red, and it is not green. -/
inductive End where
  | verdict (color : Color)
  | overBudget
deriving DecidableEq

def finish (inTime : Bool) (color : Color) : End := if inTime then .verdict color else .overBudget

/-! ## Tiers -/
namespace Tiers

/-- `a` every build, `b` every test run, `c` before a merge, `d` qualification. -/
inductive Tier where | a | b | c | d
deriving DecidableEq, Repr

/-- A tier and the tiers before it. -/
def Tier.upTo : Tier → List Tier
  | .a => [.a]
  | .b => [.a, .b]
  | .c => [.a, .b, .c]
  | .d => [.a, .b, .c, .d]

/-- No later than. -/
def Tier.le (t t' : Tier) : Prop := t ∈ t'.upTo
instance (t t' : Tier) : Decidable (t.le t') := inferInstanceAs (Decidable (t ∈ t'.upTo))

/-- The claims of the tree, each at the minimum of the tier. The claims do not depend on the tier. -/
def owedAt (m : Tier → Claim → Min) (claims : List Claim) (t : Tier) : List Ob := claims.map fun c => (c, m t c)

theorem mem_owedAt {m claims t c k} : (c, k) ∈ owedAt m claims t ↔ c ∈ claims ∧ k = m t c := by
  simp only [owedAt, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, e, e'⟩ => by subst e; exact ⟨h, e'.symm⟩, fun ⟨h, e⟩ => ⟨c, h, rfl, e.symm⟩⟩

end Tiers

end Spec3.Judge
