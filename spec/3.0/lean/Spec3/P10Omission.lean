import Spec3.P07Ledger
/-!
# Page 10: what can turn a red run green

The claim as first written, with its countermodels, comes first; it is about the verdict as first written, `Verdict`.
The exact list for the judge of 3.0 and what the ratchet sees of it follow.
-/
namespace Spec3.Omission

/-! ## As first written -/

section AsWritten
open Spec3 Spec3.Verdict

/-- A run as the page first spoke of it: the sources of the four kinds, and what the verdict is given. -/
structure Snap where
  code : Nat
  stmts : List Nat
  evid : List Nat
  relax : List Nat
  /-- seconds allowed by the tier -/
  budget : Nat
  ob : List (Claim × Evidence)
  recs : List (Rec Trust)
  err : List Err

def Snap.green (P : Policy) (s : Snap) : Prop := verdict (atLeast P) s.ob s.recs s.err = .green

/-- The four cases of the page, each read as generously as its words allow. -/
def FourCases (P : Policy) (a b : Snap) : Prop :=
  a.code ≠ b.code ∨
  (∃ e ∈ b.evid, e ∉ a.evid) ∨
  (a.stmts ≠ b.stmts ∨ ∃ c m, (c, m) ∈ a.ob ∧ ∀ m', (c, m') ∉ b.ob) ∨
  ((∃ r ∈ b.relax, r ∉ a.relax) ∨ ∃ c m m', (c, m) ∈ a.ob ∧ (c, m') ∈ b.ob ∧ ¬ atLeast P m m' = true)

def snap (ob : List (Claim × Evidence)) (recs : List (Rec Trust)) (err : List Err) : Snap :=
  ⟨1, [1], [1, 2], [], 60, ob, recs, err⟩

/-- **Countermodel 1: an error disappears.** The run took 70 seconds of 60; the tier's budget is raised to
90. None of the four cases. (A tool that did not crash the second time does the same with no edit.) -/
theorem n_false_error_gone : ∃ a b : Snap, ¬ a.green labelPolicy ∧ b.green labelPolicy ∧
    ¬ FourCases labelPolicy a b := by
  refine ⟨snap [(0, .stated)] [(0, .stated)] [1], { snap [(0, .stated)] [(0, .stated)] [] with budget := 90 },
    by unfold Snap.green; decide, by unfold Snap.green; decide, ?_⟩
  rintro (h | ⟨e, he, h⟩ | (h | ⟨c, m, h, h'⟩) | (⟨r, hr, _⟩ | ⟨c, m, m', h, h', hl⟩))
  · exact h rfl
  · exact h he
  · exact h rfl
  · exact h' m h
  · cases hr
  · simp only [snap, List.mem_singleton, Prod.mk.injEq] at h h'
    obtain ⟨rfl, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'; exact hl (by decide)

/-- **Countermodel 2: evidence is taken away.** Two generators sample one law; one of them refutes it. The
author deletes that generator. Nothing was added, no statement or minimum changed; the run turns green. -/
theorem n_false_evidence_removed : ∃ a b : Snap, ¬ a.green labelPolicy ∧ b.green labelPolicy ∧
    b.evid ⊆ a.evid ∧ b.recs ⊆ a.recs ∧ a.err = b.err ∧ ¬ FourCases labelPolicy a b := by
  refine ⟨snap [(0, .stated)] [(0, .stated), (0, .refuted 5)] [],
    { snap [(0, .stated)] [(0, .stated)] [] with evid := [1] },
    by unfold Snap.green; decide, by unfold Snap.green; decide, by decide, by decide, rfl, ?_⟩
  rintro (h | ⟨e, he, h⟩ | (h | ⟨c, m, h, h'⟩) | (⟨r, hr, _⟩ | ⟨c, m, m', h, h', hl⟩))
  · exact h rfl
  · exact h (by simp only [List.mem_singleton] at he; subst he; decide)
  · exact h rfl
  · exact h' m h
  · cases hr
  · simp only [snap, List.mem_singleton, Prod.mk.injEq] at h h'
    obtain ⟨rfl, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'; exact hl (by decide)

/-- **The principle as first written contradicts page 4.** It says what is owed is a function of the code
and the relaxations; page 4 owes each law of a function, for each law present. Whatever else is owed, no function
of the code alone gives that. -/
theorem owed_depends_on_statements (owed : Nat → List Claim → List Claim)
    (h46 : ∀ code laws l, l ∈ laws → l ∈ owed code laws) :
    ¬ ∃ g : Nat → List Claim, ∀ code laws, owed code laws = g code := by
  rintro ⟨g, hg⟩
  have bound : ∀ ls : List Nat, ∃ b, ∀ x ∈ ls, x < b := by
    intro ls
    induction ls with
    | nil => exact ⟨0, by simp⟩
    | cons a ls ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + a + 1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hb x hx; omega
  obtain ⟨b, hb⟩ := bound (g 0)
  have := h46 0 [b] b (by simp)
  rw [hg] at this
  exact Nat.lt_irrefl b (hb b this)

end AsWritten

/-! ## The exact list -/

open Spec3.Judge (Ob Plan Record Job Task Min)

/-- What the judge is given for one run. -/
structure Given where
  obs : List Ob
  plan : Plan
  records : List Record
  errors : List Judge.Err

def Given.color (g : Given) : Judge.Color := Judge.judge g.obs g.plan g.records g.errors

/-- The ways from a red run to a green one. -/
inductive Way where
  /-- there was an error, and there is none -/
  | errorGone
  /-- nothing was asked for, and now something is -/
  | firstDemand
  /-- a required job had no conclusion, and it has one -/
  | jobConcluded
  /-- a required job had no conclusion, and it is not required any more -/
  | jobRemoved
  /-- a job had two conclusions, and one of them is gone -/
  | conflictGone
  /-- an obligation failed, and it is gone or asks for less -/
  | lowered
  /-- a claim that is owed had a counterexample, and that is gone -/
  | refutationGone
  /-- an obligation failed, and there is a new record about its claim -/
  | recordAdded
deriving DecidableEq

def Way.all : List Way :=
  [.errorGone, .firstDemand, .jobConcluded, .jobRemoved, .conflictGone, .lowered, .refutationGone, .recordAdded]

def isRefutation (r : Record) : Bool := match r.ev with
  | .refuted _ => true
  | _ => false

/-- The way was taken from the run `a` to the run `b`. -/
def Way.Taken (a b : Given) : Way → Prop
  | .errorGone => a.errors ≠ [] ∧ b.errors = []
  | .firstDemand => (∀ o ∈ a.obs, o.2 = .waived) ∧ ∃ o ∈ b.obs, o.2 ≠ .waived
  | .jobConcluded => ∃ j ∈ a.plan, (∀ r ∈ a.records, r.job ≠ j) ∧ ∃ r ∈ b.records, r.job = j
  | .jobRemoved => ∃ j ∈ a.plan, (∀ r ∈ a.records, r.job ≠ j) ∧ j ∉ b.plan
  | .conflictGone => ∃ r ∈ a.records, ∃ r' ∈ a.records, r.job = r'.job ∧ r.ev ≠ r'.ev ∧ (r ∉ b.records ∨ r' ∉ b.records)
  | .lowered => ∃ o ∈ a.obs, Judge.sat a.records o = false ∧ ∀ o' ∈ b.obs, o'.1 = o.1 → o.2.le o'.2 = false
  | .refutationGone => ∃ o ∈ a.obs, ∃ r ∈ a.records, r.job.claim = o.1 ∧ isRefutation r = true ∧ r ∉ b.records
  | .recordAdded => ∃ o ∈ a.obs, Judge.sat a.records o = false ∧ ∃ r ∈ b.records, r.job.claim = o.1 ∧ r ∉ a.records

instance (a b : Given) (w : Way) : Decidable (w.Taken a b) := by
  cases w <;> unfold Way.Taken <;> infer_instance

/-- **From red to green there is no other way than these eight.** -/
theorem red_to_green {a b : Given} (red : a.color = .red) (green : b.color = .green) : ∃ w : Way, w.Taken a b := by
  have hg := (Judge.judge_spec _ _ _ _).1 green
  have hr := Judge.red_iff.1 red
  apply Classical.byContradiction
  intro no
  have no : ∀ w : Way, ¬ w.Taken a b := fun w hw => no ⟨w, hw⟩
  apply hr
  refine ⟨?_, fun j hj => ?_, fun r h r' h' e => ?_, ?_, fun c m hm => ?_⟩
  · exact Classical.byContradiction fun h => no .errorGone ⟨h, hg.noError⟩
  · apply Classical.byContradiction
    intro h
    have h : ∀ r ∈ a.records, r.job ≠ j := fun r hr e => h ⟨r, hr, e⟩
    by_cases hj' : j ∈ b.plan
    · exact no .jobConcluded ⟨j, hj, h, hg.allConcluded j hj'⟩
    · exact no .jobRemoved ⟨j, hj, h, hj'⟩
  · apply Classical.byContradiction
    intro ne
    refine no .conflictGone ⟨r, h, r', h', e, ne, ?_⟩
    by_cases h1 : r ∈ b.records
    · by_cases h2 : r' ∈ b.records
      · exact absurd (hg.oneConclusion r h1 r' h2 e) ne
      · exact .inr h2
    · exact .inl h1
  · apply Classical.byContradiction
    intro h
    obtain ⟨c, m, hm, hw⟩ := hg.somethingAsked
    refine no .firstDemand ⟨fun o ho => ?_, (c, m), hm, hw⟩
    exact Classical.byContradiction fun hw => h ⟨o.1, o.2, ho, hw⟩
  · apply Classical.byContradiction
    intro hs
    have hs' : Judge.sat a.records (c, m) = false := by
      rw [← Bool.not_eq_true, Judge.sat_iff]; exact hs
    have low : ∃ m', (c, m') ∈ b.obs ∧ m.le m' = true := by
      apply Classical.byContradiction
      intro h
      refine no .lowered ⟨(c, m), hm, hs', ?_⟩
      rintro ⟨c', m'⟩ ho rfl
      rw [← Bool.not_eq_true]; exact fun hl => h ⟨m', ho, hl⟩
    obtain ⟨m', hm', hl⟩ := low
    obtain ⟨h1, h2⟩ := hg.allSatisfied c m' hm'
    apply hs
    refine ⟨fun r hr hw => ?_, ?_⟩
    · by_cases hb : r ∈ b.records
      · exact h1 r hb hw
      · obtain ⟨hc, w, hw⟩ := hw
        exact no .refutationGone ⟨(c, m), hm, r, hr, hc, by simp [isRefutation, hw], hb⟩
    · cases m with
      | waived => exact .inl rfl
      | structural => exact .inr (.inl rfl)
      | need k bs as =>
        rcases h2 with rfl | rfl | ⟨r, hr, hc, he⟩
        · cases hl
        · cases hl
        · refine .inr (.inr ⟨r, ?_, hc, Judge.meets_iff.1 (Judge.meets_anti hl (Judge.meets_iff.2 he))⟩)
          exact Classical.byContradiction fun hn => no .recordAdded ⟨(c, _), hm, hs', r, hr, hc, hn⟩

namespace Example
def job (c issuer : Nat) : Job := ⟨c, ⟨issuer, 0, 0, .evidence⟩⟩
def good (j : Job) : Record := ⟨j, .held .all Judge.Base.verifier (.of [])⟩
def bad (j : Job) : Record := ⟨j, .refuted 5⟩
/-- It is enough that the verifier says so. -/
def need : Min := .need .all Judge.Strength.verified.admits (.of [])
end Example

open Example in
/-- **And none of the eight can be left out**: for each there is a red run and a green one between which it is the only
way that was taken. -/
theorem each_way_alone : ∀ w : Way, ∃ a b : Given, a.color = .red ∧ b.color = .green ∧
    ∀ w' ∈ Way.all, w'.Taken a b ↔ w' = w := by
  let run (obs : List Ob) (plan : Plan) (records : List Record) (errors : List Judge.Err) : Given :=
    ⟨obs, plan, records, errors⟩
  let j := job 0 1
  let k := job 0 2
  intro w
  cases w
  · exact ⟨run [(0, .structural)] [] [] [1], run [(0, .structural)] [] [] [], by decide, by decide, by decide⟩
  · exact ⟨run [(0, .waived)] [] [] [], run [(0, .waived), (1, .structural)] [] [] [], by decide, by decide, by decide⟩
  · exact ⟨run [(0, need)] [j, k] [good j] [], run [(0, need)] [j, k] [good j, good k] [], by decide, by decide, by decide⟩
  · exact ⟨run [(0, need)] [j, k] [good j] [], run [(0, need)] [j] [good j] [], by decide, by decide, by decide⟩
  · exact ⟨run [(0, need)] [j] [good j, ⟨j, .held .all Judge.Base.kernel (.of [])⟩] [], run [(0, need)] [j] [good j] [],
      by decide, by decide, by decide⟩
  · exact ⟨run [(0, need), (1, .structural)] [] [] [], run [(1, .structural)] [] [] [], by decide, by decide, by decide⟩
  · exact ⟨run [(0, need)] [j, k] [good j, bad k] [], run [(0, need)] [j] [good j] [], by decide, by decide, by decide⟩
  · exact ⟨run [(0, need)] [] [] [], run [(0, need)] [j] [good j] [], by decide, by decide, by decide⟩

/-- The list as first repaired. -/
def firstRepair : List Way := [.errorGone, .jobConcluded, .lowered, .refutationGone, .recordAdded]

/-- **Countermodel: the first repair of the list.** It said: an error went away, an obligation that failed was dropped or
lowered, a refutation went away, or a record was added. Three ways are missing: a first demand in a tree where
everything was waived, a required job without an answer that is taken from the plan, and one of two conflicting answers
that is taken away. -/
theorem first_repair_incomplete : ∀ w ∈ [Way.firstDemand, .jobRemoved, .conflictGone], ∃ a b : Given,
    a.color = .red ∧ b.color = .green ∧ w.Taken a b ∧ ∀ w' ∈ firstRepair, ¬ w'.Taken a b := by
  intro w hw
  obtain ⟨a, b, h1, h2, h⟩ := each_way_alone w
  refine ⟨a, b, h1, h2, (h w (by cases w <;> decide)).2 rfl, fun w' hw' ht => ?_⟩
  have e := (h w' (by cases w' <;> decide)).1 ht
  subst e
  revert hw hw'; cases w' <;> decide

/-! ## What the ratchet sees of it -/

open Spec3.Ratchet (Man Key Entry Kind counted policy counted_zero_iff policy_at Tight AtLeast mark)

/-- Two jobs play one **role**: they are about one claim, and their tasks have one name. The name says which engine is asked, at which
tier and for what, and leaves out the numbers that a run or a policy fills in: the draw, the seed, the limit. So the job of one
run and the one that stands in its place in the next are two jobs with one role. -/
def SameRole (role : Task → Nat) (j j' : Job) : Prop := j.claim = j'.claim ∧ role j.task = role j'.task

/-- The manifest says what is owed in the run and the roles that its jobs play. Each required job plays a role that the manifest names, or
the ledger asked for it; and each role that the manifest names is played by a required job. The jobs of the ledger are no entries of the
manifest: the tree does not say what they are. -/
structure Describes (M : Man) (role : Task → Nat) (again : Plan) (g : Given) : Prop where
  owed : ∀ c m, (c, m) ∈ g.obs ↔ ∃ p, M.at ⟨.promise, c⟩ = some (.promise p) ∧ p.min = m
  named : ∀ j ∈ g.plan, j ∈ again ∨ ∃ s, M.at ⟨.tasks, j.claim⟩ = some (.tasks s) ∧ role j.task ∈ s
  played : ∀ c s r, M.at ⟨.tasks, c⟩ = some (.tasks s) → r ∈ s → ∃ j ∈ g.plan, j.claim = c ∧ role j.task = r

/-- **Owing less is counted.** If the count of the policies is 0, a red run does not become green by an obligation that
was dropped or lowered. And each job of the red run that the ledger did not ask for has one in the green run that plays its role, and that
one has a conclusion. It may be another job: a new draw, or another limit. -/
theorem owing_less_is_counted {A B : Man} {role : Task → Nat} {again again' : Plan} {a b : Given}
    (ha : Describes A role again a) (hb : Describes B role again' b) (zero : counted (policy A) (policy B) = 0)
    (red : a.color = .red) (green : b.color = .green) :
    (∃ w : Way, w.Taken a b) ∧ ¬ Way.lowered.Taken a b ∧
      ∀ j ∈ a.plan, j ∉ again → ∃ j' ∈ b.plan, SameRole role j j' ∧ ∃ r ∈ b.records, r.job = j' := by
  have ht := counted_zero_iff.1 zero
  refine ⟨red_to_green red green, fun hw => ?_, fun j hj h => ?_⟩
  · obtain ⟨⟨c, m⟩, ho, _, h⟩ := hw
    obtain ⟨p, hp, rfl⟩ := (ha.owed c m).1 ho
    have := ht ⟨.promise, c⟩
    rw [policy_at (by simp), policy_at (by simp), hp] at this
    cases hc : B.at ⟨.promise, c⟩ with
    | none => rw [hc] at this; cases this
    | some e =>
      rw [hc] at this
      cases e <;> simp only [Tight] at this <;> try exact this.elim
      rename_i p'
      have hn := h (c, p'.min) ((hb.owed _ _).2 ⟨p', hc, rfl⟩) rfl
      rw [this.2.2.2.1] at hn; cases hn
  · obtain ⟨s, hs, hn⟩ := (ha.named j hj).resolve_left h
    have := ht ⟨.tasks, j.claim⟩
    rw [policy_at (by simp), policy_at (by simp), hs] at this
    cases hc : B.at ⟨.tasks, j.claim⟩ with
    | none => rw [hc] at this; cases this
    | some e =>
      rw [hc] at this
      cases e <;> simp only [Tight] at this <;> try exact this.elim
      rename_i s'
      obtain ⟨j', hj', h1, h2⟩ := hb.played _ _ _ hc (Judge.FSet.sub_iff.1 this _ hn)
      exact ⟨j', hj', ⟨h1.symm, h2.symm⟩, ((Judge.judge_spec _ _ _ _).1 green).allConcluded j' hj'⟩

/-- The premise as it was: every job whose task has a name of the manifest is required, and not only one of them. -/
def EveryJobOfTheName (M : Man) (role : Task → Nat) (again : Plan) (g : Given) : Prop :=
  ∀ j : Job, j ∈ g.plan ↔ (∃ s, M.at ⟨.tasks, j.claim⟩ = some (.tasks s) ∧ role j.task ∈ s) ∨ j ∈ again

/-- **Countermodel: one name, one job.** The budget of a sampler goes from 60 to 59 seconds, and its task keeps its name. In the old run
the job has no answer, and in the new one it has. Red becomes green with a count of 0. The manifest describes both runs by roles, and the
two jobs are not the same. By the premise as it was it does not describe the first run, for the name has a second job. -/
theorem another_limit :
    let job (seconds : Nat) : Job := ⟨1, ⟨100, 0, seconds, .evidence⟩⟩
    let min : Min := .need (.of [1] (by simp)) Judge.Strength.sampled.admits (.of [])
    let run (seconds : Nat) (R : List Record) : Given := ⟨[(1, min)], [job seconds], R, []⟩
    let old := run 60 []
    let new := run 59 [⟨job 59, .held (.of [1] (by simp)) Judge.Base.sampler (.of [])⟩]
    let M : Man := [(⟨.promise, 1⟩, .promise ⟨1, 1, 1, min, (0, 0, 0)⟩), (⟨.tasks, 1⟩, .tasks (.of [7]))]
    let role (_ : Task) := 7
    Describes M role [] old ∧ Describes M role [] new ∧ counted (policy M) (policy M) = 0 ∧ old.color = .red ∧
      new.color = .green ∧ job 60 ∉ new.plan ∧ SameRole role (job 60) (job 59) ∧ ¬ EveryJobOfTheName M role [] old := by
  have desc : ∀ (seconds : Nat) (R : List Record), Describes
      [(⟨.promise, 1⟩, .promise ⟨1, 1, 1, .need (.of [1] (by simp)) Judge.Strength.sampled.admits (.of []), (0, 0, 0)⟩),
        (⟨.tasks, 1⟩, .tasks (.of [7]))] (fun _ => 7) []
      ⟨[(1, .need (.of [1] (by simp)) Judge.Strength.sampled.admits (.of []))], [⟨1, ⟨100, 0, seconds, .evidence⟩⟩], R, []⟩ := by
    intro seconds R
    refine ⟨fun c m => ?_, fun j hj => .inr ?_, fun c s r hs hr => ?_⟩
    · simp only [Ratchet.man_cons, Ratchet.Key.mk.injEq]
      by_cases h : 1 = c
      · subst h; simp [eq_comm]
      · simp [h, Ne.symm h, Man.at]
    · cases List.mem_singleton.1 hj
      exact ⟨.of [7], rfl, by decide⟩
    · simp only [Ratchet.man_cons, Ratchet.Key.mk.injEq] at hs
      by_cases h : 1 = c
      · subst h
        simp at hs
        subst hs
        refine ⟨_, List.mem_singleton.2 rfl, rfl, ?_⟩
        have : ∀ x, x ∈ Judge.FSet.of [7] → x = 7 := fun x hx => by
          have : x ∈ [7] := hx
          simpa using this
        exact (this r hr).symm
      · simp [h, Man.at] at hs
  refine ⟨desc 60 _, desc 59 _, by decide, by decide, by decide, by decide, ⟨rfl, rfl⟩, fun h => ?_⟩
  have := (h ⟨1, ⟨100, 0, 61, .evidence⟩⟩).2 (.inl ⟨.of [7], by decide, by decide⟩)
  revert this; decide

/-- **The first demand is an entry and is not counted**: a new promise is tighter. So this one way from red to green shows
no number, and the waivers are what a reader sees. -/
theorem first_demand_not_counted : ∃ (A B : Man) (role : Task → Nat) (a b : Given), Describes A role [] a ∧
    Describes B role [] b ∧ counted A B = 0 ∧ a.color = .red ∧ b.color = .green := by
  let waived : Key × Entry := (⟨.promise, 0⟩, .promise ⟨1, 1, 1, .waived, (0, 0, 0)⟩)
  let asked : Key × Entry := (⟨.promise, 1⟩, .promise ⟨2, 1, 1, .structural, (0, 0, 0)⟩)
  refine ⟨[waived], [waived, asked], fun _ => 0, ⟨[(0, .waived)], [], [], []⟩,
    ⟨[(0, .waived), (1, .structural)], [], [], []⟩, ⟨fun c m => ?_, fun _ h => absurd h List.not_mem_nil, fun c s r h _ => ?_⟩,
    ⟨fun c m => ?_, fun _ h => absurd h List.not_mem_nil, fun c s r h _ => ?_⟩, by decide, by decide, by decide⟩
  all_goals simp only [waived, asked, Ratchet.man_cons, Ratchet.Key.mk.injEq] at *
  · by_cases h : 0 = c
    · subst h; simp [eq_comm]
    · simp [h, Ne.symm h, Man.at]
  · simp [Man.at] at h
  · by_cases h : 0 = c
    · subst h; simp [eq_comm]
    · by_cases h1 : 1 = c
      · subst h1; simp [eq_comm]
      · simp [h, h1, Ne.symm h, Ne.symm h1, Man.at]
  · simp [Man.at] at h

/-! ## What is owed for a subject, and for a statement -/

/-- What is owed has two parts: for the subjects, which the code and the relaxations give, and for each statement that
somebody wrote. -/
structure Derivation where
  ofSubjects : (code relaxations : Nat) → List Judge.Claim
  ofStatement : Nat → List Judge.Claim

def Derivation.owed (d : Derivation) (code relaxations : Nat) (statements : List Nat) : List Judge.Claim :=
  d.ofSubjects code relaxations ++ statements.flatMap d.ofStatement

/-- **No statement changes what a subject owes.** What is owed for the subjects is owed whatever is written; a statement
only adds. And when a claim stops being owed, its promise is gone from the manifest, and that is counted. -/
theorem principle_n_subjects (d : Derivation) (code relaxations : Nat) :
    (∀ statements, d.ofSubjects code relaxations ⊆ d.owed code relaxations statements) ∧
    (∀ s s', s ⊆ s' → d.owed code relaxations s ⊆ d.owed code relaxations s') ∧
    ∀ {A B : Man} {c p}, A.at ⟨.promise, c⟩ = some (.promise p) → B.at ⟨.promise, c⟩ = none →
      0 < counted (policy A) (policy B) := by
  refine ⟨fun _ _ h => List.mem_append_left _ h, fun s s' hs c hc => ?_, fun {A B c p} h h' => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact List.mem_append_left _ hc
    · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.1 hc
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨t, hs ht, hc⟩)
  · refine Ratchet.counted_pos (k := ⟨.promise, c⟩) ?_
    rw [policy_at (by simp), policy_at (by simp), h, h']
    exact fun h => by cases h

/-! ## Changes of a run with a known direction -/

/-- **Take away every record of a required job, and the run is red.** -/
theorem without_a_record (run : Judge.Run) (obs : List Ob) (found : List Judge.Found) (X : List Judge.Err) {j : Job} (hj : j ∈ run.plan) :
    run.judge obs (found.filter fun f => decide (f.record.job ≠ j)) X = .red := by
  refine Judge.V9 hj fun r hr => ?_
  obtain ⟨f, hf, _, rfl⟩ := Judge.mem_admit.1 hr
  simpa using (List.mem_filter.1 hf).2

/-- **Take away a counterexample, and its job has no answer**: the run stays red. -/
theorem without_a_refutation {obs : List Ob} {J : Plan} {R : List Record} {X : List Judge.Err} {r : Record} (hj : r.job ∈ J) (only : ∀ r' ∈ R, r'.job = r.job → r' = r) :
    Judge.judge obs J (R.filter fun r' => decide (r' ≠ r)) X = .red := by
  refine Judge.V9 hj fun r' hr' e => ?_
  obtain ⟨h, hn⟩ := List.mem_filter.1 hr'
  exact absurd (only r' h e) (by simpa using hn)

/-- **Add a relaxation, and the count is one more than nothing.** -/
theorem with_a_relaxation {M : Man} {k : Ratchet.Key} {e : Entry} (new : M.at k = none) (h : e.relaxes = true) :
    counted M ((k, e) :: M) = 1 := by
  have at_k : Man.at ((k, e) :: M) k = some e := by simp [Man.at]
  have at_other : ∀ k', k' ≠ k → Man.at ((k, e) :: M) k' = M.at k' := fun k' hk => by
    simp [Man.at, Ne.symm hk]
  refine Ratchet.count_spec _ _ [k] (by simp) fun k' => ?_
  by_cases hk : k' = k
  · subst hk; rw [at_k, new, (Ratchet.delta_total e).1, h]; simp
  · rw [at_other k' hk]
    have : mark (M.at k') (M.at k') = .same := by simp [mark, Ratchet.tight_refl]
    simp [hk, this]

/-! ## Crates -/

/-- The crates that a build compiles. -/
inductive CrateClass where
  /-- of the product: everything is owed -/
  | workspace
  /-- a dependency that was qualified itself, named by the digest of its manifest: nothing is owed again -/
  | qualified (manifest : Nat)
  /-- any other dependency: read for its effects, and nothing else is owed -/
  | other
deriving DecidableEq

/-- What the class of a crate puts into the manifest. -/
def CrateClass.entries (crate : Nat) : CrateClass → Man
  | .workspace => []
  | .qualified m => [(⟨.pin, crate⟩, .fixed m)]
  | .other => [(⟨.relaxation, crate⟩, .relaxation 1)]

/-- **Code cannot leave the workspace unseen.** A new dependency that is not qualified is counted. Without its entry, as
first written, a product could put new code there, owe nothing for it, and have a count of 0. -/
theorem moving_out_is_counted (crate : Nat) (M : Man) (new : M.at ⟨.relaxation, crate⟩ = none) :
    counted M (CrateClass.other.entries crate ++ M) = 1 ∧ counted M M = 0 :=
  ⟨with_a_relaxation new rfl, counted_zero_iff.2 fun _ => Ratchet.tight_refl _⟩

end Spec3.Omission
