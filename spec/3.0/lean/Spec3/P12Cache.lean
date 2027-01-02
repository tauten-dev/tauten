import Spec3.P07Ratchet
/-!
# Page 12: tiers (Q0, Q1) and reuse by key (Q2)

The countermodels to the page as first written come first. The tiers of 3.0 and the input that a key stands for are
in the last part, `Spec3.Judge.Tiers` and `Spec3.Judge.Key`.
-/
namespace Spec3.Cache
open Spec3 Spec3.Verdict

/-! ## Q1 -/

/-- **Q1, as written, is false** for the reason V2 is: a tier's minimum may be a refutation. The minimums
rise from tier to tier, the later tier is green, the earlier one is red. -/
theorem q1_false_as_written : ∃ (m : Nat → Claim → Ev Asms),
    (∀ t t' c, t ≤ t' → plainLe (fun _ => 3) (m t c) (m t' c) = true) ∧
    verdict (plainLe (fun _ => 3)) [(0, m 1 0)] [] [] = .green ∧
    verdict (plainLe (fun _ => 3)) [(0, m 0 0)] [] [] = .red := by
  refine ⟨fun t _ => if t = 0 then .refuted 0 else .unchecked, ?_, by decide, by decide⟩
  intro t t' c h
  by_cases h1 : t = 0
  · subst h1; simp [plainLe, evLe]
  · have : t' ≠ 0 := by omega
    simp [h1, this, plainLe, evLe]

/-- **What Q1 does not say**: green at tier d does not give green at tier a of the same tree, because each
tier has its own valid records (tier d trusts the server's cache, tier a the working copy's) and its own
errors. Here the working copy has no record. -/
theorem tiers_with_their_own_records : ∃ (m : Nat → Claim → Evidence) (valid : Nat → List (Rec Trust)),
    (∀ t t' c, t ≤ t' → atLeast labelPolicy (m t c) (m t' c) = true) ∧
    verdict (atLeast labelPolicy) [(0, m 1 0)] (valid 1) [] = .green ∧
    verdict (atLeast labelPolicy) [(0, m 0 0)] (valid 0) [] = .red :=
  ⟨fun _ _ => .stated, fun t => if t = 0 then [] else [(0, .stated)],
    fun _ _ _ _ => atLeast_refl _ _, by decide, by decide⟩

/-- **The default tier table breaks Q1's hypothesis under the order as written**: `sampled` at tier b and
`verified` at tier d are not in `⊑_Π` unless tier b's minimum lists the verifier's assumptions. -/
theorem default_tiers_not_nested {size AV AP AS n g} (h : ¬ AV ⊆ AS) :
    ¬ PiLe size (defaultPolicy AV AP) (.held (.sampled n g) AS) (.held .all AV) :=
  verified_does_not_meet_sampled h

/-! ## Q2 -/

section Reuse
variable {Input Key Out : Type}

/-- Reuse is sound for an engine and a key: runs with equal keys have equal results. -/
def Sound (key : Input → Key) (engine : Input → Out) : Prop := ∀ i j, key i = key j → engine i = engine j

/-- **Q2, repaired**: what has to be shown is that equal keys mean equal inputs of the engine, where `reads`
is the part of the input that it reads. Determinism is that `engine` is a function; it is not enough. -/
theorem q2_repaired {Part} {key : Input → Key} {reads : Input → Part} {run : Part → Out}
    (h : ∀ i j, key i = key j → reads i = reads j) : Sound key (fun i => run (reads i)) :=
  fun i j hk => congrArg run (h i j hk)

/-- And no less: if two inputs have one key and the engine reads different things, some deterministic
engine gives different results. -/
theorem q2_necessary {Part : Type} {key : Input → Key} {reads : Input → Part} {i j} (hk : key i = key j)
    (hr : reads i ≠ reads j) : ∃ run : Part → Bool, ¬ Sound key (fun i => run (reads i)) := by
  classical
  refine ⟨fun p => decide (p = reads i), fun h => ?_⟩
  have := h i j hk
  simp only [decide_true] at this
  exact hr (of_decide_eq_true this.symm).symm

end Reuse

/-- The inputs of a run as page 12 has them: what the key of 12.3 names, and what it does not. -/
structure In where
  stmt : Nat
  bodyF : Nat → Nat
  law : Nat → Nat → Bool
  engine : Nat
  bound : Nat
  /-- not in the key: the predicate of the parameter's type -/
  domain : Nat → Bool
  /-- not in the key: the sampler's generator -/
  gen : Nat → Nat
  /-- not in the key: the fresh seed of tier d (12.3) -/
  seed : Nat

/-- The key of 12.3. -/
def key12 (i : In) := (i.stmt, i.bodyF, i.law, i.engine, i.bound)

/-- a verifier: the law on every input below 4 that the parameter's type admits -/
def verifier (i : In) : Bool := (List.range 4).all fun x => !i.domain x || i.law x (i.bodyF x)
/-- a sampler -/
def sampler (i : In) : Bool := (List.range i.bound).all fun k => let x := i.gen (i.seed + k); i.law x (i.bodyF x)

/-- **Countermodel: the type's predicate.** `f(x) = x - 1024` in small: subtract 2, law "the result plus 2
is the input". The type asks `x ≥ 2`; the commit weakens it to nothing. Same key, other result. -/
theorem q2_type_predicate : ¬ Sound key12 verifier := by
  intro h
  let i : In := ⟨0, fun x => x - 2, fun x y => y + 2 == x, 0, 1, fun x => decide (2 ≤ x), id, 0⟩
  have := h i { i with domain := fun _ => true } rfl
  revert this; decide

/-- **Countermodel: the generator, and the fresh seed of tier d.** -/
theorem q2_generator_and_seed : ¬ Sound key12 sampler ∧
    ∃ i j : In, key12 i = key12 j ∧ i.gen = j.gen ∧ sampler i ≠ sampler j := by
  let i : In := ⟨0, id, fun _ y => y == 0, 0, 1, fun _ => true, fun _ => 0, 0⟩
  constructor
  · intro h
    have := h i { i with gen := fun _ => 1 } rfl
    revert this; decide
  · exact ⟨{ i with gen := id }, { i with gen := id, seed := 1 }, rfl, rfl, by decide⟩

/-! ### The closure as a set of bodies -/

/-- A body of a function of one boolean argument; a call names its callee. -/
inductive Body where
  | const (n : Nat)
  | call (g : Nat)
  | branch (a b : Body)
deriving DecidableEq

def Body.calls : Body → List Nat
  | .const _ => []
  | .call g => [g]
  | .branch a b => a.calls ++ b.calls

abbrev Prog := Nat → Body

inductive Reach (p : Prog) : Nat → Nat → Prop where
  | refl (f) : Reach p f f
  | step {f g h} : g ∈ (p f).calls → Reach p g h → Reach p f h

/-- `closure(f) = { body(g) | (f, g) ∈ E* }`, as written: a set of bodies, without whose they are. -/
def closure (p : Prog) (f : Nat) (b : Body) : Prop := ∃ g, Reach p f g ∧ p g = b

/-- What a body computes, given what its callees compute. -/
def evalB (callee : Nat → Bool → Nat) : Body → Bool → Nat
  | .const n, _ => n
  | .call g, x => callee g x
  | .branch a b, x => if x then evalB callee a x else evalB callee b x

/-- What function `f` computes, with a limit on the depth of calls. -/
def eval (p : Prog) : Nat → Nat → Bool → Nat
  | 0, _, _ => 0
  | n + 1, f, x => evalB (eval p n) (p f) x

/-- `f` calls 1 if its argument is true and 2 if not. -/
def progA : Prog := fun g => if g = 0 then .branch (.call 1) (.call 2) else if g = 1 then .const 10 else .const 20
/-- The bodies of 1 and 2 are exchanged. -/
def progB : Prog := fun g => if g = 0 then .branch (.call 1) (.call 2) else if g = 1 then .const 20 else .const 10

/-- **Countermodel: exchange the bodies of two callees.** The body of `f` and the set of bodies it reaches
are the same, so by 12.3 the key is the same; `f` computes something else. The cached record of the old
program is reused. -/
theorem q2_closure_forgets_whose_body : closure progA 0 = closure progB 0 ∧ progA 0 = progB 0 ∧
    eval progA 3 0 true ≠ eval progB 3 0 true := by
  refine ⟨?_, rfl, by decide⟩
  have reach : ∀ p : Prog, p 0 = .branch (.call 1) (.call 2) → (∀ g, g ≠ 0 → (p g).calls = []) →
      ∀ g, Reach p 0 g ↔ g = 0 ∨ g = 1 ∨ g = 2 := by
    intro p h0 hn g
    have leaf : ∀ f, f ≠ 0 → Reach p f g → g = f := by
      intro f hf h
      cases h with
      | refl => rfl
      | step hm _ => rw [hn f hf] at hm; cases hm
    constructor
    · intro h
      cases h with
      | refl => exact .inl rfl
      | @step _ g' _ hm h =>
        rw [h0] at hm
        simp only [Body.calls, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact .inr (.inl (leaf _ (by decide) h))
        · exact .inr (.inr (leaf _ (by decide) h))
    · rintro (rfl | rfl | rfl)
      · exact .refl 0
      · exact .step (g := 1) (by rw [h0]; simp [Body.calls]) (.refl 1)
      · exact .step (g := 2) (by rw [h0]; simp [Body.calls]) (.refl 2)
  have hA := reach progA rfl (by intro g hg; unfold progA; rw [ite_eq_right hg]; split <;> rfl)
  have hB := reach progB rfl (by intro g hg; unfold progB; rw [ite_eq_right hg]; split <;> rfl)
  funext b
  apply propext
  constructor
  · rintro ⟨g, hg, hb⟩
    rcases (hA g).1 hg with rfl | rfl | rfl
    · exact ⟨0, .refl 0, hb⟩
    · exact ⟨2, (hB 2).2 (by simp), hb⟩
    · exact ⟨1, (hB 1).2 (by simp), hb⟩
  · rintro ⟨g, hg, hb⟩
    rcases (hB g).1 hg with rfl | rfl | rfl
    · exact ⟨0, .refl 0, hb⟩
    · exact ⟨2, (hA 2).2 (by simp), hb⟩
    · exact ⟨1, (hA 1).2 (by simp), hb⟩

/-- **Repair**: hash the closure as a table from each reached function to its body. Equal tables give
equal behaviour, at every depth. -/
theorem closure_table_sound {p q : Prog} {f} (h : ∀ g, Reach p f g → p g = q g) (fuel x) :
    eval p fuel f x = eval q fuel f x := by
  induction fuel generalizing f x with
  | zero => rfl
  | succ n ih =>
    have body : ∀ b : Body, (∀ g ∈ b.calls, g ∈ (p f).calls) → evalB (eval p n) b x = evalB (eval q n) b x := by
      intro b
      induction b with
      | const n => intro _; rfl
      | call g => intro hc; exact ih (fun g' hg' => h g' (.step (hc g (by simp [Body.calls])) hg')) x
      | branch a b iha ihb =>
        intro hc
        simp only [evalB]
        rw [iha fun g hg => hc g (by simp [Body.calls, hg]), ihb fun g hg => hc g (by simp [Body.calls, hg])]
    show evalB (eval p n) (p f) x = evalB (eval q n) (q f) x
    rw [← h f (.refl f)]
    exact body (p f) fun _ h => h

/-! ### Wrong keys -/

/-- Each leaves out one thing an engine reads; for each there is an engine it is unsound for. The full
input is a sound key for every engine. -/
theorem wrong_keys_rejected :
    (∀ {Out} (e : In → Out), Sound id e) ∧
    (¬ Sound (fun i : In => (i.stmt, i.bodyF, i.law, i.bound, i.domain, i.gen, i.seed)) (fun i => i.engine)) ∧
    (¬ Sound (fun i : In => (i.stmt, i.bodyF, i.engine, i.bound, i.domain, i.gen, i.seed)) verifier) ∧
    (¬ Sound (fun i : In => (i.stmt, i.law, i.engine, i.bound, i.domain, i.gen, i.seed)) verifier) ∧
    (¬ Sound (fun i : In => (i.stmt, i.bodyF, i.law, i.engine, i.domain, i.gen, i.seed)) sampler) := by
  let i : In := ⟨0, id, fun x y => x == y, 0, 0, fun _ => true, id, 0⟩
  refine ⟨fun e a b h => congrArg e h, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h i { i with engine := 1 } rfl; revert this; decide
  · have := h i { i with law := fun _ _ => false } rfl; revert this; decide
  · have := h i { i with bodyF := fun _ => 9 } rfl; revert this; decide
  · have := h { i with law := fun _ _ => false } { i with law := fun _ _ => false, bound := 1 } rfl
    revert this; decide

end Spec3.Cache

/-! # The tiers of 3.0 -/
namespace Spec3.Judge.Tiers
open Spec3.Judge

/-- The tasks of a tier are its own and those of every tier before it. -/
def tasksAt (own : Tier → Claim → List Task) (t : Tier) (c : Claim) (_ : Min) : List Task :=
  t.upTo.flatMap fun s => own s c

/-- Is a run at this tier one of the server, which keeps a ledger and reads it? -/
def Tier.server : Tier → Bool
  | .c | .d => true
  | _ => false

/-- The jobs of a tier: what its tasks give, and, where the server runs it, what the ledger asks for again. -/
def planAt (own : Tier → Claim → List Task) (m : Tier → Claim → Min) (claims : List Claim) (again : List Job) (t : Tier) :
    Plan := plan (tasksAt own t) (owedAt m claims t) (if t.server then again else [])

/-- A table of minimums by tier: a later tier never asks for less, and a claim is waived at every tier or at none. -/
structure Rising (m : Tier → Claim → Min) : Prop where
  rises : ∀ t t' c, t.le t' → (m t c).le (m t' c) = true
  waived : ∀ t t' c, m t c = .waived → m t' c = .waived

theorem upTo_mono : ∀ t t' : Tier, t.le t' → t.upTo ⊆ t'.upTo := by
  intro t t' h; cases t <;> cases t' <;> revert h <;> decide

/-- The jobs of a tier are jobs of every later one, for one ledger. -/
theorem planAt_mono {own m claims again t t'} (hr : Rising m) (ht : t.le t') :
    planAt own m claims again t ⊆ planAt own m claims again t' := by
  intro j hj
  rcases mem_plan.1 hj with ⟨k, b, a, hm, hk⟩ | hj
  case inr => exact mem_plan.2 (.inr (by cases t <;> cases t' <;> revert ht hj <;> simp [Tier.server, Tier.le, Tier.upTo]))
  obtain ⟨hc, e⟩ := mem_owedAt.1 hm
  have hl := hr.rises t t' j.claim ht
  rw [← e] at hl
  cases e' : m t' j.claim with
  | waived => rw [e'] at hl; cases hl
  | structural => rw [e'] at hl; cases hl
  | need k' b' a' =>
    refine mem_plan.2 (.inl ⟨k', b', a', mem_owedAt.2 ⟨hc, e'.symm⟩, ?_⟩)
    simp only [tasksAt, List.mem_flatMap] at hk ⊢
    obtain ⟨s, hs, hk⟩ := hk
    exact ⟨s, upTo_mono t t' ht hs, hk⟩

/-- **Q1. Tiers are nested**: on one tree, one ledger, one set of records and one set of errors, a run that is green at a tier is
green at every earlier one. -/
theorem q1 {own m claims again t t' R X} (hr : Rising m) (ht : t.le t')
    (h : judge (owedAt m claims t') (planAt own m claims again t') R X = .green) :
    judge (owedAt m claims t) (planAt own m claims again t) R X = .green := by
  refine V2 ?_ (fun c k hk => ?_) (planAt_mono hr ht) h
  · obtain ⟨c, k, hk, hw⟩ := ((judge_spec _ _ _ _).1 h).somethingAsked
    obtain ⟨hc, rfl⟩ := mem_owedAt.1 hk
    exact ⟨c, m t c, mem_owedAt.2 ⟨hc, rfl⟩, fun e => hw (hr.waived t t' c e)⟩
  · obtain ⟨hc, rfl⟩ := mem_owedAt.1 hk
    exact ⟨m t' c, mem_owedAt.2 ⟨hc, rfl⟩, hr.rises t t' c ht⟩

/-- The run of a tier: the plan is the tier's, and the rest is the same at every tier. -/
def runAt (own : Tier → Claim → List Task) (m : Tier → Claim → Min) (claims : List Claim) (again : List Job) (run : Run)
    (t : Tier) : Run := { run with plan := planAt own m claims again t }

/-- What a run did not see met: at which tier, the claim, the minimum that the tier asks for, and how it was not met. -/
structure Missed where
  tier : Tier
  claim : Claim
  asked : Min
  failure : Failure
deriving DecidableEq

/-- **The verdict of a tier, and what it leaves for the ledger.** One function gives both, and for each tier up to this one both
are of the same obligations, the same jobs and the same admitted records. Green is green at each of these tiers. So no
record of a later tier stands in for what an earlier one asks, and what an earlier one did not see met is in the list. -/
def outcomeAt (own : Tier → Claim → List Task) (m : Tier → Claim → Min) (claims : List Claim) (again : List Job) (run : Run)
    (found : List Found) (X : List Err) (t : Tier) : Color × List Missed :=
  let parts := t.upTo.map fun s => (s, owedAt m claims s, planAt own m claims again s, (runAt own m claims again run s).admit found)
  (if parts.all fun (_, obs, J, R) => judge obs J R X == .green then .green else .red,
    parts.flatMap fun (s, obs, J, R) => (failures obs J R).map fun f => ⟨s, f.1, m s f.1, f.2⟩)

def judgeAt (own : Tier → Claim → List Task) (m : Tier → Claim → Min) (claims : List Claim) (again : List Job) (run : Run)
    (found : List Found) (X : List Err) (t : Tier) : Color := (outcomeAt own m claims again run found X t).1

theorem judgeAt_green {own m claims again run found X t} : judgeAt own m claims again run found X t = .green ↔
    ∀ s, s.le t → (runAt own m claims again run s).judge (owedAt m claims s) found X = .green := by
  unfold judgeAt outcomeAt
  simp only [List.all_map]
  split
  · rename_i h; simpa [Tier.le, Run.judge, runAt] using h
  · rename_i h; simpa [Tier.le, Run.judge, runAt] using h

theorem mem_missed {own m claims again run found X t} {x : Missed} : x ∈ (outcomeAt own m claims again run found X t).2 ↔
    x.tier.le t ∧ x.asked = m x.tier x.claim ∧ (x.claim, x.failure) ∈
      failures (owedAt m claims x.tier) (planAt own m claims again x.tier) ((runAt own m claims again run x.tier).admit found) := by
  simp only [outcomeAt, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, ⟨c, f⟩, hf, rfl⟩; exact ⟨hs, rfl, hf⟩
  · rintro ⟨hs, ha, hf⟩; exact ⟨_, ⟨x.tier, hs, rfl⟩, _, hf, by obtain ⟨_, _, _, _⟩ := x; simp only at ha; subst ha; rfl⟩

/-- **The verdict and the ledger are about one thing.** A run is green when there is no error, each tier asked for something and
nothing is left for the ledger. So whatever makes a run red, an error apart, has an entry. The ledger asks again only about claims
that there are. -/
theorem verdict_and_ledger {own m claims again run found X t} (jobs : ∀ j ∈ again, j.claim ∈ claims) :
    (outcomeAt own m claims again run found X t).1 = .green ↔
      X = [] ∧ (∀ s, s.le t → asked (owedAt m claims s) = true) ∧ (outcomeAt own m claims again run found X t).2 = [] := by
  have each : ∀ s, (runAt own m claims again run s).judge (owedAt m claims s) found X = .green ↔ X = [] ∧
      asked (owedAt m claims s) = true ∧ failures (owedAt m claims s) (planAt own m claims again s)
        ((runAt own m claims again run s).admit found) = [] := fun s => by
    refine green_iff_nothing_left (fun j hj => ?_) fun r hr => ?_
    · rcases mem_plan.1 hj with ⟨k, b, a, hm, _⟩ | hj
      · exact ⟨_, hm⟩
      · exact ⟨_, mem_owedAt.2 ⟨jobs j (by split at hj <;> simp_all), rfl⟩⟩
    · obtain ⟨f, _, hv, rfl⟩ := mem_admit.1 hr; exact hv.required
  have self : t.le t := by cases t <;> decide
  refine judgeAt_green.trans ⟨fun h => ⟨((each t).1 (h t self)).1, fun s hs => ((each s).1 (h s hs)).2.1, ?_⟩, fun ⟨h1, h2, h3⟩ s hs => (each s).2 ⟨h1, h2 s hs, ?_⟩⟩
  · refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    obtain ⟨hs, _, hf⟩ := mem_missed.1 hx
    rw [((each _).1 (h _ hs)).2.2] at hf; cases hf
  · refine List.eq_nil_iff_forall_not_mem.2 fun ⟨c, f⟩ hf => ?_
    have : (⟨s, c, m s c, f⟩ : Missed) ∈ (outcomeAt own m claims again run found X t).2 := mem_missed.2 ⟨hs, rfl, hf⟩
    rw [h3] at this; cases this

/-- **Q1 after the records are admitted.** What was found, the errors and the run are the same at two tiers, and each tier
admits for its own plan. Then green at the later one is green at the earlier one; and a green tier is green for what it owes
itself. No record is supposed to be enough. -/
theorem q1_admitted {own m claims again run found X t t'} (ht : t.le t')
    (h : judgeAt own m claims again run found X t' = .green) : judgeAt own m claims again run found X t = .green ∧
      (runAt own m claims again run t').judge (owedAt m claims t') found X = .green :=
  ⟨judgeAt_green.2 fun s hs => judgeAt_green.1 h s (upTo_mono t t' ht hs), judgeAt_green.1 h t' (by cases t' <;> decide)⟩

namespace Smoke
/-- One claim about runs: the runs 1 and 2 before a merge, and 1, 2 and 3 at qualification. -/
def runs (l : List Nat) (h : (FSet.of l).items ≠ [] := by decide) : Cov := .only (.of l) h
def job (config : Nat) : Job := ⟨0, ⟨300, 0, config, .evidence⟩⟩
def own : Tier → Claim → List Task
  | .c, _ => [(job 1).task]
  | .d, _ => [(job 2).task]
  | _, _ => []
def min : Tier → Claim → Min
  | .c, _ => .need (runs [1, 2]) (.of [Base.replayer]) (.of [])
  | .d, _ => .need (runs [1, 2, 3]) (.of [Base.replayer]) (.of [])
  | _, _ => .structural
def run : Run := ⟨9, false, [], fun _ => 0, fun j => ⟨if j.task.config = 1 then runs [1, 2] else runs [1, 2, 3], Base.replayer, .of []⟩⟩
def found (smoke : Cov) : List Found := [⟨⟨job 1, .held smoke Base.replayer (.of [])⟩, 0, 9⟩,
  ⟨⟨job 2, .held (runs [1, 2, 3]) Base.replayer (.of [])⟩, 0, 9⟩]
end Smoke

open Smoke in
/-- **Countermodel: one judge for the tier that runs.** The smoke job reports one of its two runs, and the full job reports
all. The smoke tier is red, and the full tier is green if it is judged by itself: the record of its own job covers what the
smoke job left out. Judged tier by tier both are red; and both are green when the smoke job reports what it should. -/
theorem q1_of_the_running_tier :
    let alone (t : Tier) := (runAt own min [0] [] run t).judge (owedAt min [0] t) (found (runs [1])) []
    alone .c = .red ∧ alone .d = .green ∧
      judgeAt own min [0] [] run (found (runs [1])) [] .c = .red ∧ judgeAt own min [0] [] run (found (runs [1])) [] .d = .red ∧
      judgeAt own min [0] [] run (found (runs [1, 2])) [] .d = .green := by decide

open Smoke in
/-- **Countermodel: the ledger of the running tier.** The same run. Its verdict is red for what the smoke tier did not see. What
the full tier missed by itself is nothing, so that a ledger made from it has no entry, and the next commit may drop the claim.
The list of the same function as the verdict has what was missed, with its tier and the minimum there. -/
theorem ledger_of_the_running_tier : let out := outcomeAt own min [0] [] run (found (runs [1])) [] .d
    failures (owedAt min [0] .d) (planAt own min [0] [] .d) ((runAt own min [0] [] run .d).admit (found (runs [1]))) = [] ∧
      out = (.red, [⟨.c, 0, min .c 0, .unmet⟩]) := by decide

/-! ## The roles of jobs -/

/-- What a task of the policy is for. To run an old input again is no such purpose: the ledger asks for that. -/
inductive Aim where | evidence | fresh
deriving DecidableEq

/-- **The role of a job for its claim**: which engine is asked, at which tier it is added, and what for. The numbers that a run or a
policy fills in are not in it: the draw, the seed, the limit. -/
structure Role where
  engine : Nat
  tier : Tier
  aim : Aim
deriving DecidableEq

/-- The role of a task that this tier adds. A job of the ledger has none. -/
def roleOf (t : Tier) (k : Task) : Option Role := match k.purpose with
  | .evidence => some ⟨k.issuer, t, .evidence⟩
  | .fresh => some ⟨k.issuer, t, .fresh⟩
  | .replay _ => none

theorem role_tier {t : Tier} {k : Task} {r : Role} (h : roleOf t k = some r) : r.tier = t := by
  unfold roleOf at h; split at h <;> cases h <;> rfl

/-- The name that a role has in the manifest. -/
def Role.name (r : Role) : Nat := 8 * r.engine + (match r.tier with | .a => 0 | .b => 2 | .c => 4 | .d => 6) +
  match r.aim with | .evidence => 0 | .fresh => 1

/-- **Two roles with one name are one role.** -/
theorem role_by_name {r r' : Role} (h : r.name = r'.name) : r = r' := by
  obtain ⟨e, t, p⟩ := r
  obtain ⟨e', t', p'⟩ := r'
  cases t <;> cases t' <;> cases p <;> cases p' <;> simp only [Role.name, Role.mk.injEq, reduceCtorEq, and_true, and_false] at h ⊢ <;> omega

/-- **Countermodel: Q1 where a later tier does not repeat the jobs of an earlier one.** The minimums rise: a smoke set
of runs before the merge, a full set at qualification. The full replay alone is green at the later tier; at the earlier
one the smoke job is required and has no conclusion. -/
theorem q1_jobs_not_repeated : ∃ (claim : Claim) (smoke full : Min) (jobSmoke jobFull : Job) (R : List Record),
    smoke.le full = true ∧ judge [(claim, full)] [jobFull] R [] = .green ∧
    judge [(claim, smoke)] [jobSmoke] R [] = .red := by
  refine ⟨0, .need (.of [1] (by simp)) (.of [Base.replayer]) (.of []),
    .need (.of [1, 2] (by simp)) (.of [Base.replayer]) (.of []), ⟨0, ⟨300, 0, 1, .evidence⟩⟩, ⟨0, ⟨300, 0, 2, .evidence⟩⟩,
    [⟨⟨0, ⟨300, 0, 2, .evidence⟩⟩, .held (.of [1, 2] (by simp)) Base.replayer (.of [])⟩], ?_, ?_, ?_⟩ <;> decide

/-- **Countermodel: a job with the limits of the tier that runs.** The task is one, and its configuration holds the seconds of the
running tier. Then the job of tier c is another job than the one of tier b: what tier b showed is no answer to it, and a run that
is green at tier c is red at tier b. A limit is therefore that of the tier that adds the job. -/
theorem limits_of_the_running_tier : ∃ (claim : Claim) (need : Min) (seconds : Tier → Nat),
    let plan (limit : Tier) : Plan := [⟨claim, ⟨100, 0, seconds limit, .evidence⟩⟩]
    let answer (limit : Tier) : List Record := (plan limit).map fun j => ⟨j, .held (.of [1] (by simp)) Base.sampler (.of [])⟩
    judge [(claim, need)] (plan .c) (answer .c) [] = .green ∧ judge [(claim, need)] (plan .b) (answer .c) [] = .red ∧
      judge [(claim, need)] (plan .c) (answer .b) [] = .red :=
  ⟨0, .need (.of [1] (by simp)) (.of [Base.sampler]) (.of []), fun t => if t = .b then 60 else 600, by decide⟩

/-! ## The default table -/

/-- What decides the minimums of a claim. The coverages are those the policy states for it. -/
inductive Kind where
  | waived
  /-- shown by a rule over the facts: a budget, closure, "returns" -/
  | rule
  /-- a law of a function that decides nothing -/
  | law (draws : Cov)
  /-- a law of a decision or of a step function -/
  | decision (draws : Cov)
  /-- the same in tauten's own kernels -/
  | own (draws : Cov)
  /-- the function gives an outcome at its committed case: the run of that case -/
  | case (input : Cov)
  /-- every answer that the laws accept at a case has the outcome. The points are the answers -/
  | everyAnswer
  /-- a claim about the kernel in its world: at the required shape, at the stated bound, at the full bound -/
  | world (shape bound full : Cov)
  /-- the laws are adequate: every changed copy of the function that the policy makes is rejected by one of them. The points
  are the changed copies -/
  | adequate (copies : Cov)
  /-- the explored runs conform on the artifact. It is a claim of its own, and never part of the world claim's record -/
  | conforms (smoke full : Cov)

abbrev anyEngine : FSet := Strength.sampled.admits
abbrev explores : FSet := Strength.explored.admits
abbrev forAll : FSet := Strength.verified.admits
abbrev onlyKernel : FSet := Strength.proved.admits
def replays : FSet := .of [Base.replayer]

/-- The default minimum of a claim at a tier; `allows` are the assumptions that the claim declares. -/
def defaultMin (k : Kind) (allows : FSet) : Tier → Min
  | .a => match k with
    | .waived => .waived
    | _ => .structural
  | .b => match k with
    | .waived => .waived
    | .rule | .everyAnswer | .conforms _ _ => .structural
    | .case s | .law s | .decision s | .own s | .adequate s => .need s anyEngine allows
    | .world shape _ _ => .need shape explores allows
  | .c => match k with
    | .waived => .waived
    | .rule | .everyAnswer => .structural
    | .case s | .law s | .adequate s => .need s anyEngine allows
    | .decision _ => .need .all forAll allows
    | .own _ => .need .all onlyKernel allows
    | .world _ bound _ => .need bound explores allows
    | .conforms smoke _ => .need smoke replays allows
  | .d => match k with
    | .waived => .waived
    | .rule => .structural
    | .case s | .law s | .adequate s => .need s anyEngine allows
    | .everyAnswer => .need .all explores allows
    | .decision _ => .need .all forAll allows
    | .own _ => .need .all onlyKernel allows
    | .world _ _ full => .need full explores allows
    | .conforms _ full => .need full replays allows

/-- What the policy has to keep: the bounds of a claim include one another, and so do the sets of runs. -/
def Kind.Fine : Kind → Prop
  | .world shape bound full => covLe shape bound = true ∧ covLe bound full = true
  | .conforms smoke full => covLe smoke full = true
  | _ => True

theorem defaultMin_rises {k : Kind} {e : FSet} (hf : k.Fine) (t t' : Tier) (ht : t.le t') :
    (defaultMin k e t).le (defaultMin k e t') = true := by
  have b1 : forAll.sub anyEngine = true := by decide
  have b2 : onlyKernel.sub anyEngine = true := by decide
  have top : ∀ k : Cov, covLe k .all = true := fun k => by cases k <;> rfl
  cases k with
  | world shape bound full =>
    have h := covLe_trans hf.1 hf.2
    cases t <;> cases t' <;> first
      | exact absurd ht (by decide)
      | simp [defaultMin, Min.le, covLe_refl, FSet.sub_refl, hf.1, hf.2, h]
  | conforms smoke full =>
    have h : covLe smoke full = true := hf
    cases t <;> cases t' <;> first
      | exact absurd ht (by decide)
      | simp [defaultMin, Min.le, covLe_refl, FSet.sub_refl, h]
  | _ =>
    cases t <;> cases t' <;> first
      | exact absurd ht (by decide)
      | simp [defaultMin, Min.le, covLe_refl, FSet.sub_refl, top, b1, b2]

/-- **The default table rises**, for every kind of claim. -/
theorem default_tiers_nested {kind : Claim → Kind} {allows : Claim → FSet} (h : ∀ c, (kind c).Fine) :
    Rising fun t c => defaultMin (kind c) (allows c) t := by
  refine ⟨fun t t' c ht => defaultMin_rises (h c) t t' ht, fun t t' c hw => ?_⟩
  cases hk : kind c <;> cases t <;> cases t' <;> simp_all [defaultMin]

/-- At the first tier no claim needs an engine, and so no job is required. -/
theorem first_tier {kind : Claim → Kind} {allows : Claim → FSet} {own claims again} :
    planAt own (fun t c => defaultMin (kind c) (allows c) t) claims again .a = [] :=
  plan_nil fun c m hm => by
    obtain ⟨_, rfl⟩ := mem_owedAt.1 hm
    cases hk : kind c <;> simp [defaultMin]

/-- **A clean checkout of a qualified commit is green at the first tier.** A run with any records is green at some tier;
then the first tier is green on the same tree with no record at all. -/
theorem clean_checkout {kind : Claim → Kind} {allows : Claim → FSet} {own claims again t R}
    (h : judge (owedAt (fun t c => defaultMin (kind c) (allows c) t) claims t)
      (planAt own (fun t c => defaultMin (kind c) (allows c) t) claims again t) R [] = .green) :
    judge (owedAt (fun t c => defaultMin (kind c) (allows c) t) claims .a) [] [] [] = .green := by
  obtain ⟨c, k, hk, hw⟩ := ((judge_spec _ _ _ _).1 h).somethingAsked
  obtain ⟨hc, rfl⟩ := mem_owedAt.1 hk
  refine (judge_spec _ _ _ _).2 ⟨rfl, by simp, by simp, ⟨c, _, mem_owedAt.2 ⟨hc, rfl⟩, ?_⟩, fun c k hk => ⟨by simp, ?_⟩⟩
  · intro e; apply hw
    cases hk : kind c <;> rw [hk] at e <;> cases t <;> simp_all [defaultMin]
  · obtain ⟨_, rfl⟩ := mem_owedAt.1 hk
    cases hk : kind c <;> simp [defaultMin]

/-- **The floor of a kind at a tier**: what the policy can say before it knows a claim. `more` is the number of its draws after
the first. -/
def floorOf (more : Nat) (k : Kind) (t : Tier) : Ratchet.Floor := match k, t with
  | .waived, _ => .waived
  | _, .a | .rule, _ => .structural
  | .everyAnswer, .b | .everyAnswer, .c | .conforms _ _, .b => .structural
  | .everyAnswer, .d => .need .all explores
  | .case _, _ => .need (.draws 0) anyEngine
  | .law _, _ | .decision _, .b | .own _, .b => .need (.draws more) anyEngine
  | .decision _, _ => .need .all forAll
  | .own _, _ => .need .all onlyKernel
  | .adequate _, _ => .need (.bound 2) anyEngine
  | .world _ _ _, .b => .need (.bound 0) explores
  | .world _ _ _, .c => .need (.bound 1) explores
  | .world _ _ _, .d => .need (.bound 2) explores
  | .conforms _ _, .c => .need (.bound 0) replays
  | .conforms _ _, .d => .need (.bound 2) replays

/-- The points that a claim of this kind states are its own first draws, and its own bounds. -/
def Kind.Of (o : Ratchet.Own) (more : Nat) : Kind → Prop
  | .law s | .decision s | .own s => s = sampled o.draw more
  | .case s => s = sampled o.draw 0
  | .adequate s => s = o.bound 2
  | .world a b c => a = o.bound 0 ∧ b = o.bound 1 ∧ c = o.bound 2
  | .conforms a b => a = o.bound 0 ∧ b = o.bound 2
  | _ => True

/-- **The default minimum of a claim is the floor of its kind, at the claim's own points.** -/
theorem default_is_the_floor {o : Ratchet.Own} {more : Nat} {k : Kind} (h : k.Of o more) (t : Tier) :
    defaultMin k o.allows t = (floorOf more k t).at o := by
  cases k <;> cases t <;> simp_all [Kind.Of, defaultMin, floorOf, Ratchet.Floor.at, Ratchet.Amount.cover]

/-- **No search up to a bound is enough for a claim about every answer.** At qualification it is met only by a result
for all answers. An explorer can give one where it tried every answer that the type has; a result on stated answers does
not meet the minimum, whatever the engine and however large the bound. -/
theorem every_answer_needs_all {e : Ev} {allows : FSet} (h : meets e (defaultMin .everyAnswer allows .d) = true) :
    ∃ b a, e = .held .all b a := by
  cases e with
  | refuted w => cases h
  | held k b a => cases k with
    | all => exact ⟨b, a, rfl⟩
    | only s hs => cases h

/-- **Countermodel: the minimum of a claim about every answer as a bound.** Answers up to 4 were explored and the law
forces the outcome on each; it also accepts the answer 5, which does not have the outcome. The bounded minimum is met,
and the claim is false. -/
theorem every_answer_by_bound : ∃ (tried : Cov) (accepts : Nat → Prop) (outcome : Nat → Prop),
    meets (.held tried Base.explorer (.of [])) (.need tried Strength.explored.admits (.of [])) = true ∧
    (∀ y, tried.Has y → accepts y → outcome y) ∧ ¬ (∀ y, accepts y → outcome y) := by
  refine ⟨.of [0, 1, 2, 3, 4] (by simp), fun y => y = 0 ∨ y = 5, fun y => y = 0, by decide, fun y hy ha => ?_, fun h => ?_⟩
  · rw [Cov.has_of] at hy
    rcases ha with rfl | rfl
    · rfl
    · simp at hy
  · exact absurd (h 5 (.inr rfl)) (by simp)

/-! ## Q0 -/

/-- **Q0. At the first tier the verdict does not depend on the run.** Nothing owed needs an engine, so the plan is
empty. What is owed and the errors of its derivation are a function of the tree and of the inputs of the build. Then
two runs on the same tree and the same inputs that end in a verdict end in the same one: whatever record files lie
around, whether a cache is read, and however long it takes. -/
theorem q0 {Tree Build : Type} (derive : Tree → Build → List Ob × List Err) (tree : Tree) (build : Build)
    (structural : ∀ c m, (c, m) ∈ (derive tree build).1 → m = .waived ∨ m = .structural)
    {tasks} {run run' : Run} (hp : run.plan = plan tasks (derive tree build).1 [])
    (hp' : run'.plan = plan tasks (derive tree build).1 []) {found found' inTime inTime' v v'}
    (h : finish inTime (run.judge (derive tree build).1 found (derive tree build).2) = .verdict v)
    (h' : finish inTime' (run'.judge (derive tree build).1 found' (derive tree build).2) = .verdict v') : v = v' := by
  have none : ∀ (run : Run) found, run.plan = plan tasks (derive tree build).1 [] → run.admit found = [] := by
    intro run found hp
    rw [List.eq_nil_iff_forall_not_mem]
    intro r hr
    obtain ⟨f, _, hv, _⟩ := mem_admit.1 hr
    have := hv.required
    rw [hp, plan_nil structural] at this
    cases this
  unfold finish at h h'
  split at h <;> split at h' <;> cases h <;> cases h'
  rw [Run.judge, Run.judge, none run found hp, none run' found' hp', hp, hp']

/-- A run that passed its time has no verdict, and so it is never green. -/
theorem over_budget_is_no_verdict (c : Color) : finish false c ≠ .verdict .green := by simp [finish]

/-- **Countermodel: a budget that is an error of the verdict.** Then one tree has two verdicts, by the clock. -/
theorem q0_budget_as_error : ∃ (obs : List Ob) (errors : Nat → List Err), (∀ c m, (c, m) ∈ obs → m = .structural) ∧
    (∀ seconds, errors seconds = if seconds ≤ 10 then [] else [1]) ∧
    judge obs [] [] (errors 9) = .green ∧ judge obs [] [] (errors 11) = .red :=
  ⟨[(0, .structural)], fun s => if s ≤ 10 then [] else [1], by simp, fun _ => rfl, by decide, by decide⟩

/-- **Countermodel: "a function of the tree alone".** The crate reads a variable of the environment while it is
compiled, and with one value it has a function that breaks a rule. -/
theorem q0_tree_alone : ∃ (derive : Unit → Bool → List Ob × List Err),
    (∀ tree build c m, (c, m) ∈ (derive tree build).1 → m = .structural) ∧
    judge (derive () true).1 [] [] (derive () true).2 ≠ judge (derive () false).1 [] [] (derive () false).2 :=
  ⟨fun _ v => ([(0, .structural)], if v then [1] else []), by simp, by decide⟩

end Spec3.Judge.Tiers

/-! # What a key stands for in 3.0 -/
namespace Spec3.Judge.Key
open Spec3.Cache

/-- **Everything the answer of an engine may depend on.** The key is the hash of this. -/
structure Input where
  /-- the kind of the claim, and its arguments -/
  kind : Nat
  args : List Nat
  /-- each definition that the claim starts from, with the part it plays: subject, law, invariant of the argument's type,
  generator, case, witness, observation, model -/
  roots : List (Nat × Nat)
  /-- each definition that the roots reach, with its content -/
  table : List (Nat × Body)
  /-- the variables of the environment that the compiler read -/
  env : List (Nat × Nat)
  /-- target, features, overflow checks, panic strategy, profile -/
  unit : Nat
  toolchain : Nat
  engine : Nat
  /-- tauten's own digest -/
  tool : Nat
  /-- of the engine, with its limits -/
  config : Nat
  draw : Nat
  /-- for a claim of conformance: the artifact, and the runs selected for replay -/
  artifact : Option Nat
  runs : List Nat
deriving DecidableEq

/-- **Q2. Reuse is sound**, given two things that are not shown here: the hash does not confuse two inputs in use, and
the answer of the engine is a function of the input. -/
theorem q2 {Key Out : Type} {hash : Input → Key} {used : Input → Prop}
    (noCollision : ∀ i j, used i → used j → hash i = hash j → i = j) (engine : Input → Out)
    {i j : Input} (hi : used i) (hj : used j) (h : hash i = hash j) : engine i = engine j := by
  rw [noCollision i j hi hj h]

/-- **A claim keeps its name, and its key does not.** The law under one name is changed. The claim is the same, so its job is the
same and the ledger and the manifest find it. The record of the old law has the old key, and it is no record of this run. -/
theorem changed_law_same_claim : ∃ (job : Job) (before after : Nat) (run : Run) (old : Found), before ≠ after ∧
    run.plan = [job] ∧ old.record.job = job ∧ old.key = before ∧ run.key job = after ∧ run.valid old = false ∧
    run.valid { old with key := after } = true :=
  ⟨⟨1, ⟨100, 0, 0, .evidence⟩⟩, 10, 11,
    ⟨2, true, [⟨1, ⟨100, 0, 0, .evidence⟩⟩], fun _ => 11, fun _ => ⟨.of [1] (by simp), Base.sampler, .of []⟩⟩,
    ⟨⟨⟨1, ⟨100, 0, 0, .evidence⟩⟩, .held (.of [1] (by simp)) Base.sampler (.of [])⟩, 10, 1⟩, by decide⟩

/-! ## The table -/

/-- The definitions reached from the roots. -/
def Cone (p : Prog) (roots : List Nat) (g : Nat) : Prop := ∃ f ∈ roots, Reach p f g

/-- **The cone is the least set that has the roots and everything its members refer to.** -/
theorem cone_least {p : Prog} {roots : List Nat} :
    (∀ f ∈ roots, Cone p roots f) ∧ (∀ g h, Cone p roots g → h ∈ (p g).calls → Cone p roots h) ∧
    ∀ S : Nat → Prop, (∀ f ∈ roots, S f) → (∀ g h, S g → h ∈ (p g).calls → S h) → ∀ g, Cone p roots g → S g := by
  refine ⟨fun f hf => ⟨f, hf, .refl f⟩, ?_, ?_⟩
  · rintro g h ⟨f, hf, hr⟩ hh
    refine ⟨f, hf, ?_⟩
    clear hf
    induction hr with
    | refl f => exact .step hh (.refl h)
    | step hm _ ih => exact .step hm (ih hh)
  · rintro S h0 hs g ⟨f, hf, hr⟩
    have := h0 f hf
    clear hf
    induction hr with
    | refl => exact this
    | step hm _ ih => exact ih (hs _ _ this hm)

/-- **A change outside the cone changes nothing in the table**: the same definitions are reached, with the same
content. -/
theorem outside_the_cone {p q : Prog} {roots : List Nat} (h : ∀ g, Cone p roots g → p g = q g) (g : Nat) (b : Body) :
    (Cone p roots g ∧ p g = b) ↔ (Cone q roots g ∧ q g = b) := by
  have there : ∀ g, Cone p roots g → Cone q roots g := fun g hg =>
    (cone_least.2.2 (fun g => Cone p roots g ∧ Cone q roots g)
      (fun f hf => ⟨cone_least.1 f hf, cone_least.1 f hf⟩)
      (fun g k hg hk => ⟨cone_least.2.1 g k hg.1 hk, cone_least.2.1 g k hg.2 (h g hg.1 ▸ hk)⟩) g hg).2
  have back : ∀ g, Cone q roots g → Cone p roots g := fun g hg =>
    (cone_least.2.2 (fun g => Cone p roots g ∧ Cone q roots g)
      (fun f hf => ⟨cone_least.1 f hf, cone_least.1 f hf⟩)
      (fun g k hg hk => ⟨cone_least.2.1 g k hg.1 (h g hg.1 ▸ hk), cone_least.2.1 g k hg.2 hk⟩) g hg).1
  exact ⟨fun ⟨hg, e⟩ => ⟨there g hg, h g hg ▸ e⟩, fun ⟨hg, e⟩ => ⟨back g hg, (h g (back g hg)).trans e⟩⟩

/-- **And the table is enough**: two programs that agree on it compute the same from every root. -/
theorem table_is_enough {p q : Prog} {roots : List Nat} (h : ∀ g, Cone p roots g → p g = q g) :
    ∀ f ∈ roots, ∀ fuel x, eval p fuel f x = eval q fuel f x := fun f hf fuel x =>
  closure_table_sound (fun g hg => h g ⟨f, hf, hg⟩) fuel x

/-! ## Wrong keys -/

/-- The parts a definition can play. -/
abbrev subject := 0
abbrev law := 1
abbrev invariant := 2
abbrev generator := 3

def Input.prog (i : Input) : Prog := fun g => (i.table.lookup g).getD (.const 0)
/-- What the definition in this part computes. -/
def Input.at (i : Input) (part : Nat) (x : Bool) : Nat :=
  eval i.prog 5 ((i.roots.lookup part).getD 999) x

/-- A sampler in small: `config` draws, numbered from `draw` on, are made by the generator; on each that the invariant
of the argument's type admits, the subject gives what the law says. -/
def sampler (i : Input) : Bool := (List.range i.config).all fun k =>
  let x := i.at generator ((i.draw + k) % 2 == 0) != 0
  i.at invariant x == 0 || i.at subject x == i.at law x

/-- A replay in small: an artifact fails on the run that has its number. -/
def replay (i : Input) : Bool := i.runs.all fun r => some r != i.artifact

/-- Definition 0 is `a`: 10 if its argument is true, and otherwise what `b` gives. Definition 1 is `b`: 20 if true, and
otherwise 30, with a call of `a` on a path that is never taken. 2 is the law: always 10. 3 admits every argument. 4 always
draws true. The claim is the law about `a`. -/
def lawOfA : Input where
  kind := 1
  args := []
  roots := [(subject, 0), (law, 2), (invariant, 3), (generator, 4)]
  table := [(0, .branch (.const 10) (.call 1)), (1, .branch (.const 20) (.branch (.call 0) (.const 30))),
    (2, .const 10), (3, .const 1), (4, .const 1)]
  env := []
  unit := 0
  toolchain := 0
  engine := 0
  tool := 0
  config := 1
  draw := 0
  artifact := none
  runs := []

/-- The same law about `b`. -/
def lawOfB : Input := { lawOfA with roots := [(subject, 1), (law, 2), (invariant, 3), (generator, 4)] }

/-! ## The seed of a sampler -/

/-- The definitions that the claim itself starts from: every part but the subject. -/
def Input.stated (i : Input) : List (Nat × Nat) := i.roots.filter (·.1 != subject)

/-- **What the seed of a sampler is the hash of**: the claim and the number of the draw. It has the kind, the arguments,
the statement, the types and the generator with everything that these refer to. It leaves out the body of the subject, the
number of draws, the engine, the toolchain and the unit. -/
structure Seed where
  kind : Nat
  args : List Nat
  roots : List (Nat × Nat)
  table : Nat → Option Body
  draw : Nat

open Classical in
noncomputable def Input.seed (i : Input) : Seed where
  kind := i.kind
  args := i.args
  roots := i.stated
  table := fun g => if Cone i.prog (i.stated.map (·.2)) g then some (i.prog g) else none
  draw := i.draw

/-- **A change of the function does not change the draws**, nor does a change of anything else that the claim does not
refer to: another count, engine, toolchain or unit. -/
theorem seed_forgets_the_body {i j : Input} (kind : i.kind = j.kind) (args : i.args = j.args)
    (stated : i.stated = j.stated) (draw : i.draw = j.draw)
    (same : ∀ g, Cone i.prog (i.stated.map (·.2)) g → i.prog g = j.prog g) : i.seed = j.seed := by
  unfold Input.seed
  rw [kind, args, draw, ← stated]
  congr 1
  funext g
  have h := outside_the_cone same g
  by_cases hi : Cone i.prog (i.stated.map (·.2)) g
  · have hj := (h (i.prog g)).1 ⟨hi, rfl⟩
    rw [ite_eq_left hi, ite_eq_left hj.1, hj.2]
  · have hj : ¬ Cone j.prog (i.stated.map (·.2)) g := fun hj => hi ((h (j.prog g)).2 ⟨hj, rfl⟩).1
    rw [ite_eq_right hi, ite_eq_right hj]

/-- **And a change of the claim is never hidden**: equal seeds are of one claim. -/
theorem seed_sees_the_claim {i j : Input} (h : i.seed = j.seed) :
    i.kind = j.kind ∧ i.args = j.args ∧ i.stated = j.stated ∧ i.draw = j.draw ∧
    ∀ g, Cone i.prog (i.stated.map (·.2)) g → Cone j.prog (j.stated.map (·.2)) g ∧ i.prog g = j.prog g := by
  refine ⟨congrArg Seed.kind h, congrArg Seed.args h, congrArg Seed.roots h, congrArg Seed.draw h, fun g hg => ?_⟩
  have ht := congrFun (congrArg Seed.table h) g
  simp only [Input.seed, ite_eq_left hg] at ht
  split at ht
  · rename_i hj; exact ⟨hj, Option.some.inj ht⟩
  · cases ht

/-- **Countermodel: the seed made from the whole input without the number of draws.** The body of `a` changes and the law
about it does not. The whole input differs, and so the draws would; the seed is the same. -/
theorem seed_of_everything : ∃ i j : Input, i.seed = j.seed ∧ i.stated = j.stated ∧
    ({ i with config := 0 } : Input) ≠ { j with config := 0 } := by
  let j : Input := { lawOfA with table := (0, .const 10) :: lawOfA.table.tail }
  refine ⟨lawOfA, j, seed_forgets_the_body rfl rfl rfl rfl fun g hg => ?_, rfl, by decide⟩
  have : g ∈ [2, 3, 4] := by
    refine cone_least.2.2 (· ∈ [2, 3, 4]) (fun f hf => ?_) (fun g h hg hh => ?_) g hg
    · revert hf; simp [Input.stated, lawOfA]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp [Input.prog, lawOfA, List.lookup, Body.calls] at hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl <;> rfl

/-- The input as it was first repaired: the table, the settings and the draw, and not what the definitions are for. -/
def withoutParts (i : Input) :=
  (i.table, i.env, i.unit, i.toolchain, i.engine, i.tool, i.config, i.draw)

/-- **Countermodel: a table that does not say which definition plays which part.** `a` and `b` reach each other, so the
law about `a` and the law about `b` reach the same definitions. One key, and the law holds of `a` and fails of `b`. -/
theorem parts_forgotten : withoutParts lawOfA = withoutParts lawOfB ∧ sampler lawOfA = true ∧ sampler lawOfB = false ∧
    Reach lawOfA.prog 0 1 ∧ Reach lawOfB.prog 1 0 :=
  ⟨rfl, by decide, by decide, .step (g := 1) (by decide) (.refl 1), .step (g := 0) (by decide) (.refl 0)⟩

/-- **Countermodel: conformance without its artifact or its runs.** -/
theorem artifact_forgotten : ∃ i j k : Input, withoutParts i = withoutParts j ∧ withoutParts i = withoutParts k ∧
    replay i = true ∧ replay j = false ∧ replay k = false ∧ i.runs = j.runs ∧ i.artifact = k.artifact :=
  ⟨{ lawOfA with artifact := some 2, runs := [1] }, { lawOfA with artifact := some 1, runs := [1] },
    { lawOfA with artifact := some 2, runs := [1, 2] }, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩

/-- A key is unsound when there are two inputs that it confuses and the engine tells apart. -/
theorem unsound {K Out : Type} {key : Input → K} {engine : Input → Out} (i j : Input) (h : key i = key j)
    (d : engine i ≠ engine j) : ¬ Sound key engine := fun hs => d (hs i j h)

/-- The bodies of the table as a set, without whose they are. -/
def bodies (i : Input) (b : Body) : Prop := ∃ g, (g, b) ∈ i.table

/-- The definition in one part is not in the table that is hashed: a cone that forgets the generator, or the invariant
of the argument's type. -/
def withoutDef (g : Nat) (i : Input) : Input := { i with table := i.table.filter (·.1 != g) }

/-- **Each wrong key is unsound for some engine.** The bodies as a set; no generator; no invariant of the argument's
type; no law; no parts; no configuration; no draw; no artifact; no selected runs; and, for an engine that reads just
that, no kind, arguments, environment, unit options, toolchain, engine or tool. -/
theorem wrong_keys_rejected :
    (¬ Sound (fun i : Input => (bodies i, { i with table := [] })) sampler) ∧
    (¬ Sound (withoutDef 4) sampler) ∧ (¬ Sound (withoutDef 3) sampler) ∧ (¬ Sound (withoutDef 2) sampler) ∧
    (¬ Sound (fun i : Input => { i with roots := [] }) sampler) ∧ (¬ Sound (fun i : Input => { i with config := 0 }) sampler) ∧
    (¬ Sound (fun i : Input => { i with draw := 0 }) sampler) ∧
    (¬ Sound (fun i : Input => { i with artifact := none }) replay) ∧ (¬ Sound (fun i : Input => { i with runs := [] }) replay) ∧
    (¬ Sound (fun i : Input => { i with kind := 0 }) Input.kind) ∧ (¬ Sound (fun i : Input => { i with args := [] }) Input.args) ∧
    (¬ Sound (fun i : Input => { i with env := [] }) Input.env) ∧ (¬ Sound (fun i : Input => { i with unit := 0 }) Input.unit) ∧
    (¬ Sound (fun i : Input => { i with toolchain := 0 }) Input.toolchain) ∧
    (¬ Sound (fun i : Input => { i with engine := 0 }) Input.engine) ∧ (¬ Sound (fun i : Input => { i with tool := 0 }) Input.tool) := by
  -- a program with other content in one definition
  let but (g : Nat) (b : Body) (i : Input) : Input :=
    { i with table := i.table.map fun e => if e.1 == g then (g, b) else e }
  refine ⟨?_, unsound lawOfA (but 4 (.const 0) lawOfA) (by decide) (by decide),
    unsound (but 3 (.const 0) lawOfB) lawOfB (by decide) (by decide),
    unsound lawOfA (but 2 (.const 11) lawOfA) (by decide) (by decide),
    unsound lawOfA lawOfB (by decide) (by decide), unsound lawOfB { lawOfB with config := 0 } (by decide) (by decide),
    unsound (but 4 (.branch (.const 1) (.const 0)) lawOfA) { but 4 (.branch (.const 1) (.const 0)) lawOfA with draw := 1 }
      (by decide) (by decide),
    unsound { lawOfA with runs := [1] } { lawOfA with runs := [1], artifact := some 1 } (by decide) (by decide),
    unsound { lawOfA with artifact := some 1 } { lawOfA with runs := [1], artifact := some 1 } (by decide) (by decide),
    unsound lawOfA { lawOfA with kind := 0 } rfl (by decide), unsound lawOfA { lawOfA with args := [1] } rfl (by decide),
    unsound lawOfA { lawOfA with env := [(1, 1)] } rfl (by decide), unsound lawOfA { lawOfA with unit := 1 } rfl (by decide),
    unsound lawOfA { lawOfA with toolchain := 1 } rfl (by decide),
    unsound lawOfA { lawOfA with engine := 1 } rfl (by decide), unsound lawOfA { lawOfA with tool := 1 } rfl (by decide)⟩
  let callee : Input := { lawOfA with table :=
    [(0, .branch (.call 5) (.call 6)), (5, .const 10), (6, .const 20), (2, .const 10), (3, .const 1), (4, .const 1)] }
  let swapped : Input := { lawOfA with table :=
    [(0, .branch (.call 5) (.call 6)), (5, .const 20), (6, .const 10), (2, .const 10), (3, .const 1), (4, .const 1)] }
  refine unsound callee swapped ?_ (by decide)
  refine Prod.ext (funext fun b => propext ?_) rfl
  simp only [bodies, callee, swapped, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor <;> rintro ⟨g, h | h | h | h | h | h⟩ <;> obtain ⟨_, rfl⟩ := h
  · exact ⟨0, by simp⟩
  · exact ⟨6, by simp⟩
  · exact ⟨5, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨4, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨6, by simp⟩
  · exact ⟨5, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨4, by simp⟩

end Spec3.Judge.Key
