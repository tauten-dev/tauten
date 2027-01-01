import Spec3.P06Verdict
/-!
# Page 12: tiers (Q1) and reuse by key (Q2)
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

/-- **Q1, repaired**: minimums that are no refutations, one set of records, one set of errors. That
something was owed need not be assumed: the later tier was green. -/
theorem q1_repaired {P v} (hs : Spec P v) (claims : List Claim) (m : Nat → Claim → Min)
    (hm : ∀ t t' c, t ≤ t' → Min.le P (m t c) (m t' c)) {t t' R X} (ht : t ≤ t')
    (hg : v (claims.map fun c => (c, m t' c)) R X = .green) :
    v (claims.map fun c => (c, m t c)) R X = .green := by
  refine V2' hs ?_ ?_ hg
  · have := ((hs _ _ _).1 hg).2.1
    intro h; exact this (by simpa using h)
  · intro c k h
    obtain ⟨c', hc', h⟩ := List.mem_map.1 h
    cases h
    exact ⟨m t' c, List.mem_map.2 ⟨c, hc', rfl⟩, hm t t' c ht⟩

/-- **What Q1 does not say**: green at tier d does not give green at tier a of the same tree, because each
tier has its own valid records (tier d trusts the server's cache, tier a the working copy's) and its own
errors. Here the working copy has no record. -/
theorem tiers_with_their_own_records : ∃ (m : Nat → Claim → Min) (valid : Nat → List (Rec Trust)),
    (∀ t t' c, t ≤ t' → Min.le labelPolicy (m t c) (m t' c)) ∧
    verdictR labelPolicy [(0, m 1 0)] (valid 1) [] = .green ∧
    verdictR labelPolicy [(0, m 0 0)] (valid 0) [] = .red :=
  ⟨fun _ _ => .stated, fun t => if t = 0 then [] else [(0, .stated)],
    fun _ _ _ _ => atLeast_refl _ _, by decide, by decide⟩

/-- **The default tier table breaks Q1's hypothesis under the order as written**: `sampled` at tier b and
`verified` at tier d are not in `⊑_Π` unless tier b's minimum lists the verifier's assumptions. -/
theorem default_tiers_not_nested {size AV AP AS n g} (h : ¬ AV ⊆ AS) :
    ¬ PiLe size (defaultPolicy AV AP) (.held (.sampled n g) AS) (.held .all AV) :=
  verified_does_not_meet_sampled h

/-- With the pointwise order and the labels ranked, the default table is nested. -/
theorem default_tiers_nested_repaired :
    Min.le labelPolicy .stated (.held (.sampled 1000 0) ⟨0, []⟩) ∧
    Min.le labelPolicy (.held (.sampled 1000 0) ⟨0, []⟩) (.held .all ⟨2, []⟩) ∧
    Min.le labelPolicy (.held .all ⟨2, []⟩) (.held .all ⟨3, []⟩) := by
  unfold Min.le; decide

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
theorem q2_necessary {Part} {key : Input → Key} {reads : Input → Part} {i j} (hk : key i = key j)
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
