import Spec3.P06Interface
/-!
# Coverage and evidence: the orders as first written, a first repair, and the orders of 3.0

The last part, `Spec3.Judge`, has the laws of the orders that `P06Interface` defines; those are the ones in force.
Everything before it is kept because countermodels speak about it, the first repair (`Trust`, `Policy`, `atLeast`)
included.

The orders are first written the way the page writes them, as the least preorder with the listed
generators (`CovLe`, `EvLe`, `PiLe`). Each then gets an executable comparison, proved equal to it.

Readings chosen here (the page leaves each open):
* `refuted(x)` and `refuted(y)` are equivalent, because the page orders `refuted` without its witness;
* an assumption set is a finite list up to membership;
* a bound is one number, as in 4.2 (page 5 uses a triple for the same word).
-/
namespace Spec3

/-- `κ`: on which inputs a claim held. Generators of samples are named by a number. -/
inductive Cov where
  | sampled (n gen : Nat)
  | bounded (b : Nat)
  | all
deriving DecidableEq, Repr

/-- The order on coverage exactly as 4.2 gives it: the least preorder with four generators. -/
inductive CovLe (size : Nat → Nat) : Cov → Cov → Prop where
  | refl (k) : CovLe size k k
  | trans {a b c} : CovLe size a b → CovLe size b c → CovLe size a c
  | more {n n'} (g) : n ≤ n' → CovLe size (.sampled n g) (.sampled n' g)
  | sampleInBound (n) {g b} : size g ≤ b → CovLe size (.sampled n g) (.bounded b)
  | bound {b b'} : b ≤ b' → CovLe size (.bounded b) (.bounded b')
  | boundInAll (b) : CovLe size (.bounded b) .all

/-- The same order, as a function that can be run. -/
def covLe (size : Nat → Nat) : Cov → Cov → Bool
  | _, .all => true
  | .all, _ => false
  | .sampled n g, .sampled n' g' => g == g' && decide (n ≤ n')
  | .sampled _ g, .bounded b => decide (size g ≤ b)
  | .bounded b, .bounded b' => decide (b ≤ b')
  | .bounded _, .sampled _ _ => false

theorem covLe_refl (size k) : covLe size k k = true := by
  cases k <;> simp [covLe]

theorem covLe_trans {size a b c} (h : covLe size a b = true) (h' : covLe size b c = true) :
    covLe size a c = true := by
  cases a <;> cases b <;> cases c <;> simp only [covLe, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.false_eq_true] at * <;>
    first
    | omega
    | (obtain ⟨rfl, h⟩ := h; first | exact h' | exact ⟨h'.1, Nat.le_trans h h'.2⟩)

/-- The executable comparison is the order of the page. -/
theorem covLe_iff {size a b} : covLe size a b = true ↔ CovLe size a b := by
  constructor
  · intro h
    cases a <;> cases b <;> simp [covLe] at h
    case sampled.sampled => obtain ⟨rfl, h⟩ := h; exact .more _ h
    case sampled.bounded => exact .sampleInBound _ h
    case sampled.all n g => exact .trans (.sampleInBound n (Nat.le_refl (size g))) (.boundInAll _)
    case bounded.bounded => exact .bound h
    case bounded.all => exact .boundInAll _
    case all.all => exact .refl _
  · intro h
    induction h with
    | refl k => exact covLe_refl size k
    | trans _ _ h h' => exact covLe_trans h h'
    | more g h => simp [covLe, h]
    | sampleInBound n h => simp [covLe, h]
    | bound h => simp [covLe, h]
    | boundInAll b => rfl

/-- On coverage the preorder is antisymmetric, so "partial order" is right. -/
theorem covLe_antisymm {size a b} (h : covLe size a b = true) (h' : covLe size b a = true) : a = b := by
  cases a <;> cases b <;> simp_all [covLe] <;> omega

/-- 4.2: a bounded check and a sample with larger inputs are not comparable. -/
theorem bounded_sampled_incomparable :
    ∃ size : Nat → Nat, ¬ CovLe size (.bounded 1) (.sampled 1000000 0) ∧
      ¬ CovLe size (.sampled 1000000 0) (.bounded 1) :=
  ⟨fun _ => 40, by rw [← covLe_iff]; decide, by rw [← covLe_iff]; decide⟩

/-- `Ev`. The type `α` of what a `held` evidence rests on is a parameter: on the page it is a set of
assumptions; the proposal below makes it a pair. -/
inductive Ev (α : Type) where
  | refuted (w : Nat)
  | unchecked
  | stated
  | held (k : Cov) (a : α)
deriving DecidableEq, Repr

def evLe {α} (size : Nat → Nat) (aLe : α → α → Bool) : Ev α → Ev α → Bool
  | .refuted _, _ => true
  | _, .refuted _ => false
  | .unchecked, _ => true
  | _, .unchecked => false
  | .stated, _ => true
  | _, .stated => false
  | .held k a, .held k' a' => covLe size k k' && aLe a a'

theorem evLe_refl {α size} {aLe : α → α → Bool} (hr : ∀ a, aLe a a = true) (e) :
    evLe size aLe e e = true := by
  cases e <;> simp [evLe, covLe_refl, hr]

theorem evLe_trans {α size} {aLe : α → α → Bool}
    (ht : ∀ a b c, aLe a b = true → aLe b c = true → aLe a c = true) {x y z}
    (h : evLe size aLe x y = true) (h' : evLe size aLe y z = true) : evLe size aLe x z = true := by
  cases x <;> cases y <;> cases z <;> simp_all [evLe]
  exact ⟨covLe_trans h.1 h'.1, ht _ _ _ h.2 h'.2⟩

/-! ## As written: assumptions are one set, and `⊑_Π` adds ranked pairs -/

abbrev Asms := List Nat

/-- `A ⊇ A'`: fewer assumptions is stronger. -/
def asmLe (a a' : Asms) : Bool := a'.all (fun x => a.contains x)

theorem asmLe_iff {a a' : Asms} : asmLe a a' = true ↔ a' ⊆ a := by
  simp [asmLe, List.subset_def]

/-- `⊑` of 4.2. -/
abbrev plainLe (size : Nat → Nat) : Ev Asms → Ev Asms → Bool := evLe size asmLe

theorem plainLe_refl (size e) : plainLe size e e = true :=
  evLe_refl (fun a => asmLe_iff.2 (List.Subset.refl a)) e

theorem plainLe_trans {size x y z} (h : plainLe size x y = true) (h' : plainLe size y z = true) :
    plainLe size x z = true :=
  evLe_trans (aLe := asmLe)
    (fun _ _ _ h h' => asmLe_iff.2 (List.Subset.trans (asmLe_iff.1 h') (asmLe_iff.1 h))) h h'

/-- `⊑_Π` of 4.2, as written: the least preorder that contains `⊑` and the ranked pairs. -/
inductive PiLe (size : Nat → Nat) (pairs : List (Ev Asms × Ev Asms)) : Ev Asms → Ev Asms → Prop where
  | base {x y} : plainLe size x y = true → PiLe size pairs x y
  | rank {x y} : (x, y) ∈ pairs → PiLe size pairs x y
  | trans {x y z} : PiLe size pairs x y → PiLe size pairs y z → PiLe size pairs x z

/-- The default policy ranks one pair: `held(all, A_V)` below `held(all, A_P)`. -/
def defaultPolicy (AV AP : Asms) : List (Ev Asms × Ev Asms) := [(.held .all AV, .held .all AP)]

/-- `⊑_Π` for the default policy, executable. -/
def piLe (size : Nat → Nat) (AV AP : Asms) (x y : Ev Asms) : Bool :=
  plainLe size x y || (plainLe size x (.held .all AV) && plainLe size (.held .all AP) y)

theorem piLe_refl (size AV AP e) : piLe size AV AP e e = true := by
  simp [piLe, plainLe_refl]

theorem piLe_trans {size AV AP x y z} (h : piLe size AV AP x y = true)
    (h' : piLe size AV AP y z = true) : piLe size AV AP x z = true := by
  simp only [piLe, Bool.or_eq_true, Bool.and_eq_true] at *
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h3, h4⟩
  · exact .inl (plainLe_trans h h')
  · exact .inr ⟨plainLe_trans h h3, h4⟩
  · exact .inr ⟨h1, plainLe_trans h2 h'⟩
  · exact .inr ⟨h1, h4⟩

/-- The closed form of the least preorder. Everything below about `⊑_Π` uses it. -/
theorem piLe_iff {size AV AP x y} : piLe size AV AP x y = true ↔ PiLe size (defaultPolicy AV AP) x y := by
  constructor
  · intro h
    simp only [piLe, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h'⟩
    · exact .base h
    · exact .trans (.base h) (.trans (.rank (by simp [defaultPolicy])) (.base h'))
  · intro h
    induction h with
    | base h => simp [piLe, h]
    | rank h =>
      simp only [defaultPolicy, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [piLe, plainLe_refl]
    | trans _ _ h h' => exact piLe_trans h h'

/-- **Countermodel (shared assumption).** With any assumption `a` outside `A_P`, a kernel-checked proof
under `a` does not meet a `verified` minimum that allows `a`. -/
theorem piLe_shared_assumption_fails {size AV AP a} (hP : a ∉ AP) (hVP : ¬ AP ⊆ AV) :
    ¬ PiLe size (defaultPolicy AV AP) (.held .all (a :: AV)) (.held .all (a :: AP)) := by
  rw [← piLe_iff]
  simp only [piLe, plainLe, evLe, Bool.or_eq_true, Bool.and_eq_true, asmLe_iff]
  rintro (⟨_, h⟩ | ⟨_, _, h⟩)
  · apply hVP
    intro x hx
    have := h (List.mem_cons_of_mem a hx)
    rcases List.mem_cons.1 this with rfl | h'
    · exact absurd hx hP
    · exact h'
  · exact hP (h (List.mem_cons_self ..))

/-- **Countermodel (labels are not a chain).** A `verified` record does not meet a `sampled` minimum
unless the verifier's own assumptions are listed in that minimum. So "`verified` meets `sampled`",
which pages 6 and 12 use, is false of the order as written. -/
theorem verified_does_not_meet_sampled {size AV AP AS n g} (h : ¬ AV ⊆ AS) :
    ¬ PiLe size (defaultPolicy AV AP) (.held (.sampled n g) AS) (.held .all AV) := by
  rw [← piLe_iff]
  simp only [piLe, plainLe, evLe, Bool.or_eq_true, Bool.and_eq_true, asmLe_iff]
  rintro (⟨_, h'⟩ | ⟨⟨_, h'⟩, _⟩) <;> exact h h'

/-- Concretely, with the page's own assumption sets kept apart (1 the verifier, 2 the translator). -/
theorem verified_does_not_meet_sampled_example :
    piLe (fun _ => 3) [1] [2] (.held (.sampled 1000 0) []) (.held .all [1]) = false := by decide

/-- "a minimum of `proved` is met only by kernel-checked evidence" holds only while `A_V ⊄ A_P`:
if the proof route also trusts everything the verifier trusts, a `verified` record meets `proved`. -/
theorem proved_met_by_verified {size AV AP} (h : AV ⊆ AP) :
    PiLe size (defaultPolicy AV AP) (.held .all AP) (.held .all AV) := by
  apply PiLe.base; simp [plainLe, evLe, covLe, asmLe_iff, h]

/-- A sample of size zero is `held`, and so stands above `stated` and `unchecked`. -/
theorem zero_samples_are_held (size a) :
    plainLe size .stated (.held (.sampled 0 0) a) = true := by simp [plainLe, evLe]

/-! ## Proposal: what was trusted is a pair (engine base, extra assumptions), ordered pointwise -/

/-- What a `held` evidence rests on. `base` names the engine route, `extra` the assumptions of the claim. -/
structure Trust where
  base : Nat
  extra : Asms
deriving DecidableEq, Repr

/-- The policy gives a preorder `rank` on engine bases, and nothing else. -/
structure Policy where
  size : Nat → Nat
  rank : Nat → Nat → Bool
  rank_refl : ∀ b, rank b b = true
  rank_trans : ∀ a b c, rank a b = true → rank b c = true → rank a c = true

def trustLe (P : Policy) (t t' : Trust) : Bool := P.rank t.base t'.base && asmLe t.extra t'.extra

abbrev Evidence := Ev Trust

/-- The repaired order: `held(κ,b,X) ≤ held(κ',b',X')` iff `κ ⊑ κ'`, `b ≤_Π b'` and `X' ⊆ X`. -/
def atLeast (P : Policy) (m e : Evidence) : Bool := evLe P.size (trustLe P) m e

theorem trustLe_refl (P t) : trustLe P t t = true := by
  simp [trustLe, P.rank_refl, asmLe_iff]

theorem trustLe_trans (P : Policy) (a b c) (h : trustLe P a b = true) (h' : trustLe P b c = true) :
    trustLe P a c = true := by
  simp only [trustLe, Bool.and_eq_true, asmLe_iff] at *
  exact ⟨P.rank_trans _ _ _ h.1 h'.1, List.Subset.trans h'.2 h.2⟩

theorem atLeast_refl (P e) : atLeast P e e = true := evLe_refl (trustLe_refl P) e

theorem atLeast_trans {P x y z} (h : atLeast P x y = true) (h' : atLeast P y z = true) :
    atLeast P x z = true := evLe_trans (trustLe_trans P) h h'

/-- The exact specification of the comparison, between two held evidences. -/
theorem atLeast_held_iff {P k b X k' b' X'} :
    atLeast P (.held k ⟨b, X⟩) (.held k' ⟨b', X'⟩) = true ↔
      CovLe P.size k k' ∧ P.rank b b' = true ∧ X' ⊆ X := by
  simp [atLeast, evLe, trustLe, asmLe_iff, covLe_iff]

/-- Shared assumptions no longer matter: a ranked base may be exchanged under any extra set. -/
theorem atLeast_shared_assumption {P b b'} (h : P.rank b b' = true) (X) :
    atLeast P (.held .all ⟨b, X⟩) (.held .all ⟨b', X⟩) = true := by
  rw [atLeast_held_iff]; exact ⟨.refl _, h, List.Subset.refl X⟩

/-- No assumption can enter unseen: evidence that meets a minimum uses only what the minimum lists. -/
theorem atLeast_no_new_assumption {P k b X k' b' X'}
    (h : atLeast P (.held k ⟨b, X⟩) (.held k' ⟨b', X'⟩) = true) : X' ⊆ X := (atLeast_held_iff.1 h).2.2

/-- Four engine bases in the order of the labels: sampler 0, explorer 1, verifier 2, proof kernel 3. -/
def labelPolicy : Policy where
  size := fun _ => 3
  rank := fun a b => decide (a ≤ b)
  rank_refl := by simp
  rank_trans := by simp only [decide_eq_true_eq]; omega

/-- With the labels ranked as a policy, stronger labels meet weaker minimums, and not the reverse. -/
theorem labelPolicy_chain :
    atLeast labelPolicy (.held (.sampled 1000 0) ⟨0, []⟩) (.held (.bounded 4) ⟨1, []⟩) = true ∧
    atLeast labelPolicy (.held (.bounded 4) ⟨1, []⟩) (.held .all ⟨2, []⟩) = true ∧
    atLeast labelPolicy (.held .all ⟨2, []⟩) (.held .all ⟨3, []⟩) = true ∧
    atLeast labelPolicy (.held .all ⟨3, []⟩) (.held .all ⟨2, []⟩) = false := by decide

/-! ## What the order means: the semantics that the words "covers more" claim -/

/-- The inputs a coverage speaks about. `draw seed g i` is the `i`-th input of generator `g`. -/
def covered {X} (sz : X → Nat) (draw : Nat → Nat → Nat → X) (seed : Cov → Nat) (k : Cov) (x : X) : Prop :=
  match k with
  | .sampled n g => ∃ i, i < n ∧ draw (seed k) g i = x
  | .bounded b => sz x ≤ b
  | .all => True

/-- If all samples of one generator are drawn with one seed, a larger coverage covers every input of a
smaller one. -/
theorem covLe_sound {X} {size : Nat → Nat} {sz : X → Nat} {draw : Nat → Nat → Nat → X} {seed : Cov → Nat}
    (hsz : ∀ s g i, sz (draw s g i) ≤ size g)
    (hseed : ∀ n n' g, seed (.sampled n g) = seed (.sampled n' g))
    {a b} (h : covLe size a b = true) (x) (hx : covered sz draw seed a x) : covered sz draw seed b x := by
  cases a <;> cases b <;> simp_all [covLe, covered]
  case sampled.sampled n g n' g' =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, by omega, by rw [hseed n n' g']⟩
  case sampled.bounded n g b =>
    obtain ⟨i, _, rfl⟩ := hx
    exact Nat.le_trans (hsz ..) h
  case bounded.bounded => omega

/-- **Countermodel ("more samples cover more").** Page 12 takes the seed from the key, and the key holds
the number of samples. Then 2 samples need not contain the 1 sample drawn before, although
`sampled(1,γ) ⊑ sampled(2,γ)`: a claim can fail on the smaller coverage and hold on the larger. -/
theorem more_samples_can_see_less :
    ∃ (draw : Nat → Nat → Nat → Nat) (seed : Cov → Nat) (φ : Nat → Prop),
      covLe (fun _ => 9) (.sampled 1 0) (.sampled 2 0) = true ∧
      (∀ x, covered id draw seed (.sampled 2 0) x → φ x) ∧
      ¬ (∀ x, covered id draw seed (.sampled 1 0) x → φ x) := by
  refine ⟨fun s _ _ => s, fun k => match k with | .sampled n _ => n | _ => 0, fun x => x ≠ 1, by decide, ?_, ?_⟩
  · rintro x ⟨_, _, rfl⟩; simp
  · intro h; exact h 1 ⟨0, by omega, rfl⟩ rfl

end Spec3

/-! # The orders of 3.0 -/
namespace Spec3.Judge

theorem FSet.sub_iff {s t : FSet} : s.sub t = true ↔ s ⊆ t := by
  show s.items.all t.items.contains = true ↔ ∀ x, x ∈ s.items → x ∈ t.items
  simp [List.all_eq_true]

theorem FSet.sub_refl (s : FSet) : s.sub s = true := sub_iff.2 fun _ h => h
theorem FSet.sub_trans {s t u : FSet} (h : s.sub t = true) (h' : t.sub u = true) : s.sub u = true :=
  sub_iff.2 fun x hx => sub_iff.1 h' x (sub_iff.1 h x hx)

/-- Two rising lists with the same members are one list. -/
theorem rising_ext {l l' : List Nat} (h : l.Pairwise (· < ·)) (h' : l'.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l ↔ x ∈ l') : l = l' := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons y _ => exact absurd ((hm y).2 (by simp)) (by simp)
  | cons x l ih => cases l' with
    | nil => exact absurd ((hm x).1 (by simp)) (by simp)
    | cons y l' =>
      obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
      obtain ⟨hy, hl'⟩ := List.pairwise_cons.1 h'
      have hxy : x = y := by
        rcases List.mem_cons.1 ((hm x).1 (by simp)) with e | e
        · exact e
        · rcases List.mem_cons.1 ((hm y).2 (by simp)) with e' | e'
          · exact e'.symm
          · have := hx y e'; have := hy x e; omega
      subst hxy
      congr 1
      refine ih hl hl' fun z => ⟨fun hz => ?_, fun hz => ?_⟩
      · rcases List.mem_cons.1 ((hm z).1 (by simp [hz])) with rfl | e
        · exact absurd (hx _ hz) (Nat.lt_irrefl _)
        · exact e
      · rcases List.mem_cons.1 ((hm z).2 (by simp [hz])) with rfl | e
        · exact absurd (hy _ hz) (Nat.lt_irrefl _)
        · exact e

theorem FSet.sub_antisymm {s t : FSet} (h : s.sub t = true) (h' : t.sub s = true) : s = t := by
  have := rising_ext s.rising t.rising fun x => ⟨sub_iff.1 h x, sub_iff.1 h' x⟩
  cases s; cases t; cases this; rfl

theorem FSet.mem_of {l : List Nat} {x : Nat} : x ∈ FSet.of l ↔ x ∈ l := by
  show x ∈ l.foldr FSet.insert [] ↔ x ∈ l
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.foldr_cons, FSet.mem_insert, List.mem_cons, ih]

/-- A finite set is not everything. -/
theorem FSet.missing (s : FSet) : ∃ x, x ∉ s := by
  have : ∀ l : List Nat, ∃ b, ∀ x ∈ l, x < b := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨a + b + 1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hb x hx; omega
  obtain ⟨b, hb⟩ := this s.items
  exact ⟨b, fun h => Nat.lt_irrefl b (hb b h)⟩

/-! ## Coverage -/

/-- **Coverage is compared by inclusion, exactly.** The comparison says yes if and only if every point of the first
is a point of the second. -/
theorem covLe_iff {a b : Cov} : covLe a b = true ↔ ∀ x, a.Has x → b.Has x := by
  cases a <;> cases b <;> simp only [covLe, Cov.Has, reduceCtorEq, false_iff, true_iff]
  case only.only => exact FSet.sub_iff
  case only.all => exact fun _ _ => trivial
  case all.only s _ => intro h; obtain ⟨x, hx⟩ := s.missing; exact hx (h x trivial)
  case all.all => exact fun _ _ => trivial

/-- What holds on every point of a coverage holds on every point of a smaller one. -/
theorem covLe_sound {a b : Cov} (h : covLe a b = true) {φ : Nat → Prop} (hb : ∀ x, b.Has x → φ x) :
    ∀ x, a.Has x → φ x := fun x hx => hb x (covLe_iff.1 h x hx)

theorem covLe_refl (a : Cov) : covLe a a = true := covLe_iff.2 fun _ h => h
theorem covLe_trans {a b c : Cov} (h : covLe a b = true) (h' : covLe b c = true) : covLe a c = true :=
  covLe_iff.2 fun x hx => covLe_iff.1 h' x (covLe_iff.1 h x hx)
theorem covLe_antisymm {a b : Cov} (h : covLe a b = true) (h' : covLe b a = true) : a = b := by
  cases a <;> cases b <;> simp only [covLe, reduceCtorEq] at h h'
  case only.only => cases FSet.sub_antisymm h h'; rfl
  case all.all => rfl

/-- **No coverage is empty**, so nothing was shown by a sampler that drew nothing. -/
theorem sampled_zero_excluded (k : Cov) : ∃ x, k.Has x := by
  cases k with
  | all => exact ⟨0, trivial⟩
  | only s hs => exact (List.exists_mem_of_ne_nil _ hs).imp fun _ h => h

/-- The points of a list that is not empty. -/
def Cov.of (l : List Nat) (h : l ≠ []) : Cov := .only (.of l) (by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  exact List.ne_nil_of_mem (FSet.mem_of.2 hx))

theorem Cov.has_of {l : List Nat} {h} {x : Nat} : (Cov.of l h).Has x ↔ x ∈ l := FSet.mem_of

/-- The first `more + 1` draws of a sequence. The sequence is fixed by the generator and the seed, and the count is
no part of either. -/
def sampled (draw : Nat → Nat) (more : Nat) : Cov :=
  .of ((List.range (more + 1)).map draw) (by simp)

theorem sampled_has {draw : Nat → Nat} {more x : Nat} :
    (sampled draw more).Has x ↔ ∃ i, i ≤ more ∧ draw i = x := by
  rw [sampled, Cov.has_of]; simp [Nat.lt_succ_iff]

/-- **More draws of one sequence cover more**, so a tool may compare the counts when generator and seed are the same. -/
theorem sampled_more {draw : Nat → Nat} {n n' : Nat} (h : n ≤ n') :
    covLe (sampled draw n) (sampled draw n') = true :=
  covLe_iff.2 fun _ hx => by
    obtain ⟨i, hi, hx⟩ := sampled_has.1 hx
    exact sampled_has.2 ⟨i, Nat.le_trans hi h, hx⟩

/-- The domain an explorer visits: the points up to a size whose scalar parts are all in a stated set of
representatives. `shape` lists the points of the shape. -/
def explored (size : Nat → Nat) (parts : Nat → List Nat) (shape : List Nat) (bound : Nat) (reps : FSet) :
    List Nat :=
  shape.filter fun x => decide (size x ≤ bound) && (parts x).all fun p => decide (p ∈ reps)

/-- **A larger bound over more representatives covers more**, so a tool may compare bound and representatives, both. -/
theorem explored_more {size : Nat → Nat} {parts : Nat → List Nat} {shape : List Nat} {b b' : Nat} {D D' : FSet}
    {h h'} (hb : b ≤ b') (hD : D.sub D' = true) :
    covLe (.of (explored size parts shape b D) h) (.of (explored size parts shape b' D') h') = true := by
  refine covLe_iff.2 fun x hx => ?_
  rw [Cov.has_of] at hx ⊢
  simp only [explored, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx ⊢
  exact ⟨hx.1, Nat.le_trans hx.2.1 hb, fun p hp => FSet.sub_iff.1 hD p (hx.2.2 p hp)⟩

/-! ### Coverage compared by size or by count -/

/-- **Countermodel: size in place of the domain.** Every draw has a size within the bound that was explored, and the
claim held on all that was explored; it fails on a draw. The explorer used 0, 1 and 255 for a byte, the sampler drew
77, and a byte has size 1 whatever its value. -/
theorem size_certifies_unexplored : ∃ (size : Nat → Nat) (domain : List Nat) (draw : Nat → Nat) (bound : Nat)
    (φ : Nat → Prop), (∀ x ∈ domain, size x ≤ bound) ∧ (∀ i, size (draw i) ≤ bound) ∧
      (∀ x ∈ domain, φ x) ∧ ¬ ∀ i, φ (draw i) :=
  ⟨fun _ => 1, [0, 1, 255], fun _ => 77, 1, fun x => x ≠ 77, by simp, by simp, by decide, by simp⟩

/-- And inclusion says no to that pair. -/
theorem size_certifies_unexplored_excluded :
    covLe (sampled (fun _ => 77) 0) (.of [0, 1, 255] (by simp)) = false := by decide

/-- To compare how many points there are, as in "at least as many samples" or "at least as many replayed runs". -/
def countLe : Cov → Cov → Bool
  | _, .all => true
  | .all, .only _ _ => false
  | .only s _, .only t _ => decide (s.items.length ≤ t.items.length)

/-- **Countermodel: a count in place of a selection.** The policy asks for run 0, runs 1 and 2 were replayed, two is
more than one, and the artifact fails on run 0. -/
theorem count_misses_selection : ∃ (asked replayed : Cov) (φ : Nat → Prop),
    countLe asked replayed = true ∧ (∀ x, replayed.Has x → φ x) ∧ ¬ (∀ x, asked.Has x → φ x) ∧
      covLe asked replayed = false := by
  refine ⟨.of [0] (by simp), .of [1, 2] (by simp), fun x => x ≠ 0, by decide, fun x hx => ?_, fun h => ?_, by decide⟩
  · rw [Cov.has_of] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  · exact h 0 (Cov.has_of.2 (by simp)) rfl

/-! ## Evidence and minimums -/

/-- What `meets` has to be, with no reference to how it is computed: the evidence held, every point owed was covered,
the base is admitted, and every assumption it rests on is allowed. -/
def Meets (e : Ev) (m : Min) : Prop := ∃ k b a km bm am,
  e = .held k b a ∧ m = .need km bm am ∧ (∀ x, km.Has x → k.Has x) ∧ b ∈ bm ∧ a ⊆ am

theorem meets_iff {e : Ev} {m : Min} : meets e m = true ↔ Meets e m := by
  cases e <;> cases m <;> simp [meets, Meets, covLe_iff, FSet.sub_iff, and_assoc]

theorem evLe_refl (e : Ev) : evLe e e = true := by cases e <;> simp [evLe, covLe_refl, FSet.sub_refl]

theorem evLe_trans {a b c : Ev} (h : evLe a b = true) (h' : evLe b c = true) : evLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp only [evLe, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at *
  case refuted.refuted.refuted => exact h.trans h'
  exact ⟨⟨covLe_trans h.1.1 h'.1.1, h.1.2.trans h'.1.2⟩, FSet.sub_trans h'.2 h.2⟩

theorem evLe_antisymm {a b : Ev} (h : evLe a b = true) (h' : evLe b a = true) : a = b := by
  cases a <;> cases b <;> simp_all only [evLe, Bool.and_eq_true, beq_iff_eq, reduceCtorEq]
  rw [covLe_antisymm h.1.1 h'.1.1, FSet.sub_antisymm h'.2 h.2]

/-- The order on evidence in full, for two that held: inclusion of points, one base, inclusion of assumptions. -/
theorem evLe_held_iff {k k' : Cov} {b b' : Base} {e e' : FSet} :
    evLe (.held k b e) (.held k' b' e') = true ↔ (∀ x, k.Has x → k'.Has x) ∧ b = b' ∧ e' ⊆ e := by
  simp [evLe, covLe_iff, FSet.sub_iff, and_assoc]

/-- **Stronger evidence meets whatever weaker evidence met.** -/
theorem meets_mono {e e' : Ev} {m : Min} (h : evLe e e' = true) (hm : meets e m = true) : meets e' m = true := by
  cases m <;> cases e <;> cases e' <;>
    simp only [evLe, meets, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at *
  exact ⟨⟨covLe_trans hm.1.1 h.1.1, h.1.2 ▸ hm.1.2⟩, FSet.sub_trans h.2 hm.2⟩

theorem minLe_refl (m : Min) : m.le m = true := by cases m <;> simp [Min.le, covLe_refl, FSet.sub_refl]

theorem minLe_trans {a b c : Min} (h : a.le b = true) (h' : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp_all only [Min.le, Bool.and_eq_true, reduceCtorEq]
  exact ⟨⟨covLe_trans h.1.1 h'.1.1, FSet.sub_trans h'.1.2 h.1.2⟩, FSet.sub_trans h'.2 h.2⟩

/-- Two minimums that are each at least the other are one minimum. -/
theorem minLe_antisymm {a b : Min} (h : a.le b = true) (h' : b.le a = true) : a = b := by
  cases a <;> cases b <;> simp_all only [Min.le, Bool.and_eq_true, reduceCtorEq]
  rw [covLe_antisymm h.1.1 h'.1.1, FSet.sub_antisymm h'.1.2 h.1.2, FSet.sub_antisymm h'.2 h.2]

theorem minLe_need_iff {k k' : Cov} {b b' e e' : FSet} : (Min.need k b e).le (.need k' b' e') = true ↔
    (∀ x, k.Has x → k'.Has x) ∧ b' ⊆ b ∧ e' ⊆ e := by
  simp [Min.le, covLe_iff, FSet.sub_iff, and_assoc]

/-- **Evidence that meets a minimum meets every lower `need`.** The lower one has to be a `need`. -/
theorem meets_anti {e : Ev} {k : Cov} {b a : FSet} {m' : Min} (h : (Min.need k b a).le m' = true)
    (hm : meets e m' = true) : meets e (.need k b a) = true := by
  cases m' <;> cases e <;> simp_all only [Min.le, meets, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq]
  exact ⟨⟨covLe_trans h.1.1 hm.1.1, FSet.sub_iff.1 h.1.2 _ hm.1.2⟩, FSet.sub_trans hm.2 h.2⟩

/-- **Countermodel: the same for every minimum.** `structural` is lower than every `need`, and no evidence meets it. -/
theorem meets_anti_fails_below_need : ∃ (e : Ev) (m m' : Min), m.le m' = true ∧ meets e m' = true ∧
    meets e m = false :=
  ⟨.held .all Base.kernel (.of []), .structural, .need .all (.of [Base.kernel]) (.of []), by decide, by decide,
    by decide⟩

/-- A proof and a verifier's result under one shared assumption both meet a minimum that admits both and allows it,
and a proof by sampling does not. Where the minimum admits the kernel alone, the verifier's result does not. -/
theorem admitted_bases :
    let verified : Min := .need .all (.of [Base.verifier, Base.kernel]) (.of [7])
    let proved : Min := .need .all (.of [Base.kernel]) (.of [7])
    meets (.held .all Base.kernel (.of [7])) verified = true ∧ meets (.held .all Base.verifier (.of [7])) verified = true ∧
    meets (.held .all Base.sampler (.of [7])) verified = false ∧ meets (.held .all Base.verifier (.of [7])) proved = false ∧
    meets (.held .all Base.kernel (.of [7, 8])) verified = false := by decide

/-! ## Strengths and labels -/

/-- **A stronger word admits fewer bases**: what meets a minimum of one strength meets the same minimum of every weaker
strength. -/
theorem strengths_nested {e : Ev} {k : Cov} {a : FSet} :
    (meets e (.need k Strength.proved.admits a) = true → meets e (.need k Strength.verified.admits a) = true) ∧
    (meets e (.need k Strength.verified.admits a) = true → meets e (.need k Strength.explored.admits a) = true) ∧
    (meets e (.need k Strength.explored.admits a) = true → meets e (.need k Strength.sampled.admits a) = true) := by
  have h1 : Strength.proved.admits.sub Strength.verified.admits = true := by decide
  have h2 : Strength.verified.admits.sub Strength.explored.admits = true := by decide
  have h3 : Strength.explored.admits.sub Strength.sampled.admits = true := by decide
  refine ⟨meets_anti ?_, meets_anti ?_, meets_anti ?_⟩ <;>
    simp [Min.le, covLe_refl, FSet.sub_refl, h1, h2, h3]

/-- **The printed words `verified` and `proved` mean every point**, by a verifier or by the proof kernel. -/
theorem label_means_all {e : Ev} : (e.label = .verified ↔ ∃ a, e = .held .all Base.verifier a) ∧
    (e.label = .proved ↔ ∃ a, e = .held .all Base.kernel a) := by
  constructor <;> constructor
  · intro h; unfold Ev.label at h; split at h <;> first | (cases h; done) | exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩; rfl
  · intro h; unfold Ev.label at h; split at h <;> first | (cases h; done) | exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩; rfl

/-- **A claim about every point is met by nothing less**: whatever the engine, a result on stated points does not meet
it, however many they are. -/
theorem bounded_misses_all {k : Cov} (stated : k ≠ .all) {b : Base} {a bm am : FSet} :
    meets (.held k b a) (.need .all bm am) = false := by
  cases k with
  | all => exact absurd rfl stated
  | only _ _ => rfl

end Spec3.Judge
