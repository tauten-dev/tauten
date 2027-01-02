import Spec3.P06Verdict
/-!
# Page 7: the manifest, the four marks, the count, R1 and R2

Part A is the page as first written. Part B shows what a count of zero lets through there. Part C is the ratchet of
3.0, over the minimums, evidence and judge of `P06Interface`.

Readings chosen in part A: a key names its kind, so two values under one key are of one kind; the two rules for
absent entries are applied as written and every other absence falls under "otherwise"; `⊑_Π` is one order
for both manifests (the page does not say whose ranking compares two minimums when the rankings differ).
-/
namespace Spec3.Ratchet
open Spec3

inductive Mark where | same | tighter | looser | incomparable
deriving DecidableEq, Repr

/-! ## Part A: as written -/

/-- One entry. Hashes and reasons are numbers. -/
inductive Val where
  | budget (kinds : List Nat)
  | relaxation (reason : Nat)
  | minimum (e : Ev Asms)
  | ranking (pairs : Nat)
  | bound (k j d : Nat)
  | statement (hash : Nat)
  | subject
  | pin (digest : Nat)
  | gate (hash : Nat)
  | objective (hash : Nat)
  | tier (seconds : Nat)
deriving DecidableEq, Repr

/-- `v' ⊵ v` for two present entries, row by row of 7.1. -/
def tight (le : Ev Asms → Ev Asms → Bool) : Val → Val → Bool
  | .budget v', .budget v => v'.all (v.contains ·)
  | .relaxation _, .relaxation _ => true
  | .minimum v', .minimum v => le v v'
  | .bound k' j' d', .bound k j d => decide (k ≤ k') && decide (j ≤ j') && decide (d ≤ d')
  | .subject, .subject => true
  | .tier s', .tier s => decide (s' ≤ s)
  | v', v => v' == v

/-- With absent entries: "an absent relaxation is tighter than a present one; an absent subject is looser
than a present one", and nothing for the other kinds. -/
def tightO (le : Ev Asms → Ev Asms → Bool) : Option Val → Option Val → Bool
  | some v', some v => tight le v' v
  | none, some (.relaxation _) => true
  | some .subject, none => true
  | none, none => true
  | _, _ => false

/-- `δ(k)`, its four cases tried in the order the page lists them; arguments: base, candidate. -/
def delta (le : Ev Asms → Ev Asms → Bool) (b c : Option Val) : Mark :=
  if c = b then .same else if tightO le c b then .tighter else if tightO le b c then .looser else .incomparable

def Mark.counts : Mark → Bool
  | .looser | .incomparable => true
  | _ => false

abbrev Manifest := List (Nat × Val)

def Manifest.at (M : Manifest) (k : Nat) : Option Val := (M.find? fun e => e.1 == k).map (·.2)

def keys (B C : Manifest) : List Nat := (B.map (·.1) ++ C.map (·.1)).eraseDups

def count (le : Ev Asms → Ev Asms → Bool) (B C : Manifest) : Nat :=
  ((keys B C).filter fun k => (delta le (B.at k) (C.at k)).counts).length

/-- the default policy's order, with engine 1 the verifier and 2 the proof route -/
abbrev pi : Ev Asms → Ev Asms → Bool := piLe (fun _ => 3) [1] [2]

theorem at_none {M : Manifest} {k} (h : k ∉ M.map (·.1)) : M.at k = none := by
  unfold Manifest.at
  rw [List.find?_eq_none.2]
  · rfl
  · intro e he hk
    exact h (List.mem_map.2 ⟨e, he, by simpa using hk⟩)

variable {le : Ev Asms → Ev Asms → Bool}

/-- "`count = 0` iff every mark is `same` or `tighter`" (7.2). -/
theorem count_zero_iff {B C : Manifest} :
    count le B C = 0 ↔ ∀ k, (delta le (B.at k) (C.at k)).counts = false := by
  unfold count
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h k
    by_cases hk : k ∈ keys B C
    · simpa using h k hk
    · have : k ∉ B.map (·.1) ∧ k ∉ C.map (·.1) := by
        simpa [keys, List.mem_eraseDups, not_or] using hk
      rw [at_none this.1, at_none this.2]; rfl
  · intro h k _; simp [h k]

theorem not_counts_iff {b c} : (delta le b c).counts = false ↔ c = b ∨ tightO le c b = true := by
  unfold delta
  split
  · simp_all [Mark.counts]
  · split
    · simp_all [Mark.counts]
    · split <;> simp_all [Mark.counts]

/-- **The part of R1 that holds as written**: with a count of zero, every statement, pin, gate, ranking and
objective of the base is there unchanged, every minimum and bound is there and at least as high, no subject
is gone and no relaxation is new. -/
theorem r1_what_holds {B C : Manifest} (h : count le B C = 0) (k : Nat) :
    (∀ s, B.at k = some (.statement s) → C.at k = some (.statement s)) ∧
    (∀ s, B.at k = some (.pin s) → C.at k = some (.pin s)) ∧
    (∀ m, B.at k = some (.minimum m) → ∃ m', C.at k = some (.minimum m') ∧ (m' = m ∨ le m m' = true)) ∧
    (∀ x y z, B.at k = some (.bound x y z) → ∃ x' y' z', C.at k = some (.bound x' y' z') ∧ x ≤ x' ∧ y ≤ y' ∧ z ≤ z') ∧
    (B.at k = some .subject → C.at k = some .subject) ∧
    (∀ r, C.at k = some (.relaxation r) → ∃ r', B.at k = some (.relaxation r')) := by
  have hk := not_counts_iff.1 (count_zero_iff.1 h k)
  generalize B.at k = b at hk
  generalize C.at k = c at hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s rfl; rcases hk with rfl | hk
    · rfl
    · cases c with
      | none => simp [tightO] at hk
      | some v => cases v <;> simp_all [tightO, tight]
  · rintro s rfl; rcases hk with rfl | hk
    · rfl
    · cases c with
      | none => simp [tightO] at hk
      | some v => cases v <;> simp_all [tightO, tight]
  · rintro m rfl; rcases hk with rfl | hk
    · exact ⟨m, rfl, .inl rfl⟩
    · cases c with
      | none => simp [tightO] at hk
      | some v => cases v <;> simp_all [tightO, tight]
  · rintro x y z rfl; rcases hk with rfl | hk
    · exact ⟨x, y, z, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · cases c with
      | none => simp [tightO] at hk
      | some v =>
        cases v <;> simp [tightO, tight] at hk
        exact ⟨_, _, _, rfl, hk.1.1, hk.1.2, hk.2⟩
  · rintro rfl; rcases hk with rfl | hk
    · rfl
    · cases c with
      | none => simp [tightO] at hk
      | some v => cases v <;> simp_all [tightO, tight]
  · rintro r rfl; rcases hk with rfl | hk
    · exact ⟨r, rfl⟩
    · cases b with
      | none => simp [tightO] at hk
      | some v => cases v <;> simp_all [tightO, tight]

def Val.kind : Val → Nat
  | .budget _ => 0 | .relaxation _ => 1 | .minimum _ => 2 | .ranking _ => 3 | .bound .. => 4
  | .statement _ => 5 | .subject => 6 | .pin _ => 7 | .gate _ => 8 | .objective _ => 9 | .tier _ => 10

/-- `⊵` with the page's absent rules is transitive when the order on evidence is, so "a count of zero" is
transitive: the first half of R2. The hypothesis `hkind` is the reading that a key names its kind: without
it a relaxation could go in one commit and a subject take its key in the next. -/
theorem r2_transitive (ht : ∀ x y z, le x y = true → le y z = true → le x z = true) {A B C : Manifest}
    (hkind : ∀ k a c, A.at k = some a → C.at k = some c → a.kind = c.kind)
    (h1 : count le A B = 0) (h2 : count le B C = 0) : count le A C = 0 := by
  rw [count_zero_iff] at *
  intro k
  have h1 := not_counts_iff.1 (h1 k)
  have h2 := not_counts_iff.1 (h2 k)
  have hkind := hkind k
  rw [not_counts_iff]
  generalize A.at k = a at *
  generalize B.at k = b at *
  generalize C.at k = c at *
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact .inr h1
  right
  cases a with
  | none => cases b with
    | none => exact h2
    | some b => cases b <;> simp [tightO] at h1 <;> cases c with
      | none => rfl
      | some c => cases c <;> simp_all [tightO, tight]
  | some a =>
    cases c with
    | none => cases b with
      | none => exact h1
      | some b => cases a <;> cases b <;> simp_all [tightO, tight]
    | some c =>
      have hkind := hkind a c rfl rfl
      cases b with
      | none => cases a <;> simp [tightO] at h1 <;> cases c <;> simp_all [tightO, Val.kind]
      | some b =>
        cases a <;> cases b <;> simp [tightO, tight] at h1 <;> cases c <;>
          simp_all [tightO, tight] <;> first
            | exact fun x hx => h1 _ (h2 _ hx)
            | exact ht _ _ _ h1 h2
            | omega

/-! ## Part B: what a count of zero, or the marks themselves, let through -/

/-- A commit, as far as these examples need it: what the manifest shows and what it does not. -/
structure Commit where
  /-- the assumption about the world, as a predicate, and its stated reason -/
  assumption : Bool → Bool
  reason : Nat
  /-- a catalog entry the product added: effect kinds -/
  catalog : List Nat
  /-- a law whose text is "the output is `helper(x)`" -/
  helper : Nat → Nat
  /-- the generator of a sampler -/
  gen : Nat → Nat
  /-- the minimum owed and the evidence shown for one law -/
  owed : Ev Asms
  shownEv : Ev Asms

/-- The manifest of 7.1 for such a commit: presence and reason of each relaxation, the hash of the law's
own text (the constant 7), the minimum, both pinned engines. Nothing else of it is an entry. -/
def manifestOf (c : Commit) : Manifest :=
  [(0, .relaxation c.reason), (1, .relaxation 100), (2, .statement 7), (3, .minimum c.owed),
   (4, .pin 1), (5, .pin 2), (6, .subject)]

def base : Commit :=
  ⟨fun _ => true, 1, [0], id, id, .held (.sampled 1000 0) [1], .held .all [1]⟩

/-- **Countermodel 1a**: the body of a present assumption becomes `false` (no world is left). Count 0. -/
theorem assumption_body_weakened :
    count pi (manifestOf base) (manifestOf { base with assumption := fun _ => false }) = 0 := by decide

/-- and with another reason, δ even says `tighter`, in both directions -/
theorem changed_reason_is_tighter : delta pi (some (.relaxation 1)) (some (.relaxation 2)) = .tighter ∧
    delta pi (some (.relaxation 2)) (some (.relaxation 1)) = .tighter := by decide

/-- **Countermodel 1b**: a product's catalog entry loses its effect set. Count 0. -/
theorem catalog_entry_emptied :
    count pi (manifestOf base) (manifestOf { base with catalog := [] }) = 0 := by decide

/-- **Countermodel 2**: a helper called by the law changes, so the law means something else. Count 0. -/
theorem helper_drift : let c := { base with helper := fun _ => 0 }
    count pi (manifestOf base) (manifestOf c) = 0 ∧ base.helper 1 ≠ c.helper 1 := by decide

/-- **Countermodel 3**: the generator is replaced by one that always gives 0. Count 0. -/
theorem generator_lobotomy : let c := { base with gen := fun _ => 0 }
    count pi (manifestOf base) (manifestOf c) = 0 ∧ base.gen 1 ≠ c.gen 1 := by decide

/-- **Countermodel 4**: a new law's statement entry is incomparable, since no rule reads its absence. The
worked example of 7.5, whose table says `tighter` and whose count is 2, has count 3. -/
theorem worked_example_counts_three :
    let b : Manifest := [(0, .statement 1), (9, .gate 1)]
    let c : Manifest := [(0, .statement 2), (1, .relaxation 1), (2, .subject), (3, .statement 3), (9, .gate 1)]
    delta pi (b.at 3) (c.at 3) = .incomparable ∧ count pi b c = 3 := by decide

/-- **Countermodel 5**: the base's tool may be unable to read the candidate (a newer toolchain). The
comparison of 7.4 is then a partial function, and a gate that needs its number can say neither zero nor
anything else. -/
theorem base_tool_may_not_read : ∃ (read : Nat → Nat → Option Manifest) (tool tree : Nat) (B : Manifest),
    (read tree tree).isSome ∧ ((read tool tree).map (count pi B)) = none :=
  ⟨fun tool tree => if tool < tree then none else some [], 0, 1, [], by decide, by decide⟩

/-- **Countermodel 6 (assumptions change at count zero)**: the minimum stays, both engines stay pinned,
and the claim is now shown by the other engine, under assumptions the base did not use. R1 says "it used
no assumption that the base did not have". -/
theorem assumptions_change_at_zero :
    let b := { base with owed := .held .all [1] }
    let c := { b with shownEv := .held .all [2] }
    count pi (manifestOf b) (manifestOf c) = 0 ∧ pi c.owed c.shownEv = true ∧ pi b.owed b.shownEv = true ∧
      ¬ [2] ⊆ [1] := by decide

/-- **Countermodel 7 (the strength shown falls at count zero)**: the base's law was shown for all inputs,
the candidate's by a thousand samples, which is the minimum. R1's gloss "shown at least as strongly" and
R2's "no promise's strength falls" speak of evidence; only the minimum is an entry. -/
theorem shown_strength_falls_at_zero :
    let c := { base with shownEv := .held (.sampled 1000 0) [1] }
    count pi (manifestOf base) (manifestOf c) = 0 ∧ pi c.owed c.shownEv = true ∧
      pi c.shownEv base.shownEv = true ∧ pi base.shownEv c.shownEv = false := by decide

/-- **The marks overlap** whenever two different minimums are equivalent in the policy's order, for
example when the proof route also trusts what the verifier trusts: then `proved` may be lowered to
`verified` and δ says `tighter`. -/
theorem lowering_reads_as_tighter :
    delta (piLe (fun _ => 3) [1] [1, 2]) (some (.minimum (.held .all [1, 2]))) (some (.minimum (.held .all [1])))
      = .tighter ∧
    delta (piLe (fun _ => 3) [1] [1, 2]) (some (.minimum (.held .all [1]))) (some (.minimum (.held .all [1, 2])))
      = .tighter := by decide

/-! ## Part C: the ratchet of 3.0 -/

open Spec3.Judge (Min FSet Base)

/-! ### Entries -/

/-- What kind of thing an entry is about. It is part of the key, so entries of two kinds are never compared. -/
inductive Kind where
  /-- of a claim: what it promises -/
  | promise
  /-- of a kind of claim at a tier: the default minimum -/
  | floor
  /-- of a strength: the bases it admits -/
  | admits
  /-- of a claim: the tasks that its jobs come from -/
  | tasks
  /-- of a claim: what was shown when the commit was qualified -/
  | shown
  /-- of a tier: its budget in seconds -/
  | seconds
  /-- of tauten, the toolchain, an engine, an image -/
  | pin
  /-- of a job of the build server -/
  | gate
  /-- of a sentence of the charter -/
  | objective
  /-- of everything else -/
  | rest
  /-- of a crate: the effects it may have -/
  | budget
  /-- of a subject: one way in which less is owed for it -/
  | relaxation
deriving DecidableEq, Repr

structure Key where
  kind : Kind
  subject : Nat
deriving DecidableEq

/-- What is owed for one claim. Each of the first three is the hash of a cone: a text with everything it refers to. -/
structure Promise where
  /-- the statement with its helpers, constants, observation and models -/
  meaning : Nat
  /-- the types of its inputs, with their invariants -/
  domain : Nat
  /-- what makes inputs for a sampler -/
  generator : Nat
  /-- the minimum at qualification -/
  min : Min
  /-- how large the explored world has to be: names, commands, steps -/
  bounds : Nat × Nat × Nat
deriving DecidableEq

/-- **How many points a floor asks for.** Which points they are is a matter of each claim: its own stream of draws, and its own
bounds. So a floor cannot hold them. -/
inductive Amount where
  /-- the first draws of the claim's stream: one, and this many more -/
  | draws (more : Nat)
  /-- one of the bounds that the claim states: 0 the required shape or the smoke set, 1 the bound, 2 the full one -/
  | bound (k : Nat)
  | all
deriving DecidableEq

/-- The default minimum of a kind of claim at a tier, before any claim is known. What a claim may assume is a matter of the
claim as well. -/
inductive Floor where
  | waived
  | structural
  | need (amount : Amount) (admits : FSet)
deriving DecidableEq

def Amount.noMore : Amount → Amount → Bool
  | .draws n, .draws m => decide (n ≤ m)
  | .bound i, .bound j => decide (i ≤ j)
  | _, .all => true
  | _, _ => false

def Floor.noMore : Floor → Floor → Bool
  | .waived, _ => true
  | _, .waived => false
  | .structural, _ => true
  | _, .structural => false
  | .need a b, .need a' b' => a.noMore a' && b'.sub b

/-- What a claim brings to its floor: its stream, its bounds, each within the next, and what it may assume. -/
structure Own where
  draw : Nat → Nat
  bound : Nat → Judge.Cov
  rises : ∀ i j, i ≤ j → Judge.covLe (bound i) (bound j) = true
  allows : FSet

def Amount.cover (o : Own) : Amount → Judge.Cov
  | .draws more => Judge.sampled o.draw more
  | .bound k => o.bound k
  | .all => .all

/-- **The minimum that a floor asks of one claim.** -/
def Floor.at (o : Own) : Floor → Min
  | .waived => .waived
  | .structural => .structural
  | .need a b => .need (a.cover o) b o.allows

/-- None of the records is at least as strong as another. -/
def Apart (records : List Judge.Ev) : Prop :=
  records.Pairwise fun a b => Judge.evLe a b = false ∧ Judge.evLe b a = false

/-- What was shown for a claim: the strongest records, whole, each with its points, its base and its assumptions. -/
structure Shown where
  records : List Judge.Ev
  apart : Apart records
deriving DecidableEq

inductive Entry where
  | promise (p : Promise)
  | floor (f : Floor)
  | admits (bases : FSet)
  | tasks (names : FSet)
  | shown (s : Shown)
  | seconds (n : Nat)
  /-- a hash that is only compared for equality: a pin, a gate, an objective, the rest -/
  | fixed (hash : Nat)
  /-- the effects that a crate may have; a crate that may have none has no entry -/
  | budget (effects : FSet) (some : effects.items ≠ [])
  /-- the hash of the content of a relaxation: the predicate of an assumption, the effects of a catalog entry -/
  | relaxation (content : Nat)
deriving DecidableEq

/-- Its presence makes something easier. -/
def Entry.relaxes : Entry → Bool
  | .budget _ _ | .relaxation _ => true
  | _ => false

/-- The value `c` of the candidate is at least as tight as the value `b` of the base. -/
def AtLeast : (c b : Entry) → Prop
  | .promise c, .promise b => c.meaning = b.meaning ∧ c.domain = b.domain ∧ c.generator = b.generator ∧
      b.min.le c.min = true ∧ b.bounds.1 ≤ c.bounds.1 ∧ b.bounds.2.1 ≤ c.bounds.2.1 ∧ b.bounds.2.2 ≤ c.bounds.2.2
  | .floor c, .floor b => b.noMore c = true
  | .admits c, .admits b => c.sub b = true
  | .tasks c, .tasks b => b.sub c = true
  | .shown c, .shown b => ∀ e ∈ b.records, ∃ e' ∈ c.records, Judge.evLe e e' = true
  | .seconds c, .seconds b => c ≤ b
  | .fixed c, .fixed b => c = b
  | .budget c _, .budget b _ => c.sub b = true
  | .relaxation c, .relaxation b => c = b
  | _, _ => False

/-- The same with entries that may be absent. What relaxes is tighter when it is absent, and everything else is
tighter when it is present. -/
def Tight : (c b : Option Entry) → Prop
  | some c, some b => AtLeast c b
  | none, some b => b.relaxes = true
  | some c, none => c.relaxes = false
  | none, none => True

instance (c b) : Decidable (AtLeast c b) := by unfold AtLeast; split <;> infer_instance
instance (c b) : Decidable (Tight c b) := by unfold Tight; split <;> infer_instance

/-! ### Marks -/

/-- The mark of a key, from the entry of the base and the entry of the candidate. -/
def mark (b c : Option Entry) : Mark :=
  match decide (Tight c b), decide (Tight b c) with
  | true, true => .same
  | true, false => .tighter
  | false, true => .looser
  | false, false => .incomparable

/-- What a mark function has to be. -/
def MarkSpec (f : Option Entry → Option Entry → Mark) : Prop := ∀ b c,
  (f b c = .same ↔ Tight c b ∧ Tight b c) ∧ (f b c = .tighter ↔ Tight c b ∧ ¬ Tight b c) ∧
  (f b c = .looser ↔ ¬ Tight c b ∧ Tight b c) ∧ (f b c = .incomparable ↔ ¬ Tight c b ∧ ¬ Tight b c)

/-- **The marks are exactly these four cases.** -/
theorem mark_spec : MarkSpec mark := by
  intro b c
  by_cases h1 : Tight c b <;> by_cases h2 : Tight b c <;> simp [mark, h1, h2]

/-- **And one function gives them.** -/
theorem markSpec_unique {f g} (h : MarkSpec f) (h' : MarkSpec g) : f = g := by
  funext b c
  have h := h b c
  have h' := h' b c
  by_cases h1 : Tight c b <;> by_cases h2 : Tight b c <;> simp_all

theorem amount_refl (a : Amount) : a.noMore a = true := by cases a <;> simp [Amount.noMore]
theorem amount_trans {a b c : Amount} (h : a.noMore b = true) (h' : b.noMore c = true) : a.noMore c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [Amount.noMore] <;> omega
theorem amount_antisymm {a b : Amount} (h : a.noMore b = true) (h' : b.noMore a = true) : a = b := by
  cases a <;> cases b <;> simp_all [Amount.noMore] <;> omega

theorem floorLe_refl (f : Floor) : f.noMore f = true := by
  cases f <;> simp [Floor.noMore, amount_refl, Judge.FSet.sub_refl]
theorem floorLe_trans {a b c : Floor} (h : a.noMore b = true) (h' : b.noMore c = true) : a.noMore c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [Floor.noMore]
  exact ⟨amount_trans h.1 h'.1, Judge.FSet.sub_trans h'.2 h.2⟩
theorem floorLe_antisymm {a b : Floor} (h : a.noMore b = true) (h' : b.noMore a = true) : a = b := by
  cases a <;> cases b <;> simp_all [Floor.noMore]
  exact ⟨amount_antisymm h.1 h'.1, Judge.FSet.sub_antisymm h'.2 h.2⟩

/-- **A floor that is no lower asks no less of any claim**, whatever its stream and its bounds are. So a tool may compare two
floors by their numbers. -/
theorem floor_asks_no_less {f f' : Floor} (h : f.noMore f' = true) (o : Own) : (f.at o).le (f'.at o) = true := by
  have cover : ∀ {a a' : Amount}, a.noMore a' = true → Judge.covLe (a.cover o) (a'.cover o) = true := by
    intro a a' h
    cases a <;> cases a' <;> simp only [Amount.noMore, decide_eq_true_eq, Bool.false_eq_true] at h
    · exact Judge.sampled_more h
    · rfl
    · exact o.rises _ _ h
    · rfl
    · rfl
  cases f <;> cases f' <;> simp_all [Floor.noMore, Floor.at, Min.le, Judge.FSet.sub_refl]

theorem atLeast_refl (e : Entry) : AtLeast e e := by
  cases e <;> simp [AtLeast, Judge.minLe_refl, floorLe_refl, Judge.FSet.sub_refl]
  exact fun e he => ⟨e, he, Judge.evLe_refl e⟩

theorem tight_refl (e : Option Entry) : Tight e e := by
  cases e
  · trivial
  · exact atLeast_refl _

/-- **Every absence has a mark**, for an entry of any kind: a new relaxation or budget is looser and one that is gone is
tighter; for everything else it is the other way round. -/
theorem delta_total (e : Entry) :
    mark none (some e) = (if e.relaxes then .looser else .tighter) ∧
    mark (some e) none = (if e.relaxes then .tighter else .looser) ∧
    mark (some e) (some e) = .same ∧ mark none none = .same := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · cases h : e.relaxes <;> simp [mark, Tight, h]
  · cases h : e.relaxes <;> simp [mark, Tight, h]
  · simp [mark, tight_refl]

theorem atLeast_trans {a b c : Entry} (h : AtLeast c b) (h' : AtLeast b a) : AtLeast c a := by
  cases a <;> cases b <;> simp only [AtLeast] at h' <;> cases c <;> simp only [AtLeast] at h ⊢
  case promise =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h'
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, Judge.minLe_trans g4 h4, Nat.le_trans g5 h5, Nat.le_trans g6 h6,
      Nat.le_trans g7 h7⟩
  case floor => exact floorLe_trans h' h
  case admits => exact Judge.FSet.sub_trans h h'
  case tasks => exact Judge.FSet.sub_trans h' h
  case shown =>
    intro e he
    obtain ⟨e', he', l⟩ := h' e he
    obtain ⟨e'', he'', l'⟩ := h e' he'
    exact ⟨e'', he'', Judge.evLe_trans l l'⟩
  case seconds => exact Nat.le_trans h h'
  case fixed => exact h.trans h'
  case budget => exact Judge.FSet.sub_trans h h'
  case relaxation => exact h.trans h'

/-- Two entries that say the same: they are equal, or they have the same records in another order. -/
def Same : Option Entry → Option Entry → Prop
  | some (.shown s), some (.shown t) => ∀ e, e ∈ s.records ↔ e ∈ t.records
  | b, c => b = c

theorem apart_eq {s : List Judge.Ev} (h : Apart s) {a b} (ha : a ∈ s) (hb : b ∈ s) (l : Judge.evLe a b = true) :
    a = b := by
  induction s with
  | nil => cases ha
  | cons x s ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact ha.trans hb.symm
    · rw [ha, (hx b hb).1] at l; cases l
    · rw [hb, (hx a ha).2] at l; cases l
    · exact ih hs ha hb

/-- **The order is partial**: two entries that are each at least as tight as the other say the same. So `same` hides no
change, and no change is both tighter and looser. -/
theorem tight_antisymm {b c : Option Entry} (h : Tight c b) (h' : Tight b c) : Same b c := by
  have half : ∀ {s t : Shown}, AtLeast (.shown t) (.shown s) → AtLeast (.shown s) (.shown t) →
      ∀ e, e ∈ s.records → e ∈ t.records := by
    intro s t h h' e he
    obtain ⟨e', he', l⟩ := h e he
    obtain ⟨e'', he'', l'⟩ := h' e' he'
    cases apart_eq s.apart he he'' (Judge.evLe_trans l l')
    cases Judge.evLe_antisymm l l'
    exact he'
  cases b with
  | none => cases c with
    | none => rfl
    | some c => simp only [Tight] at h h'; rw [h] at h'; cases h'
  | some b => cases c with
    | none => simp only [Tight] at h h'; rw [h] at h'; cases h'
    | some c =>
      simp only [Tight] at h h'
      cases b <;> cases c <;> simp only [AtLeast] at h h'
      case promise.promise b c =>
        obtain ⟨m, d, g, n, x, y, z⟩ := b
        obtain ⟨m', d', g', n', x', y', z'⟩ := c
        simp only at h h'
        obtain ⟨rfl, rfl, rfl, h4, h5, h6, h7⟩ := h
        obtain ⟨_, _, _, g4, g5, g6, g7⟩ := h'
        cases Judge.minLe_antisymm h4 g4
        cases Nat.le_antisymm h5 g5; cases Nat.le_antisymm h6 g6; cases Nat.le_antisymm h7 g7
        rfl
      case floor.floor => cases floorLe_antisymm h h'; rfl
      case admits.admits => cases Judge.FSet.sub_antisymm h h'; rfl
      case tasks.tasks => cases Judge.FSet.sub_antisymm h h'; rfl
      case shown.shown s t => exact fun e => ⟨half h h' e, half h' h e⟩
      case seconds.seconds => cases Nat.le_antisymm h h'; rfl
      case fixed.fixed => cases h; rfl
      case budget.budget => cases Judge.FSet.sub_antisymm h h'; rfl
      case relaxation.relaxation => cases h; rfl

/-! ### What was shown -/

/-- Puts a record into a set of strongest records. -/
def strongest : List Judge.Ev → List Judge.Ev
  | [] => []
  | e :: l =>
    let s := strongest l
    if s.any (Judge.evLe e ·) then s else e :: s.filter fun x => !Judge.evLe x e

theorem strongest_apart (l : List Judge.Ev) : Apart (strongest l) := by
  induction l with
  | nil => exact .nil
  | cons e l ih =>
    simp only [strongest]
    split
    · exact ih
    · rename_i h
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.Pairwise.sublist List.filter_sublist ih⟩
      obtain ⟨hx, hn⟩ := List.mem_filter.1 hx
      refine ⟨?_, by simpa using hn⟩
      cases hl : Judge.evLe e x
      · rfl
      · exact absurd (List.any_eq_true.2 ⟨x, hx, hl⟩) h

def Shown.of (l : List Judge.Ev) : Shown := ⟨strongest l, strongest_apart l⟩

/-- **Nothing that was shown is lost in the entry**: it has only records that there were, and for each of those one that
is at least as strong. -/
theorem shown_of (l : List Judge.Ev) : (∀ e ∈ (Shown.of l).records, e ∈ l) ∧
    ∀ e ∈ l, ∃ e' ∈ (Shown.of l).records, Judge.evLe e e' = true := by
  show (∀ e ∈ strongest l, e ∈ l) ∧ ∀ e ∈ l, ∃ e' ∈ strongest l, Judge.evLe e e' = true
  induction l with
  | nil => simp [strongest]
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [strongest]
    split
    · rename_i h
      obtain ⟨y, hy, l'⟩ := List.any_eq_true.1 h
      refine ⟨fun e he => List.mem_cons_of_mem _ (ih1 e he), fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨y, hy, l'⟩
      · exact ih2 e he
    · refine ⟨fun e he => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih1 e (List.mem_filter.1 he).1)
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨e, List.mem_cons_self .., Judge.evLe_refl e⟩
        · obtain ⟨y, hy, l'⟩ := ih2 e he
          cases hxy : Judge.evLe y x
          · exact ⟨y, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hy, by simp [hxy]⟩), l'⟩
          · exact ⟨x, List.mem_cons_self .., Judge.evLe_trans l' hxy⟩

/-- **A record that lasts**: no fresh draw and no replay. Only these are what was shown, for a fresh draw is another one in the
next run. -/
structure Lasting where
  record : Judge.Record
  lasts : record.job.task.purpose = .evidence

/-- The records of a run that last. -/
def lasting (R : List Judge.Record) : List Lasting := R.filterMap fun r =>
  if h : r.job.task.purpose = .evidence then some ⟨r, h⟩ else none

/-- **What a run showed for a claim.** It takes records that last, and no others. -/
def Shown.ofRun (c : Judge.Claim) (R : List Lasting) : Shown :=
  .of ((R.filter fun r => decide (r.record.job.claim = c)).map (·.record.ev))

/-- **A fresh draw is never in what was shown.** What was shown for a claim is the evidence of records for it that a job with
the purpose of evidence has. -/
theorem shown_lasts {c : Judge.Claim} {R : List Judge.Record} {e : Judge.Ev}
    (h : e ∈ (Shown.ofRun c (lasting R)).records) :
    ∃ r ∈ R, r.job.claim = c ∧ r.job.task.purpose = .evidence ∧ r.ev = e := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ((shown_of _).1 e h)
  obtain ⟨hl, hc⟩ := List.mem_filter.1 hl
  obtain ⟨r, hr, h⟩ := List.mem_filterMap.1 hl
  split at h <;> cases h
  exact ⟨r, hr, by simpa using hc, by assumption, rfl⟩

/-- **Countermodel: a fresh draw in what was shown.** One commit is qualified twice. Each run draws the stated points and one of
its own. With the fresh draw in the entry, what the first run showed is not there in the second, and the count is not 0 for a
commit that is the same. -/
theorem fresh_in_shown : let run (own : Nat) : List Judge.Record :=
      [⟨⟨1, ⟨100, 0, 0, .evidence⟩⟩, .held (.of [1, 2] (by simp)) Base.sampler (.of [])⟩,
        ⟨⟨1, ⟨100, own, 0, .fresh⟩⟩, .held (.of [own] (by simp)) Base.sampler (.of [])⟩]
    let all (R : List Judge.Record) : Shown := .of (R.map (·.ev))
    mark (some (.shown (all (run 8)))) (some (.shown (all (run 9)))) = .incomparable ∧
      mark (some (.shown (.ofRun 1 (lasting (run 8))))) (some (.shown (.ofRun 1 (lasting (run 9))))) = .same := by decide

/-! ### Manifests and the count -/

/-- A manifest: a finite map from keys to entries. -/
abbrev Man := List (Key × Entry)
def Man.at (M : Man) (k : Key) : Option Entry := (M.find? fun e => e.1 == k).map (·.2)

def keysOf (B C : Man) : List Key := (B.map (·.1) ++ C.map (·.1)).eraseDups

/-- The keys that a reader has to look at, over the keys of both manifests. -/
def countedWith (f : Option Entry → Option Entry → Mark) (B C : Man) : List Key :=
  (keysOf B C).filter fun k => (f (B.at k) (C.at k)).counts

/-- **The count.** -/
def counted (B C : Man) : Nat := (countedWith mark B C).length

theorem man_none {M : Man} {k} (h : k ∉ M.map (·.1)) : M.at k = none := by
  unfold Man.at
  rw [List.find?_eq_none.2]
  · rfl
  · intro e he hk; exact h (List.mem_map.2 ⟨e, he, by simpa using hk⟩)

theorem man_cons {M : Man} {k k' : Key} {e : Entry} :
    Man.at ((k', e) :: M) k = if k' = k then some e else M.at k := by
  unfold Man.at
  rw [List.find?_cons]
  by_cases h : k' = k
  · simp [h]
  · rw [ite_eq_right h, beq_false_of_ne h]

theorem mem_countedWith {f} (hf : f none none = .same) {B C : Man} {k} :
    k ∈ countedWith f B C ↔ (f (B.at k) (C.at k)).counts = true := by
  simp only [countedWith, List.mem_filter, and_iff_right_iff_imp]
  intro h
  by_cases hk : k ∈ keysOf B C
  · exact hk
  · have : k ∉ B.map (·.1) ∧ k ∉ C.map (·.1) := by
      simpa [keysOf, List.mem_eraseDups, not_or] using hk
    rw [man_none this.1, man_none this.2, hf] at h; cases h

/-- What a count has to be: the length of any list that has each key marked looser or incomparable once, and no other. -/
def CountSpec (f : Man → Man → Nat) : Prop := ∀ B C (L : List Key), L.Nodup →
  (∀ k, k ∈ L ↔ mark (B.at k) (C.at k) = .looser ∨ mark (B.at k) (C.at k) = .incomparable) → f B C = L.length

theorem counts_iff {m : Mark} : m.counts = true ↔ m = .looser ∨ m = .incomparable := by cases m <;> simp [Mark.counts]

theorem nodup_eraseDups (l : List Key) : l.eraseDups.Nodup := by
  have : ∀ n, ∀ l : List Key, l.length ≤ n → l.eraseDups.Nodup := by
    intro n
    induction n with
    | zero => intro l h; cases l <;> simp_all
    | succ n ih =>
      intro l h
      cases l with
      | nil => simp
      | cons a l =>
        rw [List.eraseDups_cons]
        refine List.nodup_cons.2 ⟨by simp [List.mem_eraseDups], ih _ ?_⟩
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)
  exact this _ l (Nat.le_refl _)

theorem counted_nodup (f) (B C : Man) : (countedWith f B C).Nodup :=
  List.Nodup.sublist List.filter_sublist (nodup_eraseDups _)

/-- **The count is exact.** -/
theorem count_spec : CountSpec counted := by
  intro B C L hL h
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (counted_nodup mark B C) hL).2 fun k => ?_)
  rw [mem_countedWith rfl, h, counts_iff]

/-- **And one function gives it.** -/
theorem countSpec_unique {f g} (h : CountSpec f) (h' : CountSpec g) : f = g := by
  funext B C
  have hk := fun k => (mem_countedWith (f := mark) rfl (B := B) (C := C) (k := k)).trans counts_iff
  rw [h B C _ (counted_nodup mark B C) hk, h' B C _ (counted_nodup mark B C) hk]

theorem not_counts {b c} : (mark b c).counts = false ↔ Tight c b := by
  by_cases h1 : Tight c b <;> by_cases h2 : Tight b c <;> simp [mark, h1, h2, Mark.counts]

/-- **The count is 0 exactly when every entry is at least as tight.** -/
theorem counted_zero_iff {B C : Man} : counted B C = 0 ↔ ∀ k, Tight (C.at k) (B.at k) := by
  rw [counted, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  refine forall_congr' fun k => ?_
  rw [mem_countedWith rfl, ← not_counts]; simp

theorem counted_pos {B C : Man} {k} (h : ¬ Tight (C.at k) (B.at k)) : 0 < counted B C :=
  Nat.pos_of_ne_zero fun h0 => h (counted_zero_iff.1 h0 k)

/-- **Without a base the count is the number of relaxations**, budgets among them. -/
theorem empty_base (C : Man) : counted [] C =
    ((C.map (·.1)).eraseDups.filter fun k => (C.at k).any Entry.relaxes).length := by
  unfold counted countedWith keysOf
  congr 2; funext k
  show (mark none (C.at k)).counts = _
  cases C.at k with
  | none => rfl
  | some e => rw [(delta_total e).1]; cases h : e.relaxes <;> simp [Mark.counts, h]

/-! ### What a count of zero means -/

/-- What can be compared before qualification: everything but what was shown. -/
def policy (M : Man) : Man := M.filter fun e => e.1.kind != .shown

theorem policy_at {M : Man} {k : Key} (h : k.kind ≠ .shown) : (policy M).at k = M.at k := by
  unfold policy Man.at
  rw [List.find?_filter]
  congr 1
  refine congrArg (fun p => List.find? p M) (funext fun e => ?_)
  by_cases he : e.1 = k
  · subst he; simp [h]
  · simp [he]

theorem policy_zero {B C : Man} (h : counted B C = 0) : counted (policy B) (policy C) = 0 := by
  rw [counted_zero_iff] at h ⊢
  intro k
  by_cases hk : k.kind = .shown
  · have none : ∀ M : Man, (policy M).at k = none := fun M => man_none (by
      intro hm; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      have := (List.mem_filter.1 he).2
      simp [hk] at this)
    rw [none, none]; trivial
  · rw [policy_at hk, policy_at hk]; exact h k

/-- **R1a. Every promise of the base is kept, and satisfied as the tier asks.** The count of the policies is 0 and the candidate is
green at a tier. Then each promise of the base is there, at least as tight, and it is satisfied at the minimum that this tier owes
for it. At a tier that owes the whole minimum of the candidate's promise, such as qualification, it is satisfied at the minimum of
the base. -/
theorem r1a {B C : Man} (zero : counted (policy B) (policy C) = 0) {m : Judge.Tiers.Tier → Nat → Min} {claims : List Nat}
    {t : Judge.Tiers.Tier} {J R X} (stated : ∀ c p, C.at ⟨.promise, c⟩ = some (.promise p) → c ∈ claims)
    (green : Judge.judge (Judge.Tiers.owedAt m claims t) J R X = .green) {c : Nat} {p : Promise}
    (was : B.at ⟨.promise, c⟩ = some (.promise p)) :
    ∃ p', C.at ⟨.promise, c⟩ = some (.promise p') ∧ AtLeast (.promise p') (.promise p) ∧ Judge.Sat R c (m t c) ∧
      (m t c = p'.min → Judge.Sat R c p.min) := by
  have ht := counted_zero_iff.1 zero ⟨.promise, c⟩
  rw [policy_at (by simp), policy_at (by simp), was] at ht
  cases hc : C.at ⟨.promise, c⟩ with
  | none => rw [hc] at ht; cases ht
  | some e =>
    rw [hc] at ht
    cases e <;> simp only [Tight] at ht <;> try exact ht.elim
    rename_i p'
    have hs := ((Judge.judge_spec _ _ _ _).1 green).allSatisfied c (m t c) (Judge.Tiers.mem_owedAt.2 ⟨stated c p' hc, rfl⟩)
    exact ⟨p', rfl, ht, hs, fun full => Judge.sat_lower ht.2.2.2.1 (full ▸ hs)⟩

/-- **Countermodel: R1a without the tier.** A claim about every accepted answer needs a result for all answers at qualification,
and only its law before. The candidate is the base. It is green before a merge, and not satisfied at the stored minimum. -/
theorem r1a_at_an_earlier_tier :
    let full : Min := .need .all Judge.Strength.explored.admits (.of [])
    let M : Man := [(⟨.promise, 1⟩, .promise ⟨1, 1, 1, full, (0, 0, 0)⟩)]
    let m (t : Judge.Tiers.Tier) (_ : Nat) : Min := if t = .d then full else .structural
    counted M M = 0 ∧ Judge.judge (Judge.Tiers.owedAt m [1] .c) [] [] [] = .green ∧ Judge.sat [] (1, full) = false ∧
      Judge.judge (Judge.Tiers.owedAt m [1] .d) [] [] [] = .red := by decide

/-- **R1a, the policy.** With a count of 0 no strength admits a further base, no default minimum is lower, no task is
gone, no tier may take longer, no relaxation is new or has other content, no crate may have a further effect, and
nothing that is compared by its hash has changed. -/
theorem r1a_policy {B C : Man} (zero : counted (policy B) (policy C) = 0) {k : Key} (hk : k.kind ≠ .shown) :
    (∀ s, B.at k = some (.admits s) → ∃ s', C.at k = some (.admits s') ∧ s'.sub s = true) ∧
    (∀ f, B.at k = some (.floor f) → ∃ f', C.at k = some (.floor f') ∧ f.noMore f' = true) ∧
    (∀ s, B.at k = some (.tasks s) → ∃ s', C.at k = some (.tasks s') ∧ s.sub s' = true) ∧
    (∀ n, B.at k = some (.seconds n) → ∃ n', C.at k = some (.seconds n') ∧ n' ≤ n) ∧
    (∀ h, B.at k = some (.fixed h) → C.at k = some (.fixed h)) ∧
    (∀ h, C.at k = some (.relaxation h) → B.at k = some (.relaxation h)) ∧
    (∀ s h, C.at k = some (.budget s h) → ∃ s' h', B.at k = some (.budget s' h') ∧ s.sub s' = true) := by
  have ht := counted_zero_iff.1 zero k
  rw [policy_at hk, policy_at hk] at ht
  generalize B.at k = b at ht
  generalize C.at k = c at ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_6 =>
    rintro h rfl
    cases b with
    | none => cases ht
    | some b => cases b <;> simp_all [Tight, AtLeast]
  case refine_7 =>
    rintro s h rfl
    cases b with
    | none => cases ht
    | some b => cases b <;> simp_all [Tight, AtLeast]
  all_goals
    rintro x rfl
    cases c with
    | none => cases ht
    | some c => cases c <;> simp_all [Tight, AtLeast]

/-- **R1b. What was shown does not fall.** With a count of 0 over everything, each record shown for the base has one of
the candidate's run that is at least as strong: it covers every point, by the same base, under no further assumption.
`run` is what ties the entry to the run: its records are records of the run about the claim. -/
theorem r1b_shown {B C : Man} (zero : counted B C = 0) {R : List Judge.Record}
    (run : ∀ c s, C.at ⟨.shown, c⟩ = some (.shown s) → ∀ e ∈ s.records, ∃ r ∈ R, r.job.claim = c ∧ r.ev = e)
    {c : Nat} {s : Shown} (was : B.at ⟨.shown, c⟩ = some (.shown s)) :
    ∀ e ∈ s.records, ∃ r ∈ R, r.job.claim = c ∧ Judge.evLe e r.ev = true := by
  intro e he
  have ht := counted_zero_iff.1 zero ⟨.shown, c⟩
  rw [was] at ht
  cases hc : C.at ⟨.shown, c⟩ with
  | none => rw [hc] at ht; cases ht
  | some x =>
    rw [hc] at ht
    cases x <;> simp only [Tight] at ht <;> try exact ht.elim
    rename_i t
    obtain ⟨e', he', l⟩ := ht e he
    obtain ⟨r, hr, h1, h2⟩ := run c t hc e' he'
    exact ⟨r, hr, h1, h2 ▸ l⟩

/-- **The manifest of a candidate once its engines have ended**: what its tree says, and for each claim what the lasting records of
this run show. -/
def afterTheRun (M : Man) (claims : List Nat) (R : List Judge.Record) : Man :=
  policy M ++ claims.map fun c => (⟨.shown, c⟩, .shown (.ofRun c (lasting R)))

/-- **The count after the engines sees what they showed.** With a count of 0 each record shown for the base has one of this run that
is at least as strong, made to show it and not by a fresh draw or a replay. Nothing is supposed about where the entries come from. -/
theorem compared_after_the_engines {B M : Man} {claims : List Nat} {R : List Judge.Record}
    (zero : counted B (afterTheRun M claims R) = 0) {c : Nat} {s : Shown} (was : B.at ⟨.shown, c⟩ = some (.shown s)) :
    ∀ e ∈ s.records, ∃ r ∈ R, r.job.claim = c ∧ r.job.task.purpose = .evidence ∧ Judge.evLe e r.ev = true := by
  intro e he
  have ht := counted_zero_iff.1 zero ⟨.shown, c⟩
  rw [was] at ht
  cases hc : (afterTheRun M claims R).at ⟨.shown, c⟩ with
  | none => rw [hc] at ht; cases ht
  | some x =>
    rw [hc] at ht
    have hx : x = .shown (.ofRun c (lasting R)) := by
      unfold Man.at at hc
      obtain ⟨⟨k, y⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hc
      have hk := List.find?_some hf
      have hm := List.mem_of_find?_eq_some hf
      simp only [beq_iff_eq] at hk
      subst hk
      rcases List.mem_append.1 hm with hm | hm
      · have := (List.mem_filter.1 hm).2; simp at this
      · obtain ⟨c', _, h⟩ := List.mem_map.1 hm
        cases h; rfl
    subst hx
    obtain ⟨e', he', l⟩ := ht e he
    obtain ⟨r, hr, h1, h2, rfl⟩ := shown_lasts he'
    exact ⟨r, hr, h1, h2, l⟩

/-- **Countermodel: the comparison before the engines.** The base was verified under no assumption. The candidate has the same
policy, and its run verifies the claim under the assumption 1, which the policy allows. Compared before its engines its count is
0, and after them it is 1. -/
theorem compared_before_the_engines :
    let job : Judge.Job := ⟨1, ⟨100, 0, 0, .evidence⟩⟩
    let shows (assumes : FSet) : List Judge.Record := [⟨job, .held .all Base.verifier assumes⟩]
    let min : Min := .need .all Judge.Strength.verified.admits (.of [1])
    let M : Man := [(⟨.promise, 1⟩, .promise ⟨1, 1, 1, min, (0, 0, 0)⟩)]
    let base := afterTheRun M [1] (shows (.of []))
    let now := afterTheRun M [1] (shows (.of [1]))
    Judge.judge [(1, min)] [job] (shows (.of [1])) [] = .green ∧ counted (policy base) (policy now) = 0 ∧ counted base now = 1 := by
  decide

/-- The kind that the key of an entry has to name. -/
def Entry.Fits : Entry → Kind → Prop
  | .promise _, k => k = .promise
  | .floor _, k => k = .floor
  | .admits _, k => k = .admits
  | .tasks _, k => k = .tasks
  | .shown _, k => k = .shown
  | .seconds _, k => k = .seconds
  | .fixed _, k => k = .pin ∨ k = .gate ∨ k = .objective ∨ k = .rest
  | .budget _ _, k => k = .budget
  | .relaxation _, k => k = .relaxation

/-- Each entry stands under a key of its kind. -/
def Man.Keyed (M : Man) : Prop := ∀ k e, M.at k = some e → e.Fits k.kind

theorem fits_relaxes {a b : Entry} {k} (ha : a.Fits k) (hb : b.Fits k) : a.relaxes = b.relaxes := by
  cases a <;> cases b <;> simp_all [Entry.Fits, Entry.relaxes]

theorem atLeast_relaxes {a b : Entry} (h : AtLeast a b) : a.relaxes = b.relaxes := by
  cases a <;> cases b <;> simp_all [AtLeast, Entry.relaxes]

/-- **R2. A count of 0 passes along a line of commits.** With R1a and R1b: along commits that are each green and each
have a count of 0 against the one before, no promise is lost and nothing that was shown gets weaker. -/
theorem r2 {A B C : Man} (ha : A.Keyed) (hc : C.Keyed) (h1 : counted A B = 0) (h2 : counted B C = 0) :
    counted A C = 0 := by
  rw [counted_zero_iff] at *
  intro k
  have h1 := h1 k
  have h2 := h2 k
  have ha := ha k
  have hc := hc k
  generalize A.at k = a at *
  generalize B.at k = b at *
  generalize C.at k = c at *
  cases a with
  | none => cases b with
    | none => exact h2
    | some b => cases c with
      | none => trivial
      | some c => exact (atLeast_relaxes h2).trans h1
  | some a => cases b with
    | none => cases c with
      | none => exact h1
      | some c =>
        have e := fits_relaxes (ha a rfl) (hc c rfl)
        simp only [Tight] at h1 h2
        rw [e, h2] at h1; cases h1
    | some b => cases c with
      | none => exact (atLeast_relaxes h1).symm.trans h2
      | some c => exact atLeast_trans h2 h1

/-! ### Nothing is outside -/

/-- What a commit says to tauten: the entries of the kinds that have an order, and everything else that the policy or
the cone of a claim holds. -/
structure Written where
  ordered : Man
  others : List (Nat × Nat)

/-- Everything else is one entry, compared by its hash. -/
def Written.manifest (hash : List (Nat × Nat) → Nat) (w : Written) : Man :=
  (⟨.rest, 0⟩, .fixed (hash w.others)) :: w.ordered

/-- **A change in anything that has no kind of its own is counted**, if the hash tells the two apart. So no list of what
can make green easier has to be complete. -/
theorem rest_counts {hash : List (Nat × Nat) → Nat} {b c : Written}
    (noCollision : hash b.others = hash c.others → b.others = c.others) (changed : b.others ≠ c.others) :
    mark ((b.manifest hash).at ⟨.rest, 0⟩) ((c.manifest hash).at ⟨.rest, 0⟩) = .incomparable ∧
      0 < counted (b.manifest hash) (c.manifest hash) := by
  have hb : (b.manifest hash).at ⟨.rest, 0⟩ = some (.fixed (hash b.others)) := by simp [Written.manifest, Man.at]
  have hc : (c.manifest hash).at ⟨.rest, 0⟩ = some (.fixed (hash c.others)) := by simp [Written.manifest, Man.at]
  have h : ¬ hash b.others = hash c.others := fun h => changed (noCollision h)
  have h' : ¬ hash c.others = hash b.others := fun e => h e.symm
  refine ⟨?_, counted_pos (k := ⟨.rest, 0⟩) ?_⟩
  · rw [hb, hc]; simp [mark, Tight, AtLeast, h, h']
  · rw [hb, hc]; exact h'

/-! ### Two versions of tauten -/

/-- A tool reads a tree and derives its manifest, or cannot read it. -/
abbrev Reader := Nat → Option Man

/-- What the server reads from a tree by itself, with no version of tauten: the pins, and one hash of all the rest. -/
structure Pinned where
  pins : Man
  others : Nat

/-- Does the tree of the candidate name other pins than the base? -/
def Pinned.moved (base now : Pinned) : Bool := (keysOf base.pins now.pins).any fun k => !(base.pins.at k == now.pins.at k)

/-- **The comparison across two versions.** Both tools derive the manifest of the candidate, and the server reads the pins of both
trees itself. There is no number, and the result says "incomparable", if one tool cannot read the candidate; if the two differ
in any entry; if a pin is not the one that the server read; or if the candidate changes a pin and anything else. -/
def across (base now : Pinned) (old new : Reader) (B : Man) (tree : Nat) : Option Nat :=
  match old tree, new tree with
  | some o, some n =>
    if (keysOf o n).all (fun k => o.at k == n.at k) &&
      ((keysOf now.pins n).all fun k => k.kind != .pin || now.pins.at k == n.at k) &&
      (!base.moved now || base.others == now.others) then some (counted B n) else none
  | _, _ => none

/-- **A change of a pin is counted, stands alone, and hides nothing.** If there is a number, both tools could read the candidate
and say the same of every entry, and each pin is the one that the server read. If a pin moved, nothing else did. If a pin of
the base is another one now, the number is not 0. If a tool cannot read the candidate, or the two differ anywhere, there is no
number. -/
theorem pin_change_alone {base now : Pinned} {old new : Reader} {B : Man} {tree : Nat} :
    (∀ n, across base now old new B tree = some n → ∃ o c, old tree = some o ∧ new tree = some c ∧ n = counted B c ∧
      (∀ k, o.at k = c.at k) ∧ (∀ k, k.kind = .pin → c.at k = now.pins.at k) ∧
      (base.moved now = true → base.others = now.others) ∧
      ∀ k p p', B.at k = some (.fixed p) → now.pins.at k = some (.fixed p') → k.kind = .pin → p ≠ p' → 0 < n) ∧
    (old tree = none ∨ new tree = none → across base now old new B tree = none) ∧
    (∀ o c k, old tree = some o → new tree = some c → o.at k ≠ c.at k → across base now old new B tree = none) := by
  have agree : ∀ {M N : Man} {f : Key → Bool}, ((keysOf M N).all fun k => f k || M.at k == N.at k) = true →
      ∀ k, f k = false → M.at k = N.at k := by
    intro M N f h k hf
    by_cases hm : k ∈ keysOf M N
    · simpa [hf] using List.all_eq_true.1 h k hm
    · have : k ∉ M.map (·.1) ∧ k ∉ N.map (·.1) := by simpa [keysOf, List.mem_eraseDups, not_or] using hm
      rw [man_none this.1, man_none this.2]
  have same : ∀ {o c : Man}, ((keysOf o c).all fun k => o.at k == c.at k) = true → ∀ k, o.at k = c.at k := fun h k =>
    agree (f := fun _ => false) (by simpa using h) k rfl
  refine ⟨fun n h => ?_, ?_, fun o c k ho hc hne => ?_⟩
  · unfold across at h
    split at h
    · rename_i o c ho hc
      split at h
      · rename_i hall
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hall
        obtain ⟨⟨h1, h2⟩, h3⟩ := hall
        have pins : ∀ k, k.kind = .pin → c.at k = now.pins.at k := fun k hk =>
          (agree (f := fun k => k.kind != .pin) h2 k (by simp [hk])).symm
        refine ⟨o, c, ho, hc, rfl, same h1, pins, fun hm => ?_, fun k p p' hp hp' hk hne => ?_⟩
        · rcases h3 with h3 | h3
          · rw [hm] at h3; cases h3
          · exact h3
        · refine counted_pos (k := k) ?_
          rw [hp, pins k hk, hp']; exact fun h => hne h.symm
      · cases h
    · cases h
  · rintro (h | h) <;> unfold across <;> rw [h]
    split <;> simp_all
  · unfold across
    rw [ho, hc]
    refine ite_eq_right fun h => hne ?_
    simp only [Bool.and_eq_true] at h
    exact same h.1.1 k

/-- The comparison as it was: only what is no pin had to agree, and the number was the one of the new tool. -/
def acrossButPins (old new : Reader) (B : Man) (tree : Nat) : Option Nat :=
  match old tree, new tree with
  | some o, some n =>
    if (keysOf o n).all fun k => k.kind == .pin || o.at k == n.at k then some (counted B n) else none
  | _, _ => none

/-- **Countermodel: the tools differ about a pin.** The candidate pins 2 where the base pins 1. The tool of the base says so, and the
tool that the candidate brings says 1. The number was 0. Now there is none; and there is none either where both tools say
what the server did not read, or where the commit changes something else with the pin. -/
theorem pins_disagree :
    let pin (n : Nat) : Man := [(⟨.pin, 1⟩, .fixed n)]
    let says (n : Nat) : Reader := fun _ => some (pin n)
    acrossButPins (says 2) (says 1) (pin 1) 0 = some 0 ∧ across ⟨pin 1, 5⟩ ⟨pin 2, 5⟩ (says 2) (says 1) (pin 1) 0 = none ∧
      across ⟨pin 1, 5⟩ ⟨pin 2, 5⟩ (says 1) (says 1) (pin 1) 0 = none ∧
      across ⟨pin 1, 5⟩ ⟨pin 2, 6⟩ (says 2) (says 2) (pin 1) 0 = none ∧
      across ⟨pin 1, 5⟩ ⟨pin 2, 5⟩ (says 2) (says 2) (pin 1) 0 = some 1 := by decide

/-- The entry for the pin of tauten itself. -/
abbrev toolPin : Key := ⟨.pin, 1⟩
/-- Is the tauten that a tree pins one of these digests, which are those of its released versions? -/
def Pinned.released (digests : List Nat) (p : Pinned) : Bool := match p.pins.at toolPin with
  | some (.fixed d) => digests.contains d
  | _ => false

/-- **The server runs only released versions of tauten.** It looks up the digests that both trees pin in its own list, before it runs
either tool. If one is not there, nothing is run and there is no number. -/
def served (digests : List Nat) (base now : Pinned) (old new : Reader) (B : Man) (tree : Nat) : Option Nat :=
  if base.released digests && now.released digests then across base now old new B tree else none

/-- **If there is a number, both tools were released.** And it is the number of the comparison. -/
theorem released_only {digests : List Nat} {base now : Pinned} {old new : Reader} {B : Man} {tree n : Nat}
    (h : served digests base now old new B tree = some n) : across base now old new B tree = some n ∧
      (∃ d ∈ digests, base.pins.at toolPin = some (.fixed d)) ∧ ∃ d ∈ digests, now.pins.at toolPin = some (.fixed d) := by
  have named : ∀ {p : Pinned}, p.released digests = true → ∃ d ∈ digests, p.pins.at toolPin = some (.fixed d) := fun {p} hp => by
    unfold Pinned.released at hp
    split at hp
    · rename_i d hd; exact ⟨d, List.contains_iff_mem.1 hp, hd⟩
    · cases hp
  unfold served at h
  split at h
  · rename_i hr
    rw [Bool.and_eq_true] at hr
    exact ⟨h, named hr.1, named hr.2⟩
  · cases h

/-- **Countermodel: any tool that a tree pins is run.** Tool 2 was never released, and says of every tree that the law is there. The
commit that pins it is counted once, for the pin. From then on it is the tool of the base as well. The next commit has lost the law,
both tools agree, and the number is 0, where a released tool says 1. A server that has 1 and no other on its list runs tool 2 in
neither commit. -/
theorem unreleased_tool :
    let pin (n : Nat) : Man := [(toolPin, .fixed n)]
    let law : Key × Entry := (⟨.promise, 1⟩, .promise ⟨10, 1, 1, .structural, (0, 0, 0)⟩)
    let honest : Reader := fun tree => some (if tree = 0 then law :: pin 2 else pin 2)
    let lies : Reader := fun _ => some (law :: pin 2)
    across ⟨pin 1, 5⟩ ⟨pin 2, 5⟩ honest lies (law :: pin 1) 0 = some 1 ∧ across ⟨pin 2, 5⟩ ⟨pin 2, 6⟩ lies lies (law :: pin 2) 1 = some 0 ∧
      across ⟨pin 2, 5⟩ ⟨pin 2, 6⟩ honest honest (law :: pin 2) 1 = some 1 ∧
      served [1] ⟨pin 1, 5⟩ ⟨pin 2, 5⟩ honest lies (law :: pin 1) 0 = none ∧
      served [1] ⟨pin 2, 5⟩ ⟨pin 2, 6⟩ lies lies (law :: pin 2) 1 = none ∧
      served [1, 2] ⟨pin 1, 5⟩ ⟨pin 2, 5⟩ honest honest (law :: pin 1) 0 = some 1 := by decide

/-! ### Entries that are easy to get wrong -/

/-- What a claim is derived into: its promise, and a relaxation when its minimum is below the default of its kind. -/
def declared (default : Min) (c : Nat) (p : Promise) : Man :=
  (⟨.promise, c⟩, .promise p) :: if default.le p.min then [] else [(⟨.relaxation, c⟩, .relaxation 1)]

/-- **Countermodel: a new claim at a minimum of its own.** Only the promise is an entry. The default is "for all inputs,
by the verifier"; the author adds a function and asks for nothing but that its law exists. A new promise is tighter, so
the count is 0. -/
theorem new_claim_below_default : let low : Promise := ⟨1, 1, 1, .structural, (0, 0, 0)⟩
    counted [] [(⟨.promise, 1⟩, .promise low)] = 0 ∧
      (Min.need .all Judge.Strength.verified.admits (.of [])).le low.min = false := by decide

/-- **A minimum below the default is counted**, for a claim that is new as for one that is old. -/
theorem below_default_counts {default : Min} {c : Nat} {p : Promise} {B C : Man}
    (new : B.at ⟨.relaxation, c⟩ = none) (low : default.le p.min = false) :
    0 < counted B (declared default c p ++ C) := by
  refine counted_pos (k := ⟨.relaxation, c⟩) ?_
  rw [new]
  simp [declared, low, Man.at, Tight, Entry.relaxes]

/-- **Countermodel: a floor that holds points.** The policy does not know the stream of a claim, so the floor has points of a
stream that stands for all of them. A claim at exactly the default, with its own stream, is then below it. -/
theorem floor_with_points : let standIn : Min := .need (Judge.sampled (fun i => i) 1) Judge.Strength.sampled.admits (.of [])
    let floor : Floor := .need (.draws 1) Judge.Strength.sampled.admits
    let own : Own := ⟨fun i => i + 50, fun _ => .all, fun _ _ _ => rfl, .of []⟩
    let promise : Promise := ⟨1, 1, 1, .need (Judge.sampled (fun i => i + 50) 1) Judge.Strength.sampled.admits (.of []), (0, 0, 0)⟩
    declared standIn 1 promise = [(⟨.promise, 1⟩, .promise promise), (⟨.relaxation, 1⟩, .relaxation 1)] ∧
      declared (floor.at own) 1 promise = [(⟨.promise, 1⟩, .promise promise)] := by decide

/-- What an entry would hold that keeps points and base and leaves the assumptions out. -/
def withoutAssumptions : Judge.Ev → Option (Judge.Cov × Base)
  | .held k b _ => some (k, b)
  | .refuted _ => none

/-- **Countermodel: an entry for what was shown, without the assumptions.** The verifier showed a law for all inputs; now
it shows it under a further assumption. The short entries are equal, so nothing is marked. -/
theorem assumption_hidden : let b : Judge.Ev := .held .all Base.verifier (.of [])
    let c : Judge.Ev := .held .all Base.verifier (.of [7])
    withoutAssumptions b = withoutAssumptions c ∧
      mark (some (.shown (.of [b]))) (some (.shown (.of [c]))) = .looser := by decide

/-- Two records where neither is stronger are both kept, and losing one of them is looser. A single "best" record would
lose the other without a mark. -/
theorem both_records_kept : let sampled : Judge.Ev := .held (.of [1, 2] (by simp)) Base.sampler (.of [])
    let proof : Judge.Ev := .held .all Base.kernel (.of [7])
    (Shown.of [sampled, proof]).records = [sampled, proof] ∧
      mark (some (.shown (.of [sampled, proof]))) (some (.shown (.of [proof]))) = .looser := by decide

/-- **Countermodel: draws that depend on the body of the function.** The seed is made from the whole input of the engine,
the body of the function included. A repaired body then gives other draws, and what was shown is neither stronger nor
weaker: each ordinary change of a sampled function is counted. -/
theorem seed_from_the_body : ∃ draw : Nat → Nat → Nat, ∀ n,
    mark (some (.shown (.of [.held (Judge.sampled (draw 0) n) Base.sampler (.of [])])))
      (some (.shown (.of [.held (Judge.sampled (draw 1) n) Base.sampler (.of [])]))) = .incomparable := by
  refine ⟨fun body _ => body, fun n => ?_⟩
  have no : ∀ a b : Nat, a ≠ b →
      Judge.covLe (Judge.sampled (fun _ => a) n) (Judge.sampled (fun _ => b) n) = false := by
    intro a b hab
    rw [Bool.eq_false_iff, Ne, Judge.covLe_iff]
    intro h
    obtain ⟨_, _, e⟩ := Judge.sampled_has.1 (h a (Judge.sampled_has.2 ⟨0, by omega, rfl⟩))
    exact hab e.symm
  simp [mark, Tight, AtLeast, Shown.of, strongest, Judge.evLe, no 0 1 (by decide), no 1 0 (by decide)]

/-- **Draws that depend on the claim and not on the function are kept**: then the same number of them, or more, is at
least as tight whatever happened to the body. -/
theorem same_draws_kept {draw : Nat → Nat} {n n' : Nat} (h : n ≤ n') (b : Base) (a : FSet) :
    Tight (some (.shown (.of [.held (Judge.sampled draw n') b a])))
      (some (.shown (.of [.held (Judge.sampled draw n) b a]))) := by
  simp [Tight, AtLeast, Shown.of, strongest, Judge.evLe, Judge.sampled_more h, Judge.FSet.sub_refl]

/-! ### The worked example -/

namespace Example
/-- Entries: the law of `free_slot` (claim 1) and of `alloc_slot` (claim 2), the pin of the verifier, the rest. -/
def owed : Min := .need .all Judge.Strength.verified.admits (.of [])
def before : Man := [(⟨.promise, 1⟩, .promise ⟨10, 1, 1, owed, (0, 0, 0)⟩), (⟨.pin, 1⟩, .fixed 5), (⟨.rest, 0⟩, .fixed 9)]
/-- The law of `free_slot` is rewritten, one outcome of it is called impossible, `alloc_slot` gets a law. -/
def after : Man := [(⟨.promise, 1⟩, .promise ⟨11, 1, 1, owed, (0, 0, 0)⟩), (⟨.relaxation, 1⟩, .relaxation 3),
  (⟨.promise, 2⟩, .promise ⟨12, 1, 1, owed, (0, 0, 0)⟩), (⟨.pin, 1⟩, .fixed 5), (⟨.rest, 0⟩, .fixed 9)]
end Example

open Example in
/-- **The worked example**: a changed law is incomparable, a new relaxation is looser, a new law is tighter, and the rest
is the same. The count is 2. -/
theorem worked_example_counts_two :
    (keysOf before after).map (fun k => (k, mark (before.at k) (after.at k))) =
      [(⟨.promise, 1⟩, .incomparable), (⟨.pin, 1⟩, .same), (⟨.rest, 0⟩, .same), (⟨.relaxation, 1⟩, .looser),
        (⟨.promise, 2⟩, .tighter)] ∧ counted before after = 2 := by decide

/-- **A change of content is counted once**: of the statement or what it refers to, of a type, of the generator, of a
relaxation. -/
theorem changed_content_is_counted :
    let p (m d g : Nat) : Man := [(⟨.promise, 1⟩, .promise ⟨m, d, g, Example.owed, (0, 0, 0)⟩)]
    counted (p 1 1 1) (p 2 1 1) = 1 ∧ counted (p 1 1 1) (p 1 2 1) = 1 ∧ counted (p 1 1 1) (p 1 1 2) = 1 ∧
    counted [(⟨.relaxation, 1⟩, .relaxation 1)] [(⟨.relaxation, 1⟩, .relaxation 2)] = 1 ∧
    counted (p 1 1 1) (p 1 1 1) = 0 := by decide

/-! ### Wrong comparers -/

abbrev Cmp := Man → Man → Nat
/-- replace the marks -/
def cmpWith (f : Option Entry → Option Entry → Mark) : Cmp := fun B C => (countedWith f B C).length

def cNone : Cmp := fun _ _ => 0
def cAll : Cmp := fun B C => (keysOf B C).length
def cLooserOnly : Cmp := cmpWith fun b c => if mark b c = .looser then .looser else .same
def cIncomparableOnly : Cmp := cmpWith fun b c => if mark b c = .incomparable then .incomparable else .same
/-- walks the candidate's keys: an entry that disappeared is not seen -/
def cDropsAbsent : Cmp := fun B C => ((C.map (·.1)).filter fun k => (mark (B.at k) (C.at k)).counts).length
/-- walks the base's keys: a new relaxation is not seen -/
def cMissesNew : Cmp := fun B C => ((B.map (·.1)).filter fun k => (mark (B.at k) (C.at k)).counts).length
def cReversed : Cmp := fun B C => counted C B
/-- an absence on either side is not a change -/
def cAbsentIsSame : Cmp := cmpWith fun b c => if b.isNone || c.isNone then .same else mark b c
/-- a changed statement is taken for a better one -/
def cChangedIsTighter : Cmp := cmpWith fun b c => if mark b c = .incomparable then .tighter else mark b c
/-- 0 or 1 -/
def cCapped : Cmp := fun B C => min 1 (counted B C)
/-- presence only -/
def cPresence : Cmp := cmpWith fun b c => if b.isSome == c.isSome then .same else mark b c
/-- compares the lengths of the two manifests -/
def cTotal : Cmp := fun B C => B.length - C.length
/-- every change is called incomparable, a tighter one too -/
def cAllIncomparable : Cmp := cmpWith fun b c => if b = c then .same else .incomparable
/-- does not look at what was shown -/
def cShownIgnored : Cmp := fun B C => counted (policy B) (policy C)
/-- looks whether the records shown are as many -/
def cShownByNumber : Cmp := cmpWith fun b c => match b, c with
  | some (.shown s), some (.shown t) => if s.records.length ≤ t.records.length then .same else .looser
  | b, c => mark b c
/-- does not look at the rest -/
def cRestIgnored : Cmp := fun B C => counted (B.filter (·.1.kind != .rest)) (C.filter (·.1.kind != .rest))

/-- **Each wrong comparer gives a wrong number somewhere.** -/
theorem wrong_comparers_rejected :
    ∀ f ∈ [cNone, cAll, cLooserOnly, cIncomparableOnly, cDropsAbsent, cMissesNew, cReversed, cAbsentIsSame,
      cChangedIsTighter, cCapped, cPresence, cTotal, cAllIncomparable, cShownIgnored, cShownByNumber, cRestIgnored],
      ¬ CountSpec f := by
  have no : ∀ {f : Cmp} (B C : Man), f B C ≠ counted B C → ¬ CountSpec f := fun B C h hs =>
    h (by rw [countSpec_unique hs count_spec])
  let law (meaning : Nat) (m : Min) : Key × Entry := (⟨.promise, 0⟩, .promise ⟨meaning, 0, 0, m, (0, 0, 0)⟩)
  let other : Key × Entry := (⟨.promise, 1⟩, .promise ⟨1, 0, 0, .structural, (0, 0, 0)⟩)
  let relax (content : Nat) : Key × Entry := (⟨.relaxation, 0⟩, .relaxation content)
  let shown (a : List Nat) : Key × Entry := (⟨.shown, 0⟩, .shown (.of [.held .all Base.verifier (.of a)]))
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no [law 1 Example.owed] [] (by decide)
  · exact no [law 1 Example.owed] [law 1 Example.owed] (by decide)
  · exact no [law 1 Example.owed] [law 2 Example.owed] (by decide)
  · exact no [law 1 Example.owed] [law 1 .structural] (by decide)
  · exact no [law 1 Example.owed] [] (by decide)
  · exact no [] [relax 1] (by decide)
  · exact no [] [relax 1] (by decide)
  · exact no [] [relax 1] (by decide)
  · exact no [law 1 Example.owed] [law 2 Example.owed] (by decide)
  · exact no [law 1 Example.owed, other] [] (by decide)
  · exact no [relax 1] [relax 2] (by decide)
  · exact no [law 1 Example.owed] [law 2 Example.owed] (by decide)
  · exact no [] [law 1 Example.owed] (by decide)
  · exact no [shown []] [shown [7]] (by decide)
  · exact no [shown []] [shown [7]] (by decide)
  · exact no [(⟨.rest, 0⟩, .fixed 1)] [(⟨.rest, 0⟩, .fixed 2)] (by decide)

end Spec3.Ratchet
