import Spec3.P06Verdict
/-!
# Page 7: the manifest, the four marks, the count, R1 and R2

Part A is the page as written. Part B shows what a count of zero lets through. Part C is the proposal: the
promise of a claim is one entry, every entry holds the hash of what it means, and the marks are exclusive.

Readings chosen here: a key names its kind, so two values under one key are of one kind; the two rules for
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

/-! ## Part C: the proposal -/

open Spec3.Verdict (Min)

/-- What a claim promises, in one entry, with every hash taken over the closure of what it names. -/
structure Promise where
  /-- the statement with its helpers, types, constants and domain -/
  meaning : Nat
  min : Min
  bound : Nat × Nat × Nat
  /-- the generator, for a sampled minimum -/
  gen : Nat
deriving DecidableEq

inductive Entry where
  | promise (p : Promise)
  | budget (kinds : List Nat)
  /-- the hash of the relaxation's content: an assumption's predicate, a catalog entry's effect set -/
  | relaxation (content : Nat)
  /-- ranking, pin, gate, objective: only equality is ordered -/
  | fixed (hash : Nat)
  | tier (seconds : Nat)
deriving DecidableEq

abbrev Man := List (Nat × Entry)
def Man.at (M : Man) (k : Nat) : Option Entry := (M.find? fun e => e.1 == k).map (·.2)

/-- `c` is at least as tight as `b`, absences included. A new promise is tighter, a lost one is not; an
absent budget is the empty one. -/
def Tight (P : Policy) : Option Entry → Option Entry → Prop
  | none, none => True
  | some (.promise p'), some (.promise p) => p'.meaning = p.meaning ∧ Min.le P p.min p'.min ∧
      (p.bound.1 ≤ p'.bound.1 ∧ p.bound.2.1 ≤ p'.bound.2.1 ∧ p.bound.2.2 ≤ p'.bound.2.2) ∧ p'.gen = p.gen
  | some (.promise _), none => True
  | some (.budget v'), some (.budget v) => v' ⊆ v
  | some (.budget v'), none => v' = []
  | none, some (.budget _) => True
  | some (.relaxation h'), some (.relaxation h) => h' = h
  | none, some (.relaxation _) => True
  | some (.fixed h'), some (.fixed h) => h' = h
  | some (.tier s'), some (.tier s) => s' ≤ s
  | _, _ => False

instance (P : Policy) (c b) : Decidable (Tight P c b) := by
  unfold Tight; split <;> (try unfold Min.le) <;> infer_instance

/-- The four marks, exclusive by construction: two entries each at least as tight as the other are `same`. -/
def markR (P : Policy) (b c : Option Entry) : Mark :=
  match decide (Tight P c b), decide (Tight P b c) with
  | true, true => .same
  | true, false => .tighter
  | false, true => .looser
  | false, false => .incomparable

/-- The exact specification of a mark function. -/
def MarkSpec (P : Policy) (mark : Option Entry → Option Entry → Mark) : Prop := ∀ b c,
  (mark b c = .same ↔ Tight P c b ∧ Tight P b c) ∧ (mark b c = .tighter ↔ Tight P c b ∧ ¬ Tight P b c) ∧
  (mark b c = .looser ↔ ¬ Tight P c b ∧ Tight P b c) ∧
  (mark b c = .incomparable ↔ ¬ Tight P c b ∧ ¬ Tight P b c)

theorem markR_spec (P) : MarkSpec P (markR P) := by
  intro b c
  by_cases h1 : Tight P c b <;> by_cases h2 : Tight P b c <;> simp [markR, h1, h2]

theorem markSpec_unique {P m m'} (h : MarkSpec P m) (h' : MarkSpec P m') : m = m' := by
  funext b c
  have h := h b c
  have h' := h' b c
  by_cases h1 : Tight P c b <;> by_cases h2 : Tight P b c <;> simp_all

def keysR (B C : Man) : List Nat := (B.map (·.1) ++ C.map (·.1)).eraseDups

def countWith (ks : List Nat) (mark : Option Entry → Option Entry → Mark) (B C : Man) : Nat :=
  (ks.filter fun k => (mark (B.at k) (C.at k)).counts).length

/-- The count: over every key of either manifest. -/
def countR (P : Policy) (B C : Man) : Nat := countWith (keysR B C) (markR P) B C

theorem atR_none {M : Man} {k} (h : k ∉ M.map (·.1)) : M.at k = none := by
  unfold Man.at
  rw [List.find?_eq_none.2]
  · rfl
  · intro e he hk; exact h (List.mem_map.2 ⟨e, he, by simpa using hk⟩)

theorem countR_zero_iff {P} {B C : Man} : countR P B C = 0 ↔ ∀ k, Tight P (C.at k) (B.at k) := by
  have hm : ∀ b c, (markR P b c).counts = false ↔ Tight P c b := by
    intro b c
    by_cases h1 : Tight P c b <;> by_cases h2 : Tight P b c <;> simp [markR, h1, h2, Mark.counts]
  unfold countR countWith
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h k
    by_cases hk : k ∈ keysR B C
    · exact (hm _ _).1 (by simpa using h k hk)
    · have : k ∉ B.map (·.1) ∧ k ∉ C.map (·.1) := by
        simpa [keysR, List.mem_eraseDups, not_or] using hk
      rw [atR_none this.1, atR_none this.2]; trivial
  · intro h k _; simp [(hm _ _).2 (h k)]

/-- **R1, repaired.** With a count of zero and a green candidate, every promise of the base is owed by the
candidate with the same meaning, generator and at least the bounds, and it is **met at the base's own
minimum**: by evidence whose coverage is at least the base minimum's, whose engine base the policy ranks at
least as high, and whose extra assumptions the base's minimum already listed. It says nothing of how
strongly the base was in fact shown. `hOb` says what links a manifest to a run: every promise is owed. -/
theorem r1_repaired {P : Policy} {v} (hs : Verdict.Spec P v) {B C : Man} (h0 : countR P B C = 0)
    {Ob R X} (hg : v Ob R X = .green) (hOb : ∀ k p, C.at k = some (.promise p) → (k, p.min) ∈ Ob)
    {k p} (hb : B.at k = some (.promise p)) :
    ∃ p', C.at k = some (.promise p') ∧ p'.meaning = p.meaning ∧ p'.gen = p.gen ∧
      (p.bound.1 ≤ p'.bound.1 ∧ p.bound.2.1 ≤ p'.bound.2.1 ∧ p.bound.2.2 ≤ p'.bound.2.2) ∧
      Verdict.Sat P R k p.min := by
  have ht := countR_zero_iff.1 h0 k
  rw [hb] at ht
  cases hc : C.at k with
  | none => rw [hc] at ht; exact ht.elim
  | some e =>
    rw [hc] at ht
    cases e with
    | promise p' =>
      obtain ⟨h1, h2, h3, h4⟩ := ht
      refine ⟨p', rfl, h1, h4, h3, ?_⟩
      have hsat := ((hs _ _ _).1 hg).2.2 k p'.min (hOb k p' hc)
      -- one claim owed alone: V2' carries satisfaction down to the lower minimum
      have g' : v [(k, p'.min)] R [] = .green :=
        (hs _ _ _).2 ⟨rfl, by simp, fun c m hm => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm; exact hsat⟩
      have g : v [(k, p.min)] R [] = .green :=
        Verdict.V2' hs (by simp) (fun c m hm => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
          exact ⟨p'.min, by simp, h2⟩) g'
      exact ((hs _ _ _).1 g).2.2 k p.min (by simp)
    | budget => exact ht.elim
    | relaxation => exact ht.elim
    | fixed => exact ht.elim
    | tier => exact ht.elim

/-- No relaxation is new or has other content, and no pin, gate, ranking or objective changed. -/
theorem r1_repaired_fixed {P : Policy} {B C : Man} (h0 : countR P B C = 0) (k : Nat) :
    (∀ h, C.at k = some (.relaxation h) → B.at k = some (.relaxation h)) ∧
    (∀ h, B.at k = some (.fixed h) → C.at k = some (.fixed h)) := by
  have ht := countR_zero_iff.1 h0 k
  constructor
  · intro h hc; rw [hc] at ht
    cases hb : B.at k with
    | none => rw [hb] at ht; exact ht.elim
    | some e => rw [hb] at ht; cases e <;> simp_all [Tight]
  · intro h hb; rw [hb] at ht
    cases hc : C.at k with
    | none => rw [hc] at ht; exact ht.elim
    | some e => rw [hc] at ht; cases e <;> simp_all [Tight]

/-! ### Wrong comparers -/

abbrev Cmp := Man → Man → Nat
/-- The exact specification of the count. -/
def CountSpec (P : Policy) (f : Cmp) : Prop := ∀ B C, f B C = countR P B C

abbrev P := labelPolicy
/-- replace the marks -/
def cmpWith (mark : Option Entry → Option Entry → Mark) : Cmp := fun B C => countWith (keysR B C) mark B C

def cNone : Cmp := fun _ _ => 0
def cAll : Cmp := fun B C => (keysR B C).length
def cLooserOnly : Cmp := cmpWith fun b c => if markR P b c = .looser then .looser else .same
def cIncomparableOnly : Cmp := cmpWith fun b c => if markR P b c = .incomparable then .incomparable else .same
/-- walks the candidate's keys: an entry that disappeared is not seen -/
def cDropsAbsent : Cmp := fun B C => countWith (C.map (·.1)) (markR P) B C
/-- walks the base's keys: a new relaxation is not seen -/
def cMissesNew : Cmp := fun B C => countWith (B.map (·.1)) (markR P) B C
def cReversed : Cmp := fun B C => countR P C B
/-- an absence on either side is not a change -/
def cAbsentIsSame : Cmp := cmpWith fun b c => if b.isNone || c.isNone then .same else markR P b c
/-- a changed statement is taken for a better one -/
def cChangedIsTighter : Cmp := cmpWith fun b c => if markR P b c = .incomparable then .tighter else markR P b c
/-- 0 or 1 -/
def cCapped : Cmp := fun B C => min 1 (countR P B C)
/-- presence only, as the page does for relaxations -/
def cPresence : Cmp := cmpWith fun b c => if b.isSome == c.isSome then .same else markR P b c
/-- compares the lengths of the two manifests -/
def cTotal : Cmp := fun B C => B.length - C.length

abbrev p1 : Entry := .promise ⟨7, .held .all ⟨2, []⟩, (3, 2, 8), 0⟩
abbrev p2 : Entry := .promise ⟨8, .held .all ⟨2, []⟩, (3, 2, 8), 0⟩
abbrev pLow : Entry := .promise ⟨7, .held (.sampled 10 0) ⟨0, []⟩, (3, 2, 8), 0⟩

theorem wrong_comparers_rejected :
    ∀ f ∈ [cNone, cAll, cLooserOnly, cIncomparableOnly, cDropsAbsent, cMissesNew, cReversed, cAbsentIsSame,
      cChangedIsTighter, cCapped, cPresence, cTotal], ¬ CountSpec P f := by
  have no : ∀ {f : Cmp} (B C : Man), f B C ≠ countR P B C → ¬ CountSpec P f := fun B C h hs => h (hs B C)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no [(0, p1)] [] (by decide)
  · exact no [(0, p1)] [(0, p1)] (by decide)
  · exact no [(0, p1)] [(0, p2)] (by decide)
  · exact no [(0, p1)] [(0, pLow)] (by decide)
  · exact no [(0, p1)] [] (by decide)
  · exact no [] [(0, .relaxation 1)] (by decide)
  · exact no [] [(0, .relaxation 1)] (by decide)
  · exact no [] [(0, .relaxation 1)] (by decide)
  · exact no [(0, p1)] [(0, p2)] (by decide)
  · exact no [(0, p1), (1, p1)] [] (by decide)
  · exact no [(0, .relaxation 1)] [(0, .relaxation 2)] (by decide)
  · exact no [(0, p1)] [(0, p2)] (by decide)

/-- The proposal catches the countermodels 1 to 3: each changed content is an incomparable entry. -/
theorem changed_content_is_counted :
    countR P [(0, .relaxation 1)] [(0, .relaxation 2)] = 1 ∧ countR P [(0, p1)] [(0, p2)] = 1 ∧
    countR P [(0, .promise ⟨7, .stated, (3, 2, 8), 0⟩)] [(0, .promise ⟨7, .stated, (3, 2, 8), 1⟩)] = 1 ∧
    countR P [] [(0, p1)] = 0 := by decide

end Spec3.Ratchet
