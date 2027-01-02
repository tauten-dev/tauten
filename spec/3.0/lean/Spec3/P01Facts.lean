/-!
# Page 1: what a definition refers to, and what a rule may ask

Section 1.6 first, then the rules of 1.7, with the sentence "every rule is a monotone query" and its repair.
-/
namespace Spec3.Facts

/-- `reach` of 1.6. -/
inductive Reach {V : Type} (E : V → V → Prop) : V → V → Prop where
  | refl (f) : Reach E f f
  | step {f g h} : Reach E f g → E g h → Reach E f h

/-- It is the smallest relation for which both lines hold. -/
theorem reach_least {V} {E : V → V → Prop} (R : V → V → Prop) (h1 : ∀ f, R f f)
    (h2 : ∀ f g h, R f g → E g h → R f h) {f g} (h : Reach E f g) : R f g := by
  induction h with
  | refl => exact h1 _
  | step _ he ih => exact h2 _ _ _ ih he

/-- It is monotone in the facts. -/
theorem reach_mono {V} {E E' : V → V → Prop} (h : ∀ f g, E f g → E' f g) {f g} (hr : Reach E f g) :
    Reach E' f g := reach_least _ .refl (fun _ _ _ h1 h2 => h1.step (h _ _ h2)) hr

/-! ## The cone -/

/-- The ways in which the text of one definition can depend on another. One case for each. -/
inductive Via where
  /-- it calls it, or makes a value of it; the target that the compiler resolved -/
  | call
  /-- it uses a constant or a global; or it is one, and this is its initializer -/
  | constant
  /-- it mentions the type -/
  | type
  /-- it is a type with a field of this type -/
  | field
  /-- it is a construct, and this is its invariant -/
  | invariant
  /-- it is a construct, and this is one of its introduction forms -/
  | intro
  /-- it needs a trait, and the compiler selected this impl -/
  | impl
  /-- it fills this in for a parameter: a type or a constant -/
  | argument

/-- A program, as far as the cone is concerned: what each definition names, by case. -/
def Program (D : Type) : Type := Via → D → D → Prop

/-- The smallest relation that holds each definition with itself and goes along every case. -/
inductive Refers {D : Type} (P : Program D) : D → D → Prop where
  | self (d) : Refers P d d
  | along {d e f} (v : Via) : Refers P d e → P v e f → Refers P d f

/-- The cone of a claim: everything that one of its roots refers to. -/
def Cone {D : Type} (P : Program D) (root : D → Prop) (d : D) : Prop := ∃ r, root r ∧ Refers P r d

/-- It is the smallest: every relation with both properties holds all of it. -/
theorem refers_least {D} {P : Program D} (R : D → D → Prop) (self : ∀ d, R d d)
    (along : ∀ v d e f, R d e → P v e f → R d f) {d e} (h : Refers P d e) : R d e := by
  induction h with
  | self => exact self _
  | along v _ hv ih => exact along v _ _ _ ih hv

/-- The cone holds the roots, it holds whatever a member names, and every set with both properties holds all of it. -/
theorem cone_least {D} (P : Program D) (root : D → Prop) :
    (∀ r, root r → Cone P root r) ∧ (∀ v d e, Cone P root d → P v d e → Cone P root e) ∧
    ∀ S : D → Prop, (∀ r, root r → S r) → (∀ v d e, S d → P v d e → S e) → ∀ d, Cone P root d → S d := by
  refine ⟨fun r h => ⟨r, h, .self r⟩, fun v d e ⟨r, h, hr⟩ hv => ⟨r, h, hr.along v hv⟩, ?_⟩
  rintro S h1 h2 d ⟨r, h, hr⟩
  exact refers_least (fun a b => S a → S b) (fun _ h => h) (fun v _ _ _ ih hv ha => h2 v _ _ (ih ha) hv) hr (h1 r h)

/-- **A change outside the cone does not change the cone.** Two programs in which every member of the cone names the
same definitions have the same cone. -/
theorem cone_of_unchanged {D} {P P' : Program D} {root : D → Prop}
    (same : ∀ d, Cone P root d → ∀ v e, P v d e ↔ P' v d e) (d) : Cone P root d ↔ Cone P' root d := by
  constructor
  · exact fun h => ((cone_least P root).2.2 (fun d => Cone P root d ∧ Cone P' root d)
      (fun r h => ⟨(cone_least P root).1 r h, (cone_least P' root).1 r h⟩)
      (fun v d e ⟨h, h'⟩ hv => ⟨(cone_least P root).2.1 v d e h hv,
        (cone_least P' root).2.1 v d e h' ((same d h v e).1 hv)⟩) d h).2
  · exact (cone_least P' root).2.2 _ (cone_least P root).1
      (fun v d e h hv => (cone_least P root).2.1 v d e h ((same d h v e).2 hv)) d

/-- The same program, read by somebody who forgot one case. -/
def Program.without {D} (P : Program D) (forgotten : Via) : Program D := fun v d e => v ≠ forgotten ∧ P v d e

/-- **No case can be left out.** For each there is a program in which the reader without it misses a definition. -/
theorem every_case_is_needed : ∀ v : Via, ∃ (P : Program Bool),
    Refers P false true ∧ ¬ Refers (P.without v) false true := by
  intro v
  refine ⟨fun w d e => w = v ∧ d = false ∧ e = true, .along v (.self false) ⟨rfl, rfl, rfl⟩, fun h => ?_⟩
  have := refers_least (fun d e => d = e) (fun _ => rfl)
    (fun w d e f _ hv => absurd hv.2.1 hv.1) h
  cases this

/-! ## Rules -/

/-- A small fact base: functions that owe a law, and laws with their subject. -/
structure Base where
  owes : Nat → Prop
  law : Nat → Nat → Prop

def Base.le (a b : Base) : Prop := (∀ f, a.owes f → b.owes f) ∧ ∀ l f, a.law l f → b.law l f

def Monotone (rule : Base → Nat → Prop) : Prop := ∀ a b, a.le b → ∀ f, rule a f → rule b f

/-- The finding "a law is owed and there is none". -/
def missingLaw (b : Base) (f : Nat) : Prop := b.owes f ∧ ¬ ∃ l, b.law l f

/-- **Countermodel: a rule that reports something missing is not monotone**, so it cannot be a query of
the language of 1.6 (implications only). Every rule that says "red if absent" is of this kind: F1, the
closure of a construct, an owed law without a record. -/
theorem missingLaw_not_monotone : ¬ Monotone missingLaw := by
  intro h
  have := h ⟨fun _ => True, fun _ _ => False⟩ ⟨fun _ => True, fun _ _ => True⟩
    ⟨fun _ h => h, fun _ _ h => h.elim⟩ 0 ⟨trivial, by simp⟩
  exact this.2 ⟨0, trivial⟩

/-- **Repair**: negation over relations that are finished. With the laws fixed, the rule is monotone in
the rest, so it has one answer once the relation `law` has been computed (stratified negation). -/
theorem missingLaw_stratified (law : Nat → Nat → Prop) {o o' : Nat → Prop} (h : ∀ f, o f → o' f) (f)
    (hm : missingLaw ⟨o, law⟩ f) : missingLaw ⟨o', law⟩ f := ⟨h f hm.1, hm.2⟩

end Spec3.Facts
