/-!
# Page 1, section 1.6: "every rule is a monotone query"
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
