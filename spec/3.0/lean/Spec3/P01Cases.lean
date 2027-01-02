import Spec3.P01Facts
import Shape
/-!
# Page 1: cases in which the hypotheses of its theorems hold

`case% t covering E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Facts

/-- Each number calls the next. -/
def nextOne (f g : Nat) : Prop := g = f + 1

/-- `≤` holds both lines, and reaches further than one call. -/
theorem reach_least.case : case% reach_least covering f ≠ g ∧ ¬ R g f :=
  ⟨⟨Nat, nextOne, (· ≤ ·), Nat.le_refl, fun _ _ _ h e => by cases e; omega, 0, 2,
      .step (.step (.refl 0) rfl) rfl, ⟨0, trivial⟩, ⟨0, 0, 1, Nat.le_refl 0, rfl, trivial⟩, by decide, by decide⟩,
    ⟨Nat, nextOne, fun _ _ => False, 0, 0, id⟩⟩

/-- One edge was added. -/
theorem reach_mono.case : case% reach_mono covering f ≠ g ∧ ∃ a b, E' a b ∧ ¬ E a b :=
  ⟨⟨Nat, fun f g => f = 0 ∧ g = 1, fun f g => g = f + 1, fun _ _ h => by omega, 0, 1,
      .step (.refl 0) ⟨rfl, rfl⟩, ⟨0, 1, ⟨rfl, rfl⟩, trivial⟩, by decide, 1, 2, rfl, by decide⟩,
    ⟨Bool, fun _ _ => False, fun _ _ => False, false, true, fun h => by
      cases h with | step _ h => exact h⟩⟩

/-- A function calls another one, which uses a constant. -/
def small : Program Nat := fun v d e => (v = .call ∧ d = 0 ∧ e = 1) ∨ (v = .constant ∧ d = 1 ∧ e = 2)

theorem refers_least.case : case% refers_least covering d ≠ e ∧ ¬ R e d := by
  refine ⟨⟨Nat, small, (· ≤ ·), Nat.le_refl, ?_, 0, 2,
      .along .constant (.along .call (.self 0) (.inl ⟨rfl, rfl, rfl⟩)) (.inr ⟨rfl, rfl, rfl⟩), ⟨0, trivial⟩,
      ⟨.call, 0, 0, 1, Nat.le_refl 0, .inl ⟨rfl, rfl, rfl⟩, trivial⟩, by decide, by decide⟩,
    ⟨Nat, small, fun _ _ => False, 0, 0, id⟩⟩
  rintro v d e f h (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> omega

/-- The root 0 refers to 1, and 1 to 2; nothing that it refers to names 3. -/
theorem small_cone : Cone small (· = 0) 1 ∧ Cone small (· = 0) 2 ∧ ¬ Cone small (· = 0) 3 := by
  have h : Refers small 0 1 := .along .call (.self 0) (.inl ⟨rfl, rfl, rfl⟩)
  refine ⟨⟨0, rfl, h⟩, ⟨0, rfl, h.along .constant (.inr ⟨rfl, rfl, rfl⟩)⟩, ?_⟩
  rintro ⟨_, rfl, h⟩
  have := refers_least (P := small) (fun a b => a = b ∨ b ≤ 2) (fun _ => .inl rfl)
    (by rintro v d e f _ (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> exact .inr (by decide)) h
  omega

theorem cone_least.case : case% cone_least covering ∃ d, ¬ root d ∧ Cone P root d :=
  ⟨⟨Nat, small, (· = 0), 0, rfl, 1, by decide, small_cone.1⟩, ⟨Nat, small, (· = 0), 3, small_cone.2.2⟩⟩
theorem cone_least.case2 : case% cone_least at 2 covering ¬ root d ∧ ∃ a, ¬ Cone P root a :=
  ⟨⟨Nat, small, (· = 0), .constant, 1, 2, small_cone.1, .inr ⟨rfl, rfl, rfl⟩, by decide, 3, small_cone.2.2⟩,
    ⟨Nat, small, (· = 0), .call, 0, 3, small_cone.2.2⟩⟩
theorem cone_least.case3 : case% cone_least at 3 covering ¬ root d ∧ ∃ a, ¬ S a := by
  refine ⟨⟨Nat, small, (· = 0), (· ≤ 2), ?_, ?_, 2, small_cone.2.1, ⟨0, rfl, trivial⟩,
      ⟨.call, 0, 1, by decide, .inl ⟨rfl, rfl, rfl⟩, trivial⟩, by decide, 3, by decide⟩,
    ⟨Nat, small, (· = 0), fun _ => False, 0, id⟩⟩
  · rintro _ rfl; decide
  · rintro v d e _ (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> decide

/-- The same, and a definition that nothing refers to names another thing now. -/
def smallChanged : Program Nat := fun v d e => small v d e ∨ (v = .call ∧ d = 9 ∧ e = 0)

theorem cone_of_unchanged.case : case% cone_of_unchanged covering
    (∃ a, ¬ root a ∧ Cone P root a) ∧ ∃ v a b, P' v a b ∧ ¬ P v a b := by
  refine ⟨⟨Nat, small, smallChanged, (· = 0), fun d h v e => ⟨.inl, fun h' => h'.resolve_right ?_⟩, 0,
      ⟨0, ⟨0, rfl, .self 0⟩, .call, 1, trivial⟩,
      ⟨2, by decide, 0, rfl, .along .constant (.along .call (.self 0) (.inl ⟨rfl, rfl, rfl⟩)) (.inr ⟨rfl, rfl, rfl⟩)⟩,
      .call, 9, 0, .inr ⟨rfl, rfl, rfl⟩, ?_⟩,
    ⟨Bool, fun _ _ _ => False, fun _ _ _ => True, (· = false), true, fun h => ?_⟩⟩
  · have := (cone_least small (· = 0)).2.2 (· ≤ 2) (fun _ h => by omega)
      (by rintro v d e h (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> omega) d h
    rintro ⟨_, rfl, _⟩; omega
  · rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> cases h
  · obtain ⟨r, hr, h⟩ := h.2 ⟨false, rfl, .along .call (.self _) trivial⟩
    cases h with
    | self => cases hr
    | along _ _ h => exact h

/-- Function 1 came to owe a law, and only function 0 has one. -/
theorem missingLaw_stratified.case : case% missingLaw_stratified covering (∃ l g, law l g) ∧ ∃ g, o' g ∧ ¬ o g :=
  ⟨⟨fun _ f => f = 0, (· = 1), fun f => f = 1 ∨ f = 2, fun _ => .inl, 1, ⟨rfl, by simp⟩, ⟨1, rfl, trivial⟩, ⟨0, 0, rfl⟩, 2, .inr rfl, by decide⟩,
    ⟨fun _ _ => False, fun _ => False, fun _ => False, 0, fun h => h.1⟩⟩

end Spec3.Facts
