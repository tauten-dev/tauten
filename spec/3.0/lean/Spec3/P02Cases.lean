import Spec3.P02Effects
import Shape
/-!
# Page 2: cases in which the hypotheses of its theorems hold

`case% t covering E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Effects

/-- The worked example: 0 calls 1, 1 calls 2. -/
def chain : List (Nat × Nat) := [(0, 1), (1, 2)]

theorem chain_ends : ∀ f g, (f, g) ∈ chain → f < 3 ∧ g < 3 := by
  intro f g h; simp [chain] at h; omega

theorem chain_climbs {f g} (h : Reach (Edge chain) f g) : f ≤ g := by
  induction h with
  | refl => exact Nat.le_refl _
  | cons he _ ih => simp [Edge, chain] at he; omega

theorem e1.case : case% e1 covering (¬ own f x ∧ e f x) ∧ ∃ g y, ¬ e g y := by
  refine ⟨⟨Nat, Unit, Edge chain, fun f _ => f = 2, r (Edge chain) fun f _ => f = 2, (e1 _ _).1, 0, (),
      ⟨2, .cons (.head _) (.cons (.tail _ (.head _)) (.refl _)), rfl⟩, ⟨0, (), trivial⟩,
      ⟨by decide, 2, .cons (.head _) (.cons (.tail _ (.head _)) (.refl _)), rfl⟩, 3, (), ?_⟩,
    ⟨Unit, Unit, fun _ _ => False, fun _ _ => True, fun _ _ => False, (), (), id⟩⟩
  rintro ⟨g, h, rfl⟩; exact absurd (chain_climbs h) (by decide)

theorem e1_unique.case : case% e1_unique covering (¬ own f x ∧ e f x) ∧ ∃ g y, ¬ e g y := by
  refine ⟨⟨Nat, Unit, Edge chain, fun f _ => f = 2, r (Edge chain) fun f _ => f = 2, (e1 _ _).1, (e1 _ _).2, 0, (), ⟨0, (), trivial⟩,
      ⟨_, (e1 _ _).1, 2, (), ⟨2, .refl _, rfl⟩, trivial⟩,
      ⟨by decide, 2, .cons (.head _) (.cons (.tail _ (.head _)) (.refl _)), rfl⟩, 3, (), ?_⟩,
    ⟨Unit, Unit, fun _ _ => False, fun _ _ => False, fun _ _ => True, (), (), fun h => ?_⟩⟩
  · rintro ⟨g, h, rfl⟩; exact absurd (chain_climbs h) (by decide)
  · obtain ⟨_, _, h⟩ := h.1 trivial; exact h

theorem e2.case : case% e2 covering own f = false ∧ passes E n own f = true ∧ passes E n own 3 = false :=
  ⟨⟨chain, 3, chain_ends, (· == 2), 0, ⟨0, 1, .head _, trivial⟩, by decide⟩,
    ⟨[(0, 1)], 0, (· == 1), 0, fun h => absurd (h.2 ⟨1, .cons (.head _) (.refl _), rfl⟩) (by decide)⟩⟩

/-- Function 3 loops, and nothing calls it. -/
theorem three_loops : (∀ f g, (f, g) ∈ chain → f < 4 ∧ g < 4) ∧
    ∀ f, (f == 3) = true ↔ OwnLoops (Edge chain) (· = 3) f := by
  refine ⟨fun f g h => by have := chain_ends f g h; omega, fun f => ⟨fun h => .inl (by simpa using h), ?_⟩⟩
  rintro (h | ⟨g, he, hr⟩)
  · simpa using h
  · have := chain_climbs hr; simp [Edge, chain] at he; omega

theorem returns_by_rule.case : case% returns_by_rule covering (∃ g, Edge E f g) ∧ ∃ g, cycle g :=
  ⟨⟨chain, 4, three_loops.1, (· = 3), (· == 3), three_loops.2, 0, by decide, ⟨0, 1, .head _, trivial⟩, ⟨1, .head _⟩, 3, rfl⟩,
    ⟨[], 0, fun _ => True, fun _ => true, 0, fun h => h.1 0 (.refl _) trivial⟩⟩
theorem returns_by_rule.case2 : case% returns_by_rule at 2 covering f ≠ g ∧ ∃ g, cycle g :=
  ⟨⟨chain, 4, three_loops.1, (· = 3), (· == 3), three_loops.2, 0, by decide, 1, .cons (.head _) (.refl _),
      ⟨0, 1, .head _, trivial⟩, by decide, 3, rfl⟩,
    ⟨[], 0, fun _ => True, fun _ => true, 0, 0, fun h => h trivial⟩⟩

end Spec3.Effects
