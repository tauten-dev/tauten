import Spec3.P07Ratchet
/-!
# Page 7: what no number may hide

The sentence that the server of `P07Server` has to keep, stated before the server. It speaks of manifests and of what the owner was shown.
This file imports the order on entries and nothing of the server. So it cannot share the way in which the server picks its bases.
-/
namespace Spec3.Oracle
open Spec3.Ratchet (Man Key Entry Tight keysOf)

/-- What a number lists: of a release, a key that got looser. No key: the whole release, for it could not be compared. No release: the
empty manifest. -/
abbrev Shown := List (Option Nat × Option Key)

/-- **The list tells of this loss**: it has the key, or all of a release, and that release held the entry at least as strongly. -/
def Told (man : Nat → Man) (shown : Shown) (k : Key) (e : Option Entry) : Prop :=
  ∃ b, ((some b, some k) ∈ shown ∨ (some b, none) ∈ shown) ∧ Tight ((man b).at k) e

/-- **A promise is kept or its loss is told.** What the release `r` says under `k` is held by `now` at least as strongly, or the list tells
of the loss. -/
def Kept (man : Nat → Man) (now : Man) (shown : Shown) (r : Nat) (k : Key) : Prop :=
  Tight (now.at k) ((man r).at k) ∨ Told man shown k ((man r).at k)

def told (man : Nat → Man) (shown : Shown) (k : Key) (e : Option Entry) : Bool :=
  shown.any fun (b, x) => (x == none || x == some k) && b.any fun b => decide (Tight ((man b).at k) e)

/-- The same, run: the keys of the release `r` whose loss is hidden. -/
def hidden (man : Nat → Man) (now : Man) (shown : Shown) (r : Nat) : List Key :=
  (keysOf (man r) now).filter fun k => !decide (Tight (now.at k) ((man r).at k)) && !told man shown k ((man r).at k)

theorem told_iff {man : Nat → Man} {shown : Shown} {k : Key} {e : Option Entry} : told man shown k e = true ↔ Told man shown k e := by
  simp only [told, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq, Told, Prod.exists]
  constructor
  · rintro ⟨_, x, h, hx, b, rfl, t⟩
    exact ⟨b, by rcases hx with rfl | rfl <;> simp [h], t⟩
  · rintro ⟨b, h | h, t⟩
    · exact ⟨some b, some k, h, .inr rfl, b, rfl, t⟩
    · exact ⟨some b, none, h, .inl rfl, b, rfl, t⟩

/-- **Nothing is hidden exactly when each key is kept or told.** -/
theorem hidden_none {man : Nat → Man} {now : Man} {shown : Shown} {r : Nat} : hidden man now shown r = [] ↔ ∀ k, Kept man now shown r k := by
  simp only [hidden, List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, told_iff, Kept]
  constructor
  · intro h k
    by_cases hk : k ∈ keysOf (man r) now
    · exact Decidable.or_iff_not_imp_left.2 fun t => Classical.not_not.1 fun n => h k hk ⟨t, n⟩
    · have : k ∉ (man r).map (·.1) ∧ k ∉ now.map (·.1) := by simpa [keysOf, List.mem_eraseDups, not_or] using hk
      exact .inl (by rw [Ratchet.man_none this.1, Ratchet.man_none this.2]; trivial)
  · rintro h k _ ⟨t, n⟩
    exact (h k).elim t n

end Spec3.Oracle
