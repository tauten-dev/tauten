import Spec3.P07Cases
import Spec3.P09Means
/-!
# Page 9: cases for the sentence about a count of 0, which rests on page 7

Claim 1 was asked at one point in the base. The candidate asks it at two, and the run shows both.
-/
namespace Spec3.Ratchet
open Judge Case

/-- The promise of the candidate. -/
def asksMore : Promise := ⟨1, 1, 1, need k2, (0, 0, 0)⟩

theorem r1a.covers1 : case% r1a covering B ≠ C ∧ m t c = need k2 ∧ p.min = need k1 ∧ R ≠ [] :=
  ⟨⟨less, more, by decide, fun _ _ => need k2, [1], .d, [(record k2).job], [record k2], [], stated k2, green, 1,
      ⟨1, 1, 1, need k1, (0, 0, 0)⟩, by decide, ⟨1, asksMore, by decide, trivial⟩, by decide, rfl, rfl, by decide⟩,
    less, [], fun _ _ => need k2, [], .d, [], [], [], 1, ⟨1, 1, 1, need k1, (0, 0, 0)⟩, by rintro ⟨_, h, _⟩; cases h⟩

/-- What the theorem gives for that promise. -/
theorem asksMore_kept : more.at ⟨.promise, 1⟩ = some (.promise asksMore) ∧
    AtLeast (.promise asksMore) (.promise ⟨1, 1, 1, need k1, (0, 0, 0)⟩) ∧
    Sat [record k2] 1 (need k2) ∧ (need k2 = asksMore.min → Sat [record k2] 1 (need k1)) := by
  obtain ⟨p', h, rest⟩ := r1a (B := less) (C := more) (by decide) (m := fun _ _ => need k2) (claims := [1]) (t := .d) (stated k2)
    green (c := 1) (p := ⟨1, 1, 1, need k1, (0, 0, 0)⟩) (by decide)
  have e : more.at ⟨.promise, 1⟩ = some (.promise asksMore) := by decide
  rw [e] at h; injection h with h; injection h with h; subst h
  exact ⟨e, rest⟩

theorem r1a.covers2 : case% r1a at 2 covering p'.min ≠ p.min ∧ r.job.claim = c :=
  ⟨⟨less, more, by decide, fun _ _ => need k2, [1], .d, [(record k2).job], [record k2], [], stated k2, green, 1, _, by decide,
      asksMore, asksMore_kept, record k2, List.mem_cons_self .., ⟨1, asksMore, by decide, trivial⟩, by decide, rfl⟩,
    less, more, fun _ _ => need k2, [1], .d, [], [], [], 1, asksMore, asksMore, ⟨(record k2).job, .refuted 0⟩, fun h => h ⟨rfl, 0, rfl⟩⟩
theorem r1a.covers3 : case% r1a at 3 covering p'.min ≠ p.min :=
  ⟨⟨less, more, by decide, fun _ _ => need k2, [1], .d, [(record k2).job], [record k2], [], stated k2, green, 1, _, by decide,
      asksMore, asksMore_kept, rfl, ⟨1, asksMore, by decide, trivial⟩, by decide⟩,
    less, more, fun _ _ => need k2, [1], .d, [], [], [], 1, asksMore, asksMore, fun h => by
      rcases h.2 with h | h | ⟨_, h, _⟩ <;> cases h⟩
theorem r1a.covers4 : case% r1a at 4 covering p'.min ≠ p.min ∧ r.job.claim = c :=
  ⟨⟨less, more, by decide, fun _ _ => need k2, [1], .d, [(record k2).job], [record k2], [], stated k2, green, 1, _, by decide,
      asksMore, asksMore_kept, rfl, record k2, List.mem_cons_self .., ⟨1, asksMore, by decide, trivial⟩, by decide, rfl⟩,
    less, more, fun _ _ => need k2, [1], .d, [], [], [], 1, asksMore, asksMore, ⟨(record k2).job, .refuted 0⟩, fun h => h ⟨rfl, 0, rfl⟩⟩

end Spec3.Ratchet
