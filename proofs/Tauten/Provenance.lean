import Tauten.Control

/-!
# Whether a record meets a level (`tauten_check_kernel::provenance`)

A proof record says at which level it was produced and, for each mutant
result, whether the run observed it or carried it from an earlier run.
`meets` decides whether that is enough for the level a release step
requires (RFC 2026-11-30-record-provenance-and-ship-bindings, #85).

Proved here, over the extracted functions:
* `meets_full_iff`: `meets Full` exactly when the record is `Full` and
  every source is `Observed`.
* `meets_ship_iff`: `meets Ship` exactly when the record is not `Unknown`
  and no source is `Unknown`.
* `unknown_level_never_meets`: a record whose level is unknown, such as one
  written before provenance existed, meets nothing.
* `carried_never_full`: a carried result never meets full, whatever the
  record says its level is.
* `full_implies_ship`: what meets full meets ship.
* `meets_examples`: non-vacuity.

Not proved: that the recorded level and sources are true (the writer is
tested), or how a record is read from disk.
-/

open Aeneas Aeneas.Std Result
open tauten_check_kernel

namespace Tauten.Kernel

deriving instance DecidableEq for provenance.Level
deriving instance DecidableEq for provenance.Recorded
deriving instance DecidableEq for provenance.Source

/-! ## Models -/

def isObservedN : provenance.Source → Bool | .Observed => true | _ => false
def notUnknownN : provenance.Source → Bool | .Unknown => false | _ => true

/-- The whole decision as a pure function. -/
def meetsN (q : provenance.Level) (r : provenance.Recorded) (s : List provenance.Source) : Bool :=
  match q, r with
  | .Full, .Full => s.all isObservedN
  | .Full, _ => false
  | .Ship, .Unknown => false
  | .Ship, _ => s.all notUnknownN

/-! ## The helpers compute the models -/

theorem all_observed_spec (s : Slice provenance.Source) :
    provenance.all_observed s ⦃ r => r = s.val.all isObservedN ⦄ := by
  unfold provenance.all_observed provenance.all_observed_loop
  apply WP.spec_mono (fold_loop s (fun a c => a && isObservedN c) _ ?_ ?_ true 0#usize (by simp))
  · intro r hr; rw [hr, foldl_and]; simp
  · intro a i h
    have hlt : i < Slice.len s := by scalar_tac
    simp only [provenance.all_observed_loop.body, hlt, ite_true, get_ok s i h, bind_ok, lift]
    cases a
    · simp
    · cases s.val[i.val] <;> simp [isObservedN]
  · intro a i h
    have hlt : ¬ i < Slice.len s := by scalar_tac
    simp only [provenance.all_observed_loop.body, hlt, ite_false, WP.spec_ok]

theorem none_unknown_spec (s : Slice provenance.Source) :
    provenance.none_unknown s ⦃ r => r = s.val.all notUnknownN ⦄ := by
  unfold provenance.none_unknown provenance.none_unknown_loop
  apply WP.spec_mono (fold_loop s (fun a c => a && notUnknownN c) _ ?_ ?_ true 0#usize (by simp))
  · intro r hr; rw [hr, foldl_and]; simp
  · intro a i h
    have hlt : i < Slice.len s := by scalar_tac
    simp only [provenance.none_unknown_loop.body, hlt, ite_true, get_ok s i h, bind_ok, lift]
    cases a
    · simp
    · cases s.val[i.val] <;> simp [notUnknownN]
  · intro a i h
    have hlt : ¬ i < Slice.len s := by scalar_tac
    simp only [provenance.none_unknown_loop.body, hlt, ite_false, WP.spec_ok]

theorem meets_spec (q : provenance.Level) (r : provenance.Recorded) (s : Slice provenance.Source) :
    provenance.meets q r s ⦃ x => x = meetsN q r s.val ⦄ := by
  unfold provenance.meets
  cases q <;> cases r <;> simp only [meetsN, WP.spec_ok]
  all_goals first
    | exact all_observed_spec s
    | exact none_unknown_spec s

/-! ## The theorems -/

theorem meets_full_iff (r : provenance.Recorded) (s : Slice provenance.Source) :
    provenance.meets .Full r s ⦃ x =>
      (x = true ↔ r = .Full ∧ ∀ y ∈ s.val, y = .Observed) ⦄ := by
  apply WP.spec_mono (meets_spec .Full r s)
  intro x hx
  subst hx
  cases r <;> simp [meetsN, List.all_eq_true, isObservedN]
  exact forall₂_congr (fun y _ => by cases y <;> simp)

theorem meets_ship_iff (r : provenance.Recorded) (s : Slice provenance.Source) :
    provenance.meets .Ship r s ⦃ x =>
      (x = true ↔ r ≠ .Unknown ∧ ∀ y ∈ s.val, y ≠ .Unknown) ⦄ := by
  apply WP.spec_mono (meets_spec .Ship r s)
  intro x hx
  subst hx
  cases r <;> simp [meetsN, List.all_eq_true, notUnknownN] <;>
    exact forall₂_congr (fun y _ => by cases y <;> simp)

theorem unknown_level_never_meets (q : provenance.Level) (s : Slice provenance.Source) :
    provenance.meets q .Unknown s ⦃ x => x = false ⦄ := by
  apply WP.spec_mono (meets_spec q .Unknown s)
  intro x hx
  subst hx
  cases q <;> simp [meetsN]

theorem carried_never_full (r : provenance.Recorded) (s : Slice provenance.Source)
    (h : provenance.Source.Carried ∈ s.val) :
    provenance.meets .Full r s ⦃ x => x = false ⦄ := by
  apply WP.spec_mono (meets_full_iff r s)
  intro x hx
  cases hxx : x
  · rfl
  · exfalso
    have := (hx.mp hxx).2 _ h
    cases this

theorem full_implies_ship (r : provenance.Recorded) (s : Slice provenance.Source) :
    provenance.meets .Full r s ⦃ x => x = true →
      provenance.meets .Ship r s ⦃ y => y = true ⦄ ⦄ := by
  apply WP.spec_mono (meets_full_iff r s)
  intro x hx hxt
  obtain ⟨hr, hs⟩ := hx.mp hxt
  apply WP.spec_mono (meets_ship_iff r s)
  intro y hy
  refine hy.mpr ⟨by subst hr; simp, fun z hz => ?_⟩
  rw [hs z hz]; simp

/-- Non-vacuity: a full record of observed results meets both levels; a
ship record with one carried result meets ship only; a record of unknown
level meets neither. -/
theorem meets_examples :
    meetsN .Full .Full [.Observed, .Observed] = true ∧
    meetsN .Ship .Full [.Observed, .Observed] = true ∧
    meetsN .Ship .Ship [.Observed, .Carried] = true ∧
    meetsN .Full .Ship [.Observed, .Carried] = false ∧
    meetsN .Full .Full [.Observed, .Carried] = false ∧
    meetsN .Ship .Ship [.Unknown] = false ∧
    meetsN .Ship .Unknown [] = false ∧ meetsN .Full .Unknown [] = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [meetsN, isObservedN, notUnknownN]

end Tauten.Kernel
