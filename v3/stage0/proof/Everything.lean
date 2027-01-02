import Equal
import Reasons
/-! The rest of `Everything`, and the theorem that the crate has all of it. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace translated
open scoped Classical
open core.slice.iter verdict hashes coverage

theorem validate_is_valid : ValidateIsValid := by
  intro n plan f made shows
  obtain ⟨r, h, i, fails⟩ := validate_eq plan f
  exact ⟨r, h, i.trans (valid_iff made shows).symm, fails⟩
theorem unchecked_is_exact : UncheckedIsExact := by
  intro n about ha functions owed
  let keep (f : Hash256) : Prop := ∀ o ∈ owed.val, ¬ (o.claim.subject = f ∧ o.minimum ≠ .Waived)
  obtain ⟨out, h, e⟩ := loop_push (fun (iter1, out1) => unchecked_loop.body owed iter1 out1) id (fun f => if keep f then some f else none)
    (by intro it it' red h; simp [unchecked_loop.body, h])
    (by
      intro it it' x red h
      simp only [unchecked_loop.body, h, bind_ok, owes_nothing_eq, decide_eq_true_eq]
      by_cases k : keep x
      · rw [ite_eq_left k]; exact ite_eq_left k
      · rw [ite_eq_right k]; exact ite_eq_right k)
    functions 0 (alloc.vec.Vec.new Hash256) (by simp)
  refine ⟨out, by simpa only [unchecked, slice_iter, bind_ok, unchecked_loop, id] using h, ?_⟩
  have k : ∀ f, ((owed.val.map (obOf n)).all fun o => about o.1 != n.hash f || decide (o.2 = .waived)) = true ↔ keep f := by
    intro f
    simp only [List.all_map, List.all_eq_true, Function.comp, obOf, ha, Bool.or_eq_true, bne_iff_ne, ne_eq, n.hash_inj.eq_iff, decide_eq_true_eq, minimum_waived, keep]
    grind
  rw [e]; unfold Spec3.Judge.unchecked
  simp only [alloc.vec.Vec.new, List.drop_zero]
  induction functions.val with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons, List.filter_cons, List.filterMap_cons]
    by_cases h : keep f
    · rw [ite_eq_left h, ite_eq_left ((k f).2 h)]; simpa using ih
    · rw [ite_eq_right h, ite_eq_right (mt (k f).1 h)]; simpa using ih
theorem compares : Compares := by
  refine fun n => ⟨fun a b ha hb => ⟨_, includes_eq a b, ?_⟩, fun e m he hm => ⟨_, meets_eq e m, ?_⟩⟩
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact (cov_le ha.covers hb.covers).symm
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact (meets_same he.covers hm.asks).symm
theorem find_one {jobs : List Planned} (d : (jobs.map (·.job)).Nodup) {p} (hp : p ∈ jobs) : jobs.find? (fun q => q.job = p.job) = some p := by
  induction jobs with
  | nil => cases hp
  | cons q l ih =>
    simp only [List.map_cons, List.nodup_cons] at d
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · have : q.job ≠ p.job := fun e => d.1 (e ▸ List.mem_map_of_mem hp)
      simpa [this] using ih d.2 hp
theorem entries_hold : EntriesHold := by
  intro n plan made p hp
  have at' := find_one made.same.1 hp
  simp only [runOf, entry_of, at', Option.map_some, Option.getD_some, and_self]
theorem accessors : Accessors := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
/-- **The crate has all of it.** -/
theorem everything : Everything :=
  ⟨verdict_is_the_judge, lasts_from_green, validate_is_valid, verdict_says_why, unchecked_is_exact, compares, constructors, entries_hold, accessors⟩
end translated
