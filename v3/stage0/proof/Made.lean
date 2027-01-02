import Sorted
/-! The constructors, and what is true of every value that one of them made. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict hashes coverage

theorem constructors : Constructors := by
  refine ⟨checked_is_sorted, fun c => ?_, fun h c jobs => ?_⟩
  · simp only [Coverage.checked, is_empty_eq, bind_ok, decide_eq_true_eq]; split <;> rfl
  · simp only [Plan.checked, distinct_eq, bind_ok, deref_val, decide_eq_true_eq]; split <;> rfl

def Covers : Evidence → Prop
  | .Held c _ _ => ¬ Empty c
  | _ => True
def Asks : Minimum → Prop
  | .Need c _ _ => ¬ Empty c
  | _ => True
def Sorted : Evidence → Prop
  | .Held c _ a => Rising a.val ∧ match c with | .Replayed runs => Rising runs.val | _ => True
  | _ => True
theorem MadeSet.rises {s : Hashes} (h : MadeSet s) : Rising s.val := by
  obtain ⟨l, h⟩ := h; rw [checked_is_sorted] at h; split at h <;> simp_all
theorem MadeCover.same {c : Coverage} (h : MadeCover c) : ¬ Empty c ∧ ∀ runs, c = .Replayed runs → MadeSet runs := by
  obtain ⟨p, s, h⟩ := h; rw [constructors.2.1] at h
  split at h <;> simp only [ok.injEq, reduceCtorEq, Option.some.injEq] at h
  subst h; exact ⟨by assumption, s⟩
theorem MadeCover.covers {c : Coverage} (h : MadeCover c) : ¬ Empty c := h.same.1
theorem MadeEvidence.covers {e : Evidence} (h : MadeEvidence e) : Covers e := by
  cases e with | Refuted w => trivial | Held c b a => exact (h _ _ _ rfl).1.covers
theorem MadeEvidence.sorted {e : Evidence} (h : MadeEvidence e) : Sorted e := by
  cases e with
  | Refuted w => trivial
  | Held c b a =>
    obtain ⟨hc, ha⟩ := h _ _ _ rfl
    refine ⟨ha.rises, ?_⟩; cases c <;> first | trivial | exact (hc.same.2 _ rfl).rises
theorem MadeMinimum.asks {m : Minimum} (h : MadeMinimum m) : Asks m := by
  cases m with | Need c b a => exact (h _ _ _ rfl).1.covers | _ => trivial
theorem MadePlan.same {plan : Plan} (h : MadePlan plan) :
    (plan.jobs.val.map (·.job)).Nodup ∧ ∀ p ∈ plan.jobs.val, MadeCover p.grant.cover ∧ MadeSet p.grant.assumes := by
  obtain ⟨_, _, jobs, g, h⟩ := h; rw [constructors.2.2] at h
  split at h <;> simp only [ok.injEq, reduceCtorEq, Option.some.injEq] at h
  subst h; exact ⟨by assumption, g⟩
theorem MadePlan.grants {plan : Plan} (h : MadePlan plan) : ∀ p ∈ plan.jobs.val, MadeCover p.grant.cover ∧ MadeSet p.grant.assumes := h.same.2
end translated
