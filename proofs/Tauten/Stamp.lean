import Extracted.TautenCheckKernel

/-!
# What a stamp is bound to (`tauten_check_kernel::stamp`)

A stamp records a mark (subject, incarnation, revision) and is accepted
only by a subject whose mark is equal in all three fields.

Proved here, over the extracted functions:
* `verify_spec`: the full case table, in field order; never fails.
* `current_iff`: `Current` exactly when the three fields are equal.
* `other_subject_refused` (#96 as a theorem), `other_incarnation_refused`
  and `stale_refused`: a different subject, incarnation or revision is
  never `Current`, whatever the other two fields are.
* `verify_refl`: an unchanged subject is accepted (non-vacuity).
* `advance_strict`, `advance_none_iff`: `advance` increases the revision
  and is exhausted exactly at `u64::MAX`; it never wraps.
* `advanced_is_stale`: the stamp a change leaves behind is refused.

Not proved: that a project's implementation of `Marked` gives distinct
subjects distinct identities, or changes the revision on every change
(the producer contract in `tauten::origin::Marked`).
-/

open Aeneas Aeneas.Std Result
open tauten_check_kernel

namespace Tauten.Kernel

/-- The verdict as a pure function: the first difference, in field order. -/
def stampVerdictN (m n : stamp.Mark) : stamp.Verdict :=
  if m.subject ≠ n.subject then .OtherSubject
  else if m.incarnation ≠ n.incarnation then .OtherIncarnation
  else if m.revision ≠ n.revision then .Stale
  else .Current

theorem verify_spec (m n : stamp.Mark) :
    stamp.verify m n ⦃ r => r = stampVerdictN m n ⦄ := by
  unfold stamp.verify stampVerdictN
  by_cases h1 : m.subject = n.subject <;> by_cases h2 : m.incarnation = n.incarnation <;>
    by_cases h3 : m.revision = n.revision <;> simp [h1, h2, h3]

/-- `Current` exactly when the three fields are equal. -/
theorem current_iff (m n : stamp.Mark) :
    stamp.verify m n ⦃ r => (r = stamp.Verdict.Current ↔
      m.subject = n.subject ∧ m.incarnation = n.incarnation ∧ m.revision = n.revision) ⦄ := by
  unfold stamp.verify
  by_cases h1 : m.subject = n.subject <;> by_cases h2 : m.incarnation = n.incarnation <;>
    by_cases h3 : m.revision = n.revision <;> simp [h1, h2, h3]

/-- A stamp minted for another subject is never accepted, whatever the
incarnations and revisions are (#96). -/
theorem other_subject_refused (m n : stamp.Mark) (h : m.subject ≠ n.subject) :
    stamp.verify m n ⦃ r => r ≠ stamp.Verdict.Current ⦄ := by
  simp [stamp.verify, h]

/-- The same subject in another incarnation is never accepted, also when
the revisions are equal: a recreated or restored subject does not accept
an old stamp by reusing a revision. -/
theorem other_incarnation_refused (m n : stamp.Mark) (hs : m.subject = n.subject)
    (h : m.incarnation ≠ n.incarnation) :
    stamp.verify m n ⦃ r => r ≠ stamp.Verdict.Current ⦄ := by
  simp [stamp.verify, hs, h]

/-- A different revision is never accepted. -/
theorem stale_refused (m n : stamp.Mark) (h : m.revision ≠ n.revision) :
    stamp.verify m n ⦃ r => r ≠ stamp.Verdict.Current ⦄ := by
  unfold stamp.verify
  by_cases h1 : m.subject = n.subject <;> by_cases h2 : m.incarnation = n.incarnation <;>
    simp [h1, h2, h]

/-- An unchanged subject is accepted. -/
theorem verify_refl (m : stamp.Mark) :
    stamp.verify m m = ok stamp.Verdict.Current := by
  simp [stamp.verify]

/-- `advance` is `checked_add 1`: the sum when it fits, nothing when not. -/
theorem advance_cases (r : Std.U64) :
    (∃ r', stamp.advance r = ok (some r') ∧ r'.val = r.val + 1 ∧ r.val + 1 ≤ U64.max) ∨
    (stamp.advance r = ok none ∧ U64.max < r.val + 1) := by
  have h := U64.checked_add_bv_spec r 1#u64
  unfold stamp.advance
  cases hc : U64.checked_add r 1#u64 with
  | none => right; simp_all
  | some c => left; simp_all

/-- A revision produced by `advance` is larger: it has not been used before
in the incarnation. -/
theorem advance_strict (r r' : Std.U64) (h : stamp.advance r = ok (some r')) :
    r.val < r'.val := by
  rcases advance_cases r with ⟨c, hc, hv, _⟩ | ⟨hc, _⟩
  · rw [hc] at h
    simp at h
    subst h
    omega
  · rw [hc] at h
    simp at h

/-- Exhaustion is a value, never a wrap: `advance` is `none` exactly at
`u64::MAX`. -/
theorem advance_none_iff (r : Std.U64) :
    stamp.advance r = ok none ↔ r.val = U64.max := by
  have hr : r.val ≤ U64.max := by scalar_tac
  rcases advance_cases r with ⟨c, hc, hv, hle⟩ | ⟨hc, hlt⟩
  · rw [hc]
    constructor
    · intro h; simp at h
    · intro h; omega
  · rw [hc]
    constructor
    · intro _; omega
    · intro _; rfl

/-- The stamp a change leaves behind is refused as stale. -/
theorem advanced_is_stale (n : stamp.Mark) (r' : Std.U64)
    (h : stamp.advance n.revision = ok (some r')) :
    stamp.verify n { n with revision := r' } = ok stamp.Verdict.Stale := by
  have hlt := advance_strict n.revision r' h
  have hne : n.revision ≠ r' := by
    intro e; rw [e] at hlt; exact Nat.lt_irrefl _ hlt
  simp [stamp.verify, hne]

end Tauten.Kernel
