import Extracted.TautenProofInstances

/-!
# A stamped kernel action refuses a stamp bound to anything else (A5, #96)

`tauten_proof_instances::stamped::bump` takes a `Stamped` fact
(`#[evidence(.., stamped)]`) and acts only if the counter has the subject,
incarnation and revision the fact was checked at (`Stamped::verify`, which
calls the proved `stamp::verify`).

Proved here, over the translation (the macro's expansion, `tauten::origin`
and the kernel's `stamp` module, which the instance's translation includes):
* `check_mark`: a stamp minted by `check` carries the counter's own mark.
* `other_subject_refused`: a stamp minted for one counter is refused by
  another counter with a different identity, whatever their revisions are,
  and the other counter is left unchanged (#96).
* `other_incarnation_refused`: the same identity in another incarnation
  also refuses it, and is left unchanged.
* `stale_refused`: a stamp of the same counter and incarnation at another
  revision is refused and the counter is left unchanged.
* `fresh_accepted`: a stamp with the counter's own mark is accepted, and
  the revision advances by one (so the same stamp is stale afterwards).
* `exhausted_unchanged`: at the last revision the action returns an error
  and changes nothing.

This is the lemma shape a project proves for its own stamped kernel
actions. It is about this example's `Marked` implementation (and the macro's
generated mint); it does not say an adopter's `Marked` is right.
-/

open Aeneas Aeneas.Std Result
open tauten_proof_instances

namespace Tauten.Instances

/-- The mark `Counter`'s `Marked` implementation produces. -/
def counterMark (c : stamped.Counter) : tauten_check_kernel.stamp.Mark :=
  { subject := c.id, incarnation := c.incarnation, revision := c.revision }

abbrev Stamp :=
  tauten.origin.Stamped stamped.__tauten_evidence_belowlimit.BelowLimit stamped.Counter

/-- A stamp minted by `check` carries the counter's own mark. -/
theorem check_mark (c : stamped.Counter) (st : Stamp)
    (h : stamped.check c = ok (some st)) : st.mark = counterMark c := by
  unfold stamped.check at h
  split at h
  · simp [stamped.__tauten_evidence_belowlimit.BelowLimit.mint_stamped,
      stamped.Counter.Insts.TautenOriginMarked.mark, tauten.origin.Stamped.__mint] at h
    subst h
    rfl
  · simp at h

theorem other_subject_refused (c d : stamped.Counter) (st : Stamp)
    (h : stamped.check c = ok (some st)) (hne : c.id ≠ d.id) :
    stamped.bump d st = ok (core.result.Result.Err
      (stamped.BumpError.Refused tauten.origin.Refused.OtherSubject), d) := by
  have hm := check_mark c st h
  have hv : ¬ c.id.val = d.id.val := fun e => hne (by scalar_tac)
  simp [stamped.bump, tauten.origin.Stamped.verify, hm, counterMark,
    stamped.Counter.Insts.TautenOriginMarked.mark,
    tauten_check_kernel.stamp.verify, hv]

theorem other_incarnation_refused (c d : stamped.Counter) (st : Stamp)
    (h : stamped.check c = ok (some st)) (hid : c.id = d.id)
    (hne : c.incarnation ≠ d.incarnation) :
    stamped.bump d st = ok (core.result.Result.Err
      (stamped.BumpError.Refused tauten.origin.Refused.OtherIncarnation), d) := by
  have hm := check_mark c st h
  have hv : ¬ c.incarnation.val = d.incarnation.val := fun e => hne (by scalar_tac)
  have hid' : c.id.val = d.id.val := by scalar_tac
  simp [stamped.bump, tauten.origin.Stamped.verify, hm, counterMark,
    stamped.Counter.Insts.TautenOriginMarked.mark,
    tauten_check_kernel.stamp.verify, hid', hv]

theorem stale_refused (c : stamped.Counter) (st : Stamp)
    (hs : st.mark.subject = c.id) (hi : st.mark.incarnation = c.incarnation)
    (h : st.mark.revision ≠ c.revision) :
    stamped.bump c st = ok (core.result.Result.Err
      (stamped.BumpError.Refused tauten.origin.Refused.Stale), c) := by
  have h' : ¬ st.mark.revision.val = c.revision.val := fun e => h (by scalar_tac)
  have hs' : st.mark.subject.val = c.id.val := by scalar_tac
  have hi' : st.mark.incarnation.val = c.incarnation.val := by scalar_tac
  simp [stamped.bump, tauten.origin.Stamped.verify,
    stamped.Counter.Insts.TautenOriginMarked.mark,
    tauten_check_kernel.stamp.verify, hs', hi', h']

/-- The instance's copy of `advance`: the next revision when it fits. -/
theorem advance_fits (r : Std.U64) (h : r.val < U64.max) :
    ∃ r', tauten_check_kernel.stamp.advance r = ok (some r') ∧ r'.val = r.val + 1 := by
  have hb := U64.checked_add_bv_spec r 1#u64
  unfold tauten_check_kernel.stamp.advance
  cases hc : U64.checked_add r 1#u64 with
  | none => simp_all; omega
  | some c => exact ⟨c, by simp_all, by simp_all⟩

/-- ... and nothing at the last revision. -/
theorem advance_exhausted (r : Std.U64) (h : r.val = U64.max) :
    tauten_check_kernel.stamp.advance r = ok none := by
  have hb := U64.checked_add_bv_spec r 1#u64
  unfold tauten_check_kernel.stamp.advance
  cases hc : U64.checked_add r 1#u64 with
  | none => simp
  | some c => simp_all

theorem fresh_accepted (c : stamped.Counter) (st : Stamp)
    (h : st.mark = counterMark c) (hroom : c.revision.val < U64.max) :
    stamped.bump c st ⦃ r => r.1 = core.result.Result.Ok () ∧
      r.2.revision.val = c.revision.val + 1 ⦄ := by
  obtain ⟨n, hn, hv⟩ := advance_fits c.revision hroom
  simp [stamped.bump, tauten.origin.Stamped.verify, h, counterMark,
    stamped.Counter.Insts.TautenOriginMarked.mark, tauten_check_kernel.stamp.verify,
    tauten.origin.Evidence.__mint, tauten.origin.Evidence.redeem, hn,
    stamped.__tauten_evidence_belowlimit.BelowLimit.impl.value, lift, hv]

theorem exhausted_unchanged (c : stamped.Counter) (st : Stamp)
    (h : st.mark = counterMark c) (hmax : c.revision.val = U64.max) :
    stamped.bump c st = ok (core.result.Result.Err stamped.BumpError.Exhausted, c) := by
  simp [stamped.bump, tauten.origin.Stamped.verify, h, counterMark,
    stamped.Counter.Insts.TautenOriginMarked.mark, tauten_check_kernel.stamp.verify,
    tauten.origin.Evidence.__mint, tauten.origin.Evidence.redeem,
    advance_exhausted c.revision hmax]

end Tauten.Instances
