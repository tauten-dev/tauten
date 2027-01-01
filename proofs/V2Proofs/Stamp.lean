import Extracted.TautenPoolKernel

/-!
# A stamp is accepted only by the cell that issued it (`#273`)

Proved over the Charon/Aeneas extraction of `stamp_verify` in
`crates/tauten-pool-kernel`, which `tauten::stamped::StateCell::commit` calls:
* `stamp_verify_iff`: `true` iff both the cell and the revision are equal.
* `stamp_other_cell_refused`: another cell's stamp is refused at every pair of
  revisions, equal ones included.
* `stamp_stale_rev_refused`: a stamp of another revision is refused.
* `stamp_only_issuer`: among cells with distinct identities, a stamp is accepted
  exactly by the cell that issued it, at the revision it was issued at. That
  identities are distinct is a hypothesis: the counter they come from is not
  extracted (`proofs/TRUST.md`).
-/

open Aeneas Aeneas.Std Result
open tauten_pool_kernel

namespace V2Proofs.Stamp

theorem stamp_verify_iff (expected_cell expected_rev stamp_cell stamp_rev : Std.U64) :
    stamp_verify expected_cell expected_rev stamp_cell stamp_rev ⦃ r =>
      r = true ↔ expected_cell = stamp_cell ∧ expected_rev = stamp_rev ⦄ := by
  unfold stamp_verify
  by_cases h : expected_cell = stamp_cell <;> simp [h, WP.spec_ok]

theorem stamp_other_cell_refused (expected_cell expected_rev stamp_cell stamp_rev : Std.U64)
    (h : expected_cell ≠ stamp_cell) :
    stamp_verify expected_cell expected_rev stamp_cell stamp_rev = ok false := by
  simp [stamp_verify, h]

theorem stamp_stale_rev_refused (expected_cell expected_rev stamp_cell stamp_rev : Std.U64)
    (h : expected_rev ≠ stamp_rev) :
    stamp_verify expected_cell expected_rev stamp_cell stamp_rev = ok false := by
  by_cases hc : expected_cell = stamp_cell <;> simp [stamp_verify, h, hc]

theorem stamp_only_issuer {Cell : Type} (identity : Cell → Std.U64)
    (distinct : ∀ a b, identity a = identity b → a = b)
    (issuer target : Cell) (issued now : Std.U64) :
    stamp_verify (identity target) now (identity issuer) issued = ok true ↔
      target = issuer ∧ now = issued := by
  constructor
  · intro h
    have hc : identity target = identity issuer := by
      by_contra hne
      rw [stamp_other_cell_refused _ _ _ _ hne] at h
      simp at h
    have hr : now = issued := by
      by_contra hne
      rw [stamp_stale_rev_refused _ _ _ _ hne] at h
      simp at h
    exact ⟨distinct _ _ hc, hr⟩
  · rintro ⟨rfl, rfl⟩
    simp [stamp_verify]

end V2Proofs.Stamp
