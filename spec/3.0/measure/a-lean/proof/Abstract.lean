import Translated.Funs
/-! Equality and copying, as derived in Rust, are equality and the identity. -/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical

theorem allM_zip {T : Type} (f : T × T → Result Bool) (hf : ∀ a b, f (a, b) = ok (decide (a = b))) :
    ∀ l m : List T, l.length = m.length → List.allM f (l.zip m) = ok (decide (l = m))
  | [], [], _ => by simp [pure]
  | a :: l, b :: m, h => by
    have ih := allM_zip f hf l m (by simpa using h)
    by_cases e : a = b <;> simp [hf, e, ih, pure]
theorem array_eq {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have h : a.val.length = b.val.length := by rw [a.property, b.property]
  unfold core.array.equality.PartialEqArray.eq
  rw [ite_eq_left (by simp), allM_zip _ (fun x y => by simp [core.cmp.impls.PartialEqU8.ne, UScalar.eq_equiv]) _ _ h]
  simp only [ok.injEq, decide_eq_decide]
  exact (Array.eq_iff a b).symm
theorem vec_eq (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rename_i h
    rw [allM_zip _ (fun x y => by simp [core.cmp.impls.PartialEqU8.eq, UScalar.eq_equiv]) _ _ (by simpa using h)]
    simp [alloc.vec.Vec.ext_iff]
  · rename_i h
    have : a ≠ b := fun e => h (by simp [e])
    simp [this]

@[simp] theorem hash_eq (a b) : verdict.Hash256.Insts.CoreCmpPartialEqHash256.eq a b = ok (decide (a = b)) := array_eq a b
@[simp] theorem run_eq (a b) : program.RunId.Insts.CoreCmpPartialEqRunId.eq a b = ok (decide (a = b)) := array_eq a b
@[simp] theorem string_eq (a b) : alloc.string.String.Insts.CoreCmpPartialEqString.eq a b = ok (decide (a = b)) := rfl
@[simp] theorem set_eq {T A : Type} (i j) (a b : alloc.collections.btree.set.BTreeSet T A) :
    alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq i j a b = ok (decide (a = b)) := by
  cases a; cases b; simp [alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq]
@[simp] theorem claim_eq (a b) : verdict.ClaimId.Insts.CoreCmpPartialEqClaimId.eq a b = ok (decide (a = b)) := by
  cases a; cases b
  simp [verdict.ClaimId.Insts.CoreCmpPartialEqClaimId.eq]; grind
@[simp] theorem issuer_eq (a b) : verdict.Issuer.Insts.CoreCmpPartialEqIssuer.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Issuer.Insts.CoreCmpPartialEqIssuer.eq, verdict.Issuer.read_discriminant]
@[simp] theorem base_eq (a b) : verdict.Base.Insts.CoreCmpPartialEqBase.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Base.Insts.CoreCmpPartialEqBase.eq, verdict.Base.read_discriminant]
@[simp] theorem purpose_eq (a b) : verdict.Purpose.Insts.CoreCmpPartialEqPurpose.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Purpose.Insts.CoreCmpPartialEqPurpose.eq, verdict.Purpose.read_discriminant]
@[simp] theorem coverage_eq (a b) : verdict.Coverage.Insts.CoreCmpPartialEqCoverage.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [verdict.Coverage.Insts.CoreCmpPartialEqCoverage.eq, verdict.Coverage.read_discriminant, lift, core.cmp.impls.PartialEqU64.eq, UScalar.eq_equiv] <;> grind
@[simp] theorem evidence_eq (a b) : verdict.Evidence.Insts.CoreCmpPartialEqEvidence.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Evidence.Insts.CoreCmpPartialEqEvidence.eq, verdict.Evidence.read_discriminant, vec_eq] <;> grind
@[simp] theorem minimum_eq (a b) : verdict.Minimum.Insts.CoreCmpPartialEqMinimum.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Minimum.Insts.CoreCmpPartialEqMinimum.eq, verdict.Minimum.read_discriminant] <;> grind
@[simp] theorem job_eq (a b) : verdict.Job.Insts.CoreCmpPartialEqJob.eq a b = ok (decide (a = b)) := by
  cases a; cases b; simp [verdict.Job.Insts.CoreCmpPartialEqJob.eq]; grind
@[simp] theorem record_eq (a b) : verdict.Record.Insts.CoreCmpPartialEqRecord.eq a b = ok (decide (a = b)) := by
  cases a; cases b; simp [verdict.Record.Insts.CoreCmpPartialEqRecord.eq]; grind

@[simp] theorem hash_clone (a) : verdict.Hash256.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.Hash256.Insts.CoreCloneClone.clone]
@[simp] theorem claim_clone (a) : verdict.ClaimId.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.ClaimId.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone]
@[simp] theorem issuer_clone (a) : verdict.Issuer.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.Issuer.Insts.CoreCloneClone.clone]
@[simp] theorem purpose_clone (a) : verdict.Purpose.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.Purpose.Insts.CoreCloneClone.clone]
@[simp] theorem job_clone (a) : verdict.Job.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.Job.Insts.CoreCloneClone.clone, lift]
@[simp] theorem error_clone (a) : verdict.RunError.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.RunError.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone]
end translated
