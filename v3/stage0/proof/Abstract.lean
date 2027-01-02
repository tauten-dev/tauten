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
theorem vec_eq {T : Type} (inst : core.cmp.PartialEq T T) (hi : ∀ a b, inst.eq a b = ok (decide (a = b))) (a b : alloc.vec.Vec T) :
    alloc.vec.partial_eq.PartialEqVec.eq inst a b = ok (decide (a = b)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rename_i h
    rw [allM_zip _ (fun x y => hi x y) _ _ (by simpa using h)]
    simp [alloc.vec.Vec.ext_iff]
  · rename_i h
    have : a ≠ b := fun e => h (by simp [e])
    simp [this]
@[simp] theorem hash_eq (a b) : hashes.Hash256.Insts.CoreCmpPartialEqHash256.eq a b = ok (decide (a = b)) := array_eq a b
@[simp] theorem run_eq (a b) : run.RunId.Insts.CoreCmpPartialEqRunId.eq a b = ok (decide (a = b)) := array_eq a b
@[simp] theorem hashes_eq (a b) : hashes.Hashes.Insts.CoreCmpPartialEqHashes.eq a b = ok (decide (a = b)) :=
  (vec_eq hashes.Hash256.Insts.CoreCmpPartialEqHash256 (fun x y => (hash_eq x y).trans (by congr)) a b).trans (by congr)
@[simp] theorem claim_eq (a b) : verdict.ClaimId.Insts.CoreCmpPartialEqClaimId.eq a b = ok (decide (a = b)) := by
  cases a; cases b
  simp [verdict.ClaimId.Insts.CoreCmpPartialEqClaimId.eq]; grind
@[simp] theorem issuer_eq (a b) : verdict.Issuer.Insts.CoreCmpPartialEqIssuer.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Issuer.Insts.CoreCmpPartialEqIssuer.eq, verdict.Issuer.read_discriminant]
@[simp] theorem base_eq (a b) : verdict.Base.Insts.CoreCmpPartialEqBase.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Base.Insts.CoreCmpPartialEqBase.eq, verdict.Base.read_discriminant]
@[simp] theorem purpose_eq (a b) : verdict.Purpose.Insts.CoreCmpPartialEqPurpose.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Purpose.Insts.CoreCmpPartialEqPurpose.eq, verdict.Purpose.read_discriminant]
@[simp] theorem points_eq (a b) : coverage.Points.Insts.CoreCmpPartialEqPoints.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [coverage.Points.Insts.CoreCmpPartialEqPoints.eq, coverage.Points.read_discriminant, lift, core.cmp.impls.PartialEqU64.eq, UScalar.eq_equiv] <;> grind
@[simp] theorem coverage_eq (a b) : coverage.Coverage.Insts.CoreCmpPartialEqCoverage.eq a b = ok (decide (a = b)) := points_eq a b
@[simp] theorem evidence_eq (a b) : verdict.Evidence.Insts.CoreCmpPartialEqEvidence.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Evidence.Insts.CoreCmpPartialEqEvidence.eq, verdict.Evidence.read_discriminant,
    vec_eq core.cmp.PartialEqU8 (fun x y => by simp [core.cmp.impls.PartialEqU8.eq, UScalar.eq_equiv])] <;> grind
@[simp] theorem minimum_eq (a b) : verdict.Minimum.Insts.CoreCmpPartialEqMinimum.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [verdict.Minimum.Insts.CoreCmpPartialEqMinimum.eq, verdict.Minimum.read_discriminant,
    vec_eq verdict.Base.Insts.CoreCmpPartialEqBase (fun x y => by simp)] <;> grind
@[simp] theorem job_eq (a b) : verdict.Job.Insts.CoreCmpPartialEqJob.eq a b = ok (decide (a = b)) := by
  cases a; cases b; simp [verdict.Job.Insts.CoreCmpPartialEqJob.eq]; grind
@[simp] theorem record_eq (a b) : verdict.Record.Insts.CoreCmpPartialEqRecord.eq a b = ok (decide (a = b)) := by
  cases a; cases b; simp [verdict.Record.Insts.CoreCmpPartialEqRecord.eq]; grind

@[simp] theorem list_val (s : hashes.Hashes) : hashes.Hashes.list s = ok (alloc.vec.Vec.deref s) := rfl

@[simp] theorem hash_clone (a) : hashes.Hash256.Insts.CoreCloneClone.clone a = ok a := by
  simp [hashes.Hash256.Insts.CoreCloneClone.clone]
@[simp] theorem claim_clone (a) : verdict.ClaimId.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.ClaimId.Insts.CoreCloneClone.clone]
@[simp] theorem issuer_clone (a) : verdict.Issuer.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.Issuer.Insts.CoreCloneClone.clone]
@[simp] theorem purpose_clone (a) : verdict.Purpose.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.Purpose.Insts.CoreCloneClone.clone]
@[simp] theorem job_clone (a) : verdict.Job.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.Job.Insts.CoreCloneClone.clone, lift]
@[simp] theorem error_clone (a) : verdict.RunError.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.RunError.Insts.CoreCloneClone.clone]
theorem ok_of {T : Type} {m : Result T} {p : T → Prop} (h : WP.spec m p) : ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis e k => exact ((WP.spec_vis e k).1 h).elim
  | div => exact (WP.spec_div.1 h).elim
theorem vec_clone {T : Type} (inst : core.clone.Clone T) (hi : ∀ a, inst.clone a = ok a) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨_, h, rfl⟩ := ok_of (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => hi x)
  simp [alloc.vec.CloneVec.clone, h]
@[simp] theorem hashes_clone (a) : hashes.Hashes.Insts.CoreCloneClone.clone a = ok a := by
  simp [hashes.Hashes.Insts.CoreCloneClone.clone, vec_clone hashes.Hash256.Insts.CoreCloneClone hash_clone]
@[simp] theorem points_clone (a) : coverage.Points.Insts.CoreCloneClone.clone a = ok a := by
  cases a <;> simp [coverage.Points.Insts.CoreCloneClone.clone, lift]
@[simp] theorem coverage_clone (a) : coverage.Coverage.Insts.CoreCloneClone.clone a = ok a := by
  simp [coverage.Coverage.Insts.CoreCloneClone.clone]
@[simp] theorem base_clone (a) : verdict.Base.Insts.CoreCloneClone.clone a = ok a := by
  cases a <;> simp [verdict.Base.Insts.CoreCloneClone.clone]
@[simp] theorem evidence_clone (a) : verdict.Evidence.Insts.CoreCloneClone.clone a = ok a := by
  cases a <;> simp [verdict.Evidence.Insts.CoreCloneClone.clone, vec_clone core.clone.CloneU8 (fun x => by simp [core.clone.impls.CloneU8.clone])]
@[simp] theorem record_clone (a) : verdict.Record.Insts.CoreCloneClone.clone a = ok a := by
  simp [verdict.Record.Insts.CoreCloneClone.clone]
end translated
