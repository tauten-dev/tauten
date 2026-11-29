import Extracted.TautenCheckKernel
import Tauten.Control

/-!
# Proof subsumption (`tauten_check_kernel::subsume`, P5)

`cargo tauten check` calls the extracted `subsumes` for every TAU-N001
(arithmetic) and TAU-P003 (indexing) finding that lies inside a function
with a claim in a project's `proofs/claims.toml`. A subsumed finding is
reported as "subsumed by proof <theorem>" instead of as an error.

`standing` (check-time freshness, RFC 2026-11-28) splits a site that is not
subsumed into `Owed` (it would be subsumed if its claim's record were fresh:
the site is an error only for TAU-R003) and `Open`. `any_stale` says whether
some claim's record is stale.

Trusted, not proved (`docs/proofs/README.md`, `proofs/TRUST.md`): that the
shell finds the enclosing function correctly, computes `fresh` from the
fingerprint recorded by `cargo tauten proofs`, and sets `proved` only for
a recorded `proved` outcome whose claim has a total no-failure theorem.
-/

open Aeneas Aeneas.Std Result
open tauten_check_kernel

namespace Tauten.Kernel

/-- The kernel tier. -/
def isKernelTier : tiers.Tier → Bool
  | .Kernel => true
  | .Core => false
  | .Edge => false

/-- The findings a proof can subsume: arithmetic (TAU-N001) and indexing
(TAU-P003). -/
def isPanicFinding : subsume.Finding → Bool
  | .Arithmetic => true
  | .Indexing => true
  | .Other => false

/-- A finding is subsumed iff the crate is a kernel crate, the finding is
about arithmetic or indexing, the claim lists its rule, the claim is proved
and the proof is for the current source. Never fails. -/
theorem subsumes_spec (t : tiers.Tier) (f : subsume.Finding) (listed proved fresh : Bool) :
    subsume.subsumes t f listed proved fresh =
      ok (isKernelTier t && isPanicFinding f && listed && proved && fresh) := by
  cases t <;> cases f <;> cases listed <;> cases proved <;> cases fresh <;>
    simp [subsume.subsumes, isKernelTier, isPanicFinding]

/-- A proof recorded for another source never subsumes a finding. -/
theorem stale_proof_never_subsumes (t : tiers.Tier) (f : subsume.Finding) (listed proved : Bool) :
    subsume.subsumes t f listed proved false = ok false := by
  cases t <;> cases f <;> cases listed <;> cases proved <;> simp [subsume.subsumes]

/-- Outside kernel crates nothing is subsumed. -/
theorem subsumes_only_in_kernel (f : subsume.Finding) (listed proved fresh : Bool) :
    subsume.subsumes .Core f listed proved fresh = ok false ∧
    subsume.subsumes .Edge f listed proved fresh = ok false := by
  cases f <;> cases listed <;> cases proved <;> cases fresh <;> simp [subsume.subsumes]

/-- Only arithmetic and indexing findings are subsumed; and they are, when
everything else holds (non-vacuity). -/
theorem subsumes_only_arithmetic_and_indexing (t : tiers.Tier) (listed proved fresh : Bool) :
    subsume.subsumes t .Other listed proved fresh = ok false ∧
    subsume.subsumes .Kernel .Arithmetic true true true = ok true ∧
    subsume.subsumes .Kernel .Indexing true true true = ok true := by
  cases t <;> cases listed <;> cases proved <;> cases fresh <;> simp [subsume.subsumes]

/-! ## Standing of a site, and a stale record (TAU-R003) -/

/-- The site could be subsumed: kernel crate, arithmetic or indexing, listed,
proved (whatever the record's freshness). -/
def eligible (t : tiers.Tier) (f : subsume.Finding) (listed proved : Bool) : Bool :=
  isKernelTier t && isPanicFinding f && listed && proved

/-- The full case table. Never fails. -/
theorem standing_spec (t : tiers.Tier) (f : subsume.Finding) (listed proved fresh : Bool) :
    subsume.standing t f listed proved fresh =
      ok (if eligible t f listed proved then
            (if fresh then subsume.Standing.Subsumed else subsume.Standing.Owed)
          else subsume.Standing.Open) := by
  cases t <;> cases f <;> cases listed <;> cases proved <;> cases fresh <;>
    simp [subsume.standing, subsume.subsumes, eligible, isKernelTier, isPanicFinding]

/-- `Subsumed` is exactly the existing `subsumes`. -/
theorem standing_subsumed_iff_subsumes (t : tiers.Tier) (f : subsume.Finding)
    (listed proved fresh : Bool) :
    subsume.standing t f listed proved fresh = ok subsume.Standing.Subsumed ↔
      subsume.subsumes t f listed proved fresh = ok true := by
  cases t <;> cases f <;> cases listed <;> cases proved <;> cases fresh <;>
    simp [subsume.standing, subsume.subsumes]

/-- A site is owed exactly when it is in a kernel crate, is arithmetic or
indexing, is listed by a proved claim, and the record is not fresh. -/
theorem owed_iff (t : tiers.Tier) (f : subsume.Finding) (listed proved fresh : Bool) :
    subsume.standing t f listed proved fresh = ok subsume.Standing.Owed ↔
      (isKernelTier t = true ∧ isPanicFinding f = true ∧ listed = true ∧ proved = true ∧
        fresh = false) := by
  cases t <;> cases f <;> cases listed <;> cases proved <;> cases fresh <;>
    simp [subsume.standing, subsume.subsumes, isKernelTier, isPanicFinding]

/-- A site whose claim is unlisted or unproved is never hidden as owed: it
stays open, whatever the record. -/
theorem unproved_never_owed (t : tiers.Tier) (f : subsume.Finding) (listed proved fresh : Bool)
    (h : proved = false ∨ listed = false) :
    subsume.standing t f listed proved fresh = ok subsume.Standing.Open := by
  rcases h with rfl | rfl <;>
    cases t <;> cases f <;> cases listed <;> cases proved <;> cases fresh <;>
    simp_all [subsume.standing, subsume.subsumes]

/-- An owed site is not subsumed. -/
theorem owed_never_subsumed (t : tiers.Tier) (f : subsume.Finding) (listed proved fresh : Bool)
    (h : subsume.standing t f listed proved fresh = ok subsume.Standing.Owed) :
    subsume.subsumes t f listed proved fresh = ok false := by
  cases t <;> cases f <;> cases listed <;> cases proved <;> cases fresh <;>
    simp_all [subsume.standing, subsume.subsumes]

/-- Some claim is stale exactly when some verdict is `false`; no claims, no
stale claim. -/
theorem any_stale_iff (fresh : Slice Bool) :
    subsume.any_stale fresh ⦃ r => (r = true ↔ ∃ x ∈ fresh.val, x = false) ⦄ := by
  unfold subsume.any_stale subsume.any_stale_loop
  apply WP.spec_mono (fold_loop fresh (fun a x => a || !x) _ ?_ ?_ false 0#usize (by simp))
  · intro r hr
    rw [hr, foldl_or]
    simp
  · intro s i h
    have hlt : i < Slice.len fresh := by scalar_tac
    simp only [subsume.any_stale_loop.body, hlt, ite_true, get_ok fresh i h, bind_ok, lift]
    cases s <;> simp
  · intro s i h
    have hlt : ¬ i < Slice.len fresh := by scalar_tac
    simp only [subsume.any_stale_loop.body, hlt, ite_false, WP.spec_ok]

end Tauten.Kernel
