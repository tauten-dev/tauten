import V2Proofs.Analyzer

/-!
# Wrong versions of `propagate` that the theorems about it refuse (`#300`)

The calibration in `Audit.lean` replaces a function by a panic. Any theorem that says that the
function returns notices that, so it does not show that a theorem says enough (`#301`).
Here are wrong versions of `propagate` that do return. For each, a theorem shows that the claim
named in it is **false** of the wrong version, with an input on which it fails.

`claim% t of f` is the statement of the theorem `t` with `f` in the place of `propagate`. It is
read from `t` itself, so the two cannot drift apart.

**Work in progress, and not part of the build: `V2Proofs.lean` does not import this file.**
Two theorems end in `sorry` and prove nothing yet: `copy_direct` and `onePass_breaks_closed`.
Accepted by Lean: `empty_breaks_closed`, `empty_breaks_exact`, `cleared_breaks_spec`,
`cleared_breaks_exact`, `identity_breaks_closed`, `everything_breaks_sound`, and
`onePass_stops_short`, which is the main step of `onePass_breaks_closed`.
-/

open Aeneas Aeneas.Std Result
open tauten_analyzer_kernel

namespace V2Proofs.PropagateCalibration

open V2Proofs.Analyzer

open Lean Elab Term in
/-- The statement of a theorem about `propagate`, about another function. -/
elab "claim% " t:ident " of " f:ident : term => do
  let some (.thmInfo info) := (← getEnv).find? (← realizeGlobalConstNoOverloadWithInfo t)
    | throwErrorAt t "not a theorem"
  let f ← realizeGlobalConstNoOverloadWithInfo f
  unless info.type.getUsedConstants.contains ``propagate do
    throwErrorAt t "says nothing about `propagate`"
  return info.type.replace fun e => if e.isConstOf ``propagate then some (mkConst f) else none

abbrev Propagate := Slice Std.U32 → Slice Edge → Result (alloc.vec.Vec Std.U32)

def sameFor (x : Std.U32) (direct : Slice Std.U32) : alloc.vec.Vec Std.U32 :=
  { slice := .from (direct.val.map fun _ => x) (by simp) }

def empty : Propagate := fun _ _ => ok (alloc.vec.Vec.new Std.U32)
def cleared : Propagate := fun direct _ => ok (sameFor 0#u32 direct)
def everything : Propagate := fun direct _ => ok (sameFor 4294967295#u32 direct)
def identity : Propagate := fun direct _ => copy_masks direct
def onePass : Propagate := fun direct edges => do
  let effects ← copy_masks direct
  let (_, s) ← propagate_pass effects.slice edges
  ok { slice := s }

/-- Three nodes. Only the last has an effect. -/
def direct : Slice Std.U32 := .from [0#u32, 0#u32, 1#u32] (by simp; scalar_tac)
/-- 0 calls 1, and 1 calls 2. The edges are in the order in which one pass is not enough. -/
def chain : Slice Edge := .from [⟨0#usize, 1#usize⟩, ⟨1#usize, 2#usize⟩] (by simp; scalar_tac)


/-- After one pass over `chain`, node 0 still has no effect. -/
theorem onePass_stops_short :
    propagate_pass direct chain ⦃ r => ¬ hasEffect (at0 r.2.val 0) 0 ⦄ := by
  unfold propagate_pass propagate_pass_loop
  apply loop.spec_decr_nat
    (fun p : Slice Std.U32 × Bool × Std.Usize => 2 - p.2.2.val)
    (fun p : Slice Std.U32 × Bool × Std.Usize =>
      ¬ hasEffect (at0 p.1.val 0) 0 ∧ (p.2.2.val = 0 → p.1 = direct))
  · rintro ⟨cur, ch, k⟩ ⟨h0, hstart⟩
    unfold propagate_pass_loop.body
    dsimp only at h0 hstart ⊢
    split
    · rename_i hlt
      have hlen : chain.val.length = 2 := by simp [chain]
      have hlt' : k.val < chain.val.length := by scalar_tac
      have hk2 := usize_sat_add_one k (by scalar_tac)
      simp only [get_ok chain k hlt', bind_ok]
      have hstep :
          (do let (b, effects2) ← apply_edge cur chain.val[k.val]
              let b1 ← if b = true then ok true else ok ch
              ok (effects2, b1)) ⦃ p => ¬ hasEffect (at0 p.1.val 0) 0 ⦄ := by
        apply WP.spec_bind (apply_edge_sound cur chain.val[k.val])
        rintro ⟨b, cur1⟩ hsound
        have h1 : ¬ hasEffect (at0 cur1.val 0) 0 := by
          intro h
          rcases hsound 0 0 h with h | ⟨hfrom, _, hto⟩
          · exact h0 h
          · by_cases hk : k.val = 0
            · rw [hstart hk] at hto
              simp [hk, chain, direct, at0] at hto
              exact absurd hto (by decide)
            · have hk1 : k.val = 1 := by omega
              simp [hk1, chain] at hfrom
        cases b <;> simpa using h1
      apply WP.spec_bind hstep
      rintro ⟨eff1, ch1⟩ h1
      change (do let i2 ← lift (core.num.Usize.saturating_add k 1#usize)
                 ok (ControlFlow.cont (eff1, ch1, i2))) ⦃ _ ⦄
      simp only [lift, bind_ok, WP.spec_ok]
      exact ⟨⟨h1, fun h => by omega⟩, by omega⟩
    · simpa using h0
  · exact ⟨by simp [direct, at0]; decide, fun _ => rfl⟩

private theorem direct_val : direct.val = [0#u32, 0#u32, 1#u32] := by simp [direct]
private theorem chain_val : chain.val = [⟨0#usize, 1#usize⟩, ⟨1#usize, 2#usize⟩] := by simp [chain]

private theorem chain_starts_at_nodes : ∀ e ∈ chain.val, e.from.val < direct.val.length := by
  simp [chain_val, direct_val]

private theorem sameFor_val (x : Std.U32) (d : Slice Std.U32) :
    (sameFor x d).val = d.val.map fun _ => x := by
  show (Slice.from _ _).val = _
  simp

/-! ## What each wrong version breaks -/

theorem empty_breaks_closed : ¬ claim% propagate_closed of empty := by
  intro h
  have h := (WP.spec_ok _).mp (h direct chain)
  simp [direct_val] at h

theorem empty_breaks_exact : ¬ claim% propagate_exact of empty := by
  intro h
  obtain ⟨r, hr, hlen, _⟩ := h direct chain chain_starts_at_nodes
  cases Result.ok_injective hr
  simp [direct_val] at hlen

theorem cleared_breaks_spec : ¬ claim% propagate_spec of cleared := by
  intro h
  have h := ((WP.spec_ok _).mp (h direct chain)).2 2
  rw [sameFor_val] at h
  simp [direct_val, at0] at h
  exact absurd h (by unfold subMask; decide)

theorem cleared_breaks_exact : ¬ claim% propagate_exact of cleared := by
  intro h
  obtain ⟨r, hr, _, h⟩ := h direct chain chain_starts_at_nodes
  cases Result.ok_injective hr
  have h := (h 2 0).mpr ⟨2, .refl 2, by simp [direct_val, at0]; decide⟩
  rw [sameFor_val] at h
  simp [direct_val, at0] at h
  exact absurd h (by decide)

theorem identity_breaks_closed : ¬ claim% propagate_closed of identity := by
  intro h
  obtain ⟨r, hr, _, h⟩ := WP.spec_exists (WP.spec_and (copy_masks_spec direct) (h direct chain))
  have h := h ⟨1#usize, 2#usize⟩ (by simp [chain_val]) (by simp [hr, direct_val])
  simp [hr, direct_val, at0] at h
  exact absurd h (by unfold subMask; decide)

private theorem copy_direct : copy_masks direct = ok { slice := direct } := by
  sorry

theorem onePass_breaks_closed : ¬ claim% propagate_closed of onePass := by
  sorry

theorem everything_breaks_sound : ¬ claim% propagate_sound of everything := by
  intro h
  have h := (WP.spec_ok _).mp (h direct chain) 0 1
  rw [sameFor_val] at h
  obtain ⟨m, _, hm⟩ := h (by simp [direct_val, at0]; decide)
  rw [direct_val] at hm
  match m with
  | 0 | 1 | 2 => simp [at0] at hm; exact absurd hm (by decide)
  | m + 3 => simp [at0] at hm; exact absurd hm (by decide)

end V2Proofs.PropagateCalibration
