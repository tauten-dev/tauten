import Tauten.Control

/-!
# What a campaign of generated cases showed (`tauten_check_kernel::campaign`)

The playground runner reads each executed case into a `Case`; `seen` folds
a campaign into the `Seen` that one control is judged by, `keep` decides
whether a shrink candidate replaces the reproducer, and `calibrated` says
whether the required set has a negative control. Experimental (RFC
2026-11-27-executable-property-playground).

Proved here, over the extracted functions:
* `seen_pass_iff`: `Pass` exactly when some case passed and every case
  passed or was rejected.
* `seen_named_iff`: `FailNamed` exactly when some case failed the property
  and every case passed, was rejected or failed that property.
* `rejects_never_pass`: all rejected (or no cases) is `Empty`.
* `infrastructure_never_decides`: a timeout, a missing tool or a broken
  case makes the result neither `Pass` nor `FailNamed`.
* `keep_iff_same_property`, `infrastructure_aborts`: a shrink candidate is
  kept exactly when it fails the same property; infrastructure aborts.
* `calibrated_iff_some_negative`: calibrated exactly when some required
  control expects a failure.

Not proved: how a process result becomes a `Case`; whether the oracle states
the right law; Proptest's generation and shrinking.
-/

open Aeneas Aeneas.Std Result
open tauten_check_kernel

namespace Tauten.Kernel

/-! ## Models -/

def isTimeoutN : campaign.Case → Bool | .Timeout => true | _ => false
def isMissingN : campaign.Case → Bool | .ToolMissing => true | _ => false
def isOtherN (p : Std.Usize) : campaign.Case → Bool
  | .Broken => true | .Fail q => q != p | _ => false
def isNamedN (p : Std.Usize) : campaign.Case → Bool | .Fail q => decide (q = p) | _ => false
def isPassN : campaign.Case → Bool | .Pass => true | _ => false
def isNegativeN (c : control.Control) : Bool :=
  match c.expect with | .Fail => true | .Pass => false

def seenN (cs : List campaign.Case) (p : Std.Usize) : control.Seen :=
  if cs.any isTimeoutN then .Timeout
  else if cs.any isMissingN then .ToolMissing
  else if cs.any (isOtherN p) then .FailOther
  else if cs.any (isNamedN p) then .FailNamed
  else if cs.any isPassN then .Pass
  else .Empty

/-! ## The helpers compute the models -/

theorem has_timeout_spec (cs : Slice campaign.Case) :
    campaign.has_timeout cs ⦃ r => r = cs.val.any isTimeoutN ⦄ := by
  unfold campaign.has_timeout campaign.has_timeout_loop
  apply WP.spec_mono (fold_loop cs (fun a c => a || isTimeoutN c) _ ?_ ?_ false 0#usize (by simp))
  · intro r hr; rw [hr, foldl_or]; simp
  · intro s i h
    have hlt : i < Slice.len cs := by scalar_tac
    simp only [campaign.has_timeout_loop.body, hlt, ite_true, get_ok cs i h, bind_ok, lift]
    generalize cs.val[i.val] = c
    cases s <;> cases c <;> simp [isTimeoutN]
  · intro s i h
    have hlt : ¬ i < Slice.len cs := by scalar_tac
    simp only [campaign.has_timeout_loop.body, hlt, ite_false, WP.spec_ok]

theorem has_missing_spec (cs : Slice campaign.Case) :
    campaign.has_missing cs ⦃ r => r = cs.val.any isMissingN ⦄ := by
  unfold campaign.has_missing campaign.has_missing_loop
  apply WP.spec_mono (fold_loop cs (fun a c => a || isMissingN c) _ ?_ ?_ false 0#usize (by simp))
  · intro r hr; rw [hr, foldl_or]; simp
  · intro s i h
    have hlt : i < Slice.len cs := by scalar_tac
    simp only [campaign.has_missing_loop.body, hlt, ite_true, get_ok cs i h, bind_ok, lift]
    generalize cs.val[i.val] = c
    cases s <;> cases c <;> simp [isMissingN]
  · intro s i h
    have hlt : ¬ i < Slice.len cs := by scalar_tac
    simp only [campaign.has_missing_loop.body, hlt, ite_false, WP.spec_ok]

theorem has_other_spec (cs : Slice campaign.Case) (p : Std.Usize) :
    campaign.has_other cs p ⦃ r => r = cs.val.any (isOtherN p) ⦄ := by
  unfold campaign.has_other campaign.has_other_loop
  apply WP.spec_mono (fold_loop cs (fun a c => a || isOtherN p c) _ ?_ ?_ false 0#usize (by simp))
  · intro r hr; rw [hr, foldl_or]; simp
  · intro s i h
    have hlt : i < Slice.len cs := by scalar_tac
    simp only [campaign.has_other_loop.body, hlt, ite_true, get_ok cs i h, bind_ok, lift]
    generalize cs.val[i.val] = c
    cases s <;> cases c <;> simp [isOtherN]
  · intro s i h
    have hlt : ¬ i < Slice.len cs := by scalar_tac
    simp only [campaign.has_other_loop.body, hlt, ite_false, WP.spec_ok]

theorem has_named_spec (cs : Slice campaign.Case) (p : Std.Usize) :
    campaign.has_named cs p ⦃ r => r = cs.val.any (isNamedN p) ⦄ := by
  unfold campaign.has_named campaign.has_named_loop
  apply WP.spec_mono (fold_loop cs (fun a c => a || isNamedN p c) _ ?_ ?_ false 0#usize (by simp))
  · intro r hr; rw [hr, foldl_or]; simp
  · intro s i h
    have hlt : i < Slice.len cs := by scalar_tac
    simp only [campaign.has_named_loop.body, hlt, ite_true, get_ok cs i h, bind_ok, lift]
    generalize cs.val[i.val] = c
    cases s <;> cases c <;> simp [isNamedN]
  · intro s i h
    have hlt : ¬ i < Slice.len cs := by scalar_tac
    simp only [campaign.has_named_loop.body, hlt, ite_false, WP.spec_ok]

theorem has_pass_spec (cs : Slice campaign.Case) :
    campaign.has_pass cs ⦃ r => r = cs.val.any isPassN ⦄ := by
  unfold campaign.has_pass campaign.has_pass_loop
  apply WP.spec_mono (fold_loop cs (fun a c => a || isPassN c) _ ?_ ?_ false 0#usize (by simp))
  · intro r hr; rw [hr, foldl_or]; simp
  · intro s i h
    have hlt : i < Slice.len cs := by scalar_tac
    simp only [campaign.has_pass_loop.body, hlt, ite_true, get_ok cs i h, bind_ok, lift]
    generalize cs.val[i.val] = c
    cases s <;> cases c <;> simp [isPassN]
  · intro s i h
    have hlt : ¬ i < Slice.len cs := by scalar_tac
    simp only [campaign.has_pass_loop.body, hlt, ite_false, WP.spec_ok]

theorem seen_spec (cs : Slice campaign.Case) (p : Std.Usize) :
    campaign.seen cs p ⦃ r => r = seenN cs.val p ⦄ := by
  unfold campaign.seen
  refine WP.spec_bind (has_timeout_spec cs) ?_
  intro a ha; subst ha
  by_cases h1 : cs.val.any isTimeoutN = true
  · simp [WP.spec_ok, h1, seenN]
  simp only [h1, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (has_missing_spec cs) ?_
  intro b hb; subst hb
  by_cases h2 : cs.val.any isMissingN = true
  · simp [WP.spec_ok, h1, h2, seenN]
  simp only [h2, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (has_other_spec cs p) ?_
  intro c hc; subst hc
  by_cases h3 : cs.val.any (isOtherN p) = true
  · simp [WP.spec_ok, h1, h2, h3, seenN]
  simp only [h3, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (has_named_spec cs p) ?_
  intro d hd; subst hd
  by_cases h4 : cs.val.any (isNamedN p) = true
  · simp [WP.spec_ok, h1, h2, h3, h4, seenN]
  simp only [h4, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (has_pass_spec cs) ?_
  intro e he; subst he
  by_cases h5 : cs.val.any isPassN = true
  · simp [WP.spec_ok, h1, h2, h3, h4, h5, seenN]
  simp [WP.spec_ok, h1, h2, h3, h4, h5, seenN]

/-! ## The theorems -/

theorem seen_pass_iff (cs : Slice campaign.Case) (p : Std.Usize) :
    campaign.seen cs p ⦃ r => (r = control.Seen.Pass ↔
      (∃ c ∈ cs.val, c = .Pass) ∧ ∀ c ∈ cs.val, c = .Pass ∨ c = .Reject) ⦄ := by
  apply WP.spec_mono (seen_spec cs p)
  intro r hr
  subst hr
  unfold seenN
  have key : ∀ c : campaign.Case, (isTimeoutN c = false ∧ isMissingN c = false ∧
      isOtherN p c = false ∧ isNamedN p c = false) ↔ (c = .Pass ∨ c = .Reject) := by
    intro c; cases c <;> simp [isTimeoutN, isMissingN, isOtherN, isNamedN]
    all_goals (try (intro h; subst h; rfl))
  have hall : (¬ cs.val.any isTimeoutN ∧ ¬ cs.val.any isMissingN ∧ ¬ cs.val.any (isOtherN p) ∧
      ¬ cs.val.any (isNamedN p)) ↔ ∀ c ∈ cs.val, c = .Pass ∨ c = .Reject := by
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ c hc
      exact (key c).mp ⟨by simpa using h1 c hc, by simpa using h2 c hc,
        by simpa using h3 c hc, by simpa using h4 c hc⟩
    · intro h
      refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩ <;>
        simp [((key c).mpr (h c hc)).1, ((key c).mpr (h c hc)).2.1,
          ((key c).mpr (h c hc)).2.2.1, ((key c).mpr (h c hc)).2.2.2]
  have hpass : cs.val.any isPassN = true ↔ ∃ c ∈ cs.val, c = .Pass := by
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨c, hc, h⟩ <;> exact ⟨c, hc, by cases c <;> simp_all [isPassN]⟩
  rw [← hall, ← hpass]
  by_cases h1 : cs.val.any isTimeoutN <;> by_cases h2 : cs.val.any isMissingN <;>
    by_cases h3 : cs.val.any (isOtherN p) <;> by_cases h4 : cs.val.any (isNamedN p) <;>
    by_cases h5 : cs.val.any isPassN <;> simp [h1, h2, h3, h4, h5]

theorem seen_named_iff (cs : Slice campaign.Case) (p : Std.Usize) :
    campaign.seen cs p ⦃ r => (r = control.Seen.FailNamed ↔
      (∃ c ∈ cs.val, c = .Fail p) ∧
      ∀ c ∈ cs.val, c = .Pass ∨ c = .Reject ∨ c = .Fail p) ⦄ := by
  apply WP.spec_mono (seen_spec cs p)
  intro r hr
  subst hr
  unfold seenN
  have key : ∀ c : campaign.Case, (isTimeoutN c = false ∧ isMissingN c = false ∧
      isOtherN p c = false) ↔ (c = .Pass ∨ c = .Reject ∨ c = .Fail p) := by
    intro c; cases c <;> simp [isTimeoutN, isMissingN, isOtherN]
  have hall : (¬ cs.val.any isTimeoutN ∧ ¬ cs.val.any isMissingN ∧ ¬ cs.val.any (isOtherN p)) ↔
      ∀ c ∈ cs.val, c = .Pass ∨ c = .Reject ∨ c = .Fail p := by
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
    constructor
    · rintro ⟨h1, h2, h3⟩ c hc
      exact (key c).mp ⟨by simpa using h1 c hc, by simpa using h2 c hc, by simpa using h3 c hc⟩
    · intro h
      refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩ <;>
        simp [((key c).mpr (h c hc)).1, ((key c).mpr (h c hc)).2.1, ((key c).mpr (h c hc)).2.2]
  have hnamed : cs.val.any (isNamedN p) = true ↔ ∃ c ∈ cs.val, c = .Fail p := by
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨c, hc, h⟩ <;> exact ⟨c, hc, by cases c <;> simp_all [isNamedN]⟩
  rw [← hall, ← hnamed]
  by_cases h1 : cs.val.any isTimeoutN <;> by_cases h2 : cs.val.any isMissingN <;>
    by_cases h3 : cs.val.any (isOtherN p) <;> by_cases h4 : cs.val.any (isNamedN p) <;>
    by_cases h5 : cs.val.any isPassN <;> simp [h1, h2, h3, h4, h5]

/-- Nothing but rejections (or nothing at all) is never a pass. -/
theorem rejects_never_pass (cs : Slice campaign.Case) (p : Std.Usize)
    (h : ∀ c ∈ cs.val, c = .Reject) :
    campaign.seen cs p ⦃ r => r = control.Seen.Empty ⦄ := by
  apply WP.spec_mono (seen_spec cs p)
  intro r hr
  subst hr
  have : ∀ f : campaign.Case → Bool, f .Reject = false → cs.val.any f = false := by
    intro f hf
    simp only [List.any_eq_false]
    intro c hc
    rw [h c hc]; simpa using hf
  simp [seenN, this isTimeoutN rfl, this isMissingN rfl, this (isOtherN p) rfl,
    this (isNamedN p) rfl, this isPassN rfl]

/-- A timeout, a missing tool or a broken case decides neither a pass nor a
named failure. -/
theorem infrastructure_never_decides (cs : Slice campaign.Case) (p : Std.Usize)
    (h : ∃ c ∈ cs.val, c = .Timeout ∨ c = .ToolMissing ∨ c = .Broken) :
    campaign.seen cs p ⦃ r => r ≠ control.Seen.Pass ∧ r ≠ control.Seen.FailNamed ⦄ := by
  apply WP.spec_mono (seen_spec cs p)
  intro r hr
  subst hr
  obtain ⟨c, hc, hc'⟩ := h
  have t : ∀ f : campaign.Case → Bool, f c = true → cs.val.any f = true := by
    intro f hf; simp only [List.any_eq_true]; exact ⟨c, hc, hf⟩
  unfold seenN
  rcases hc' with rfl | rfl | rfl
  · simp [t isTimeoutN rfl]
  · by_cases h1 : cs.val.any isTimeoutN <;> simp [h1, t isMissingN rfl]
  · by_cases h1 : cs.val.any isTimeoutN <;> by_cases h2 : cs.val.any isMissingN <;>
      simp [h1, h2, t (isOtherN p) rfl]

theorem keep_iff_same_property (p : Std.Usize) (c : campaign.Case) :
    campaign.keep p c ⦃ r => (r = campaign.Shrink.Keep ↔ c = .Fail p) ⦄ := by
  unfold campaign.keep
  cases c <;> simp
  all_goals (try (split <;> simp_all))

theorem infrastructure_aborts (p : Std.Usize) (c : campaign.Case) :
    campaign.keep p c ⦃ r => (r = campaign.Shrink.Abort ↔
      c = .Timeout ∨ c = .ToolMissing ∨ c = .Broken) ⦄ := by
  unfold campaign.keep
  cases c <;> simp
  all_goals (try (split <;> simp))

theorem calibrated_spec (req : Slice control.Control) :
    campaign.calibrated req ⦃ r => r = req.val.any isNegativeN ⦄ := by
  unfold campaign.calibrated campaign.calibrated_loop
  apply WP.spec_mono (fold_loop req (fun a c => a || isNegativeN c) _ ?_ ?_ false 0#usize (by simp))
  · intro r hr; rw [hr, foldl_or]; simp
  · intro s i h
    have hlt : i < Slice.len req := by scalar_tac
    simp only [campaign.calibrated_loop.body, hlt, ite_true, get_ok req i h, bind_ok, lift]
    generalize req.val[i.val] = c
    obtain ⟨id, e⟩ := c
    cases s <;> cases e <;> simp [isNegativeN]
  · intro s i h
    have hlt : ¬ i < Slice.len req := by scalar_tac
    simp only [campaign.calibrated_loop.body, hlt, ite_false, WP.spec_ok]

theorem calibrated_iff_some_negative (req : Slice control.Control) :
    campaign.calibrated req ⦃ r => (r = true ↔ ∃ c ∈ req.val, c.expect = .Fail) ⦄ := by
  apply WP.spec_mono (calibrated_spec req)
  intro r hr
  subst hr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨c, hc, h⟩ <;> exact ⟨c, hc, by cases hx : c.expect <;> simp_all [isNegativeN]⟩

/-- Non-vacuity: a passing campaign, one with a rejection only, and one
with a timeout. -/
theorem seen_examples :
    seenN [.Pass, .Reject] 1#usize = .Pass ∧ seenN [] 1#usize = .Empty ∧
    seenN [.Reject] 1#usize = .Empty ∧ seenN [.Pass, .Timeout] 1#usize = .Timeout ∧
    seenN [.Pass, .Fail 1#usize] 1#usize = .FailNamed ∧
    seenN [.Fail 2#usize, .Fail 1#usize] 1#usize = .FailOther := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [seenN, isTimeoutN, isMissingN, isOtherN, isNamedN, isPassN]

end Tauten.Kernel
