import Tauten.Control

/-!
# Workspace layout rules (`tauten_check_kernel::layout`)

`tauten_check::structure` decides TAU-T001 (declared tier), TAU-T003 (the
closed dependency lists) and TAU-K003 (`no_std` kernel library roots)
with the extracted functions.

Proved here:
* `t001_iff`: a finding exactly when the tier is unknown or missing.
* `t003_iff`: a finding exactly when the list was not understood, a
  declared list does not name the dependency, or a kernel crate has no list.
  `declared_list_closed_in_every_tier`, `absent_list_open_outside_kernel`,
  `kernel_absent_is_empty_list`, `unparsed_list_never_clean` and
  `t003_declared_iff` state its parts.
* `k003_iff`: a finding exactly for a kernel crate whose root is not
  unconditionally `no_std` or `cfg_attr(not(test), no_std)`.
* `conditional_no_std_is_finding`, `unparsed_root_is_finding`: any other
  condition, and a root that did not parse, are findings.

Trusted, not proved: the shell's reading of the manifest and the crate root
into these facts (unit-tested), including which `cfg_attr` predicate counts
as exactly `not(test)`.
-/

open Aeneas Aeneas.Std Result
open tauten_check_kernel

namespace Tauten.Kernel

theorem t001_iff (d : layout.Declared) :
    layout.t001 d ⦃ r => (r = true ↔ ∀ t, d ≠ .Known t) ⦄ := by
  unfold layout.t001
  cases d <;> simp

/-- TAU-T003 fires exactly when the list was not understood, when a
declared list does not name the dependency, or when a kernel crate has no
list. -/
theorem t003_iff (t : tiers.Tier) (l : layout.DepList) (dep : Std.Usize)
    (allowed : Slice Std.Usize) :
    layout.t003 t l dep allowed ⦃ r =>
      (r = true ↔ l = .Unparsed ∨ (l = .Declared ∧ dep ∉ allowed.val) ∨
        (l = .Absent ∧ t = .Kernel)) ⦄ := by
  unfold layout.t003
  cases l
  · cases t <;> simp
  · apply WP.spec_bind (member_spec allowed dep)
    intro b hb
    subst hb
    simp [memberN]
  · simp

/-- A declared list is closed in every tier: the dependency is a finding
exactly when the list does not name it. -/
theorem declared_list_closed_in_every_tier (t : tiers.Tier) (dep : Std.Usize)
    (allowed : Slice Std.Usize) :
    layout.t003 t .Declared dep allowed ⦃ r => (r = true ↔ dep ∉ allowed.val) ⦄ := by
  unfold layout.t003
  apply WP.spec_bind (member_spec allowed dep)
  intro b hb
  subst hb
  simp [memberN]

/-- A crate outside the kernel that declares no list behaves as in 0.6.0:
no dependency is a finding. -/
theorem absent_list_open_outside_kernel (t : tiers.Tier) (dep : Std.Usize)
    (allowed : Slice Std.Usize) (h : t ≠ .Kernel) :
    layout.t003 t .Absent dep allowed ⦃ r => r = false ⦄ := by
  unfold layout.t003
  cases t <;> simp_all

/-- In the kernel tier, no list is the empty list: both make every
third-party dependency a finding. -/
theorem kernel_absent_is_empty_list (dep : Std.Usize) (allowed empty : Slice Std.Usize)
    (he : empty.val = []) :
    layout.t003 .Kernel .Absent dep allowed ⦃ r => r = true ⦄ ∧
    layout.t003 .Kernel .Declared dep empty ⦃ r => r = true ⦄ := by
  constructor
  · simp [layout.t003]
  · unfold layout.t003
    apply WP.spec_bind (member_spec empty dep)
    intro b hb
    subst hb
    simp [memberN, he]

/-- A list that was not understood is never clean: every dependency and the
declaration itself are findings, in every tier. -/
theorem unparsed_list_never_clean (t : tiers.Tier) (dep : Std.Usize)
    (allowed : Slice Std.Usize) :
    layout.t003 t .Unparsed dep allowed ⦃ r => r = true ⦄ ∧
    layout.t003_declared .Unparsed ⦃ r => r = true ⦄ := by
  constructor
  · simp [layout.t003]
  · simp [layout.t003_declared]

theorem t003_declared_iff (l : layout.DepList) :
    layout.t003_declared l ⦃ r => (r = true ↔ l = .Unparsed) ⦄ := by
  unfold layout.t003_declared
  cases l <;> simp

/-- TAU-K003 fires exactly for a kernel crate whose root is not
unconditionally `no_std` (or `no_std` whenever built as a library). -/
theorem k003_iff (t : tiers.Tier) (f : layout.NoStd) :
    layout.k003 t f ⦃ r =>
      (r = true ↔ t = .Kernel ∧ f ≠ .Unconditional ∧ f ≠ .NotTest) ⦄ := by
  unfold layout.k003
  cases t <;> cases f <;> simp

theorem conditional_no_std_is_finding :
    layout.k003 .Kernel .Conditional ⦃ r => r = true ⦄ := by
  simp [layout.k003]

theorem unparsed_root_is_finding :
    layout.k003 .Kernel .Unparsed ⦃ r => r = true ⦄ := by
  simp [layout.k003]

end Tauten.Kernel
