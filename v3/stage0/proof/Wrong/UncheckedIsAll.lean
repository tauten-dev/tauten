import Unroll
/-! Names each function as unchecked, also one about which something is owed. -/
open Aeneas Aeneas.Std Result translated verdict hashes coverage Example
theorem translated.refuted_copy : ¬ Everything := fun h => by
  obtain ⟨n⟩ := there_are_names
  obtain ⟨about, ha⟩ := there_is_an_about n
  obtain ⟨out, e, is⟩ := h.unchecked n about ha (slice [zero]) (slice [⟨claim zero, .Structural⟩])
  rw [show unchecked (slice [zero]) (slice [⟨claim zero, .Structural⟩]) = ok (vec [zero]) by run_it [within_loop, within_loop.body], ok.injEq] at e
  subst e; revert is; judge_it [ha]
