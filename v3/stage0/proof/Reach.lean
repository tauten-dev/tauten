import Unroll
/-! Both colours are reached by values that the constructors made, so `Everything` is not about nothing. -/
open Aeneas Aeneas.Std Result
namespace translated
open verdict hashes coverage Example

/-- What is owed of the one job. -/
abbrev proven : Obligation := ⟨claim zero, .Need .All (vec [.Kernel]) (vec [])⟩
theorem green_is_reached : Built (plan wide) (slice [proven]).val (slice [file (byKernel (vec []))]).val (slice []).val ∧
    verdict.verdict (plan wide) (slice [proven]) (slice [file (byKernel (vec []))]) (slice []) =
      ok (.Green ⟨theRun, zero, vec [⟨claim zero, byKernel (vec [])⟩]⟩) :=
  ⟨by simpa using built (made_need made_nil) (by simpa [file] using made_kernel made_nil), by run_it [within_loop, within_loop.body]⟩
/-- The same run without its record. -/
theorem red_is_reached : Built (plan wide) (slice [proven]).val (slice []).val (slice []).val ∧ verdict.verdict (plan wide) (slice [proven]) (slice []) (slice []) =
    ok (.Red (vec [.NotConcluded (theJob .Show), .NotShown (claim zero)])) :=
  ⟨by simpa using built (made_need made_nil) (fs := []) (by simp), by run_it [within_loop, within_loop.body]⟩
/-- Every condition of `Everything` can be met, and each colour is there. -/
theorem reached : Reached :=
  ⟨there_are_names, there_is_an_about, ⟨_, _, _, _, _, green_is_reached.1, green_is_reached.2, by simp⟩, ⟨_, _, _, _, _, red_is_reached⟩⟩
end translated
