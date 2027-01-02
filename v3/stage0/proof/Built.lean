import Validate
import Reasons
import Sorted
/-!
The theorem about the verdict, with each of its conditions in the form in which the Rust makes it true: every set came from
`Hashes::checked`, every coverage that is asked for came from `Asked::checked`, every record came from `validate`, and no list has more
members than memory can hold. The first three are privacy in the Rust, which the translation does not have.
-/
open Aeneas Aeneas.Std Result
namespace translated
open scoped Classical
open verdict hashes coverage

/-- `Asked::checked` refuses exactly the coverages that cover nothing. -/
theorem asked_is_not_empty (c : Coverage) : Asked.checked c = ok (if Empty c then none else some c) := by
  simp only [Asked.checked, is_empty_eq, bind_ok, decide_eq_true_eq]; split <;> rfl

/-- Made by `Hashes::checked`. -/
def MadeSet (s : Hashes) : Prop := ∃ l, Hashes.checked l = ok (some s)
/-- Each set in it was made by `Hashes::checked`. -/
def MadeSets : Evidence → Prop
  | .Held c _ a => MadeSet a ∧ ∀ runs, c = .Replayed runs → MadeSet runs
  | .Refuted _ => True
/-- What it asks for was made by `Asked::checked`. -/
def MadeAsked (m : Minimum) : Prop := ∀ c bases allowed, m = .Need c bases allowed → ∃ c', Asked.checked c' = ok (some c)

theorem made_rises {s : Hashes} (h : MadeSet s) : Rising s.val := by
  obtain ⟨l, h⟩ := h; rw [checked_is_sorted] at h; split at h <;> simp_all
theorem made_sorted {e : Evidence} (h : MadeSets e) : Sorted e := by
  cases e with
  | Refuted w => trivial
  | Held c b a => refine ⟨made_rises h.1, ?_⟩; cases c <;> first | trivial | exact made_rises (h.2 _ rfl)
theorem made_asks {m : Minimum} (h : MadeAsked m) : Asks m := by
  cases m with
  | Need c b a => obtain ⟨c', h⟩ := h _ _ _ rfl; rw [asked_is_not_empty] at h; split at h <;> simp_all [Asks]
  | _ => trivial

/-- A list of values of 16 bytes or more that lies in memory. In Rust a slice takes at most `isize::MAX` bytes, which is less than this. -/
def InMemory {T : Type} (l : List T) : Prop := 16 * l.length ≤ Usize.max
theorem lengths_fit {A B C D : Type} {a : List A} {b : List B} {c : List C} {d : List D}
    (ha : InMemory a) (hb : InMemory b) (hc : InMemory c) (hd : InMemory d) : a.length + b.length + c.length + 1 + d.length ≤ Usize.max := by
  have : 16 ≤ Usize.max := by scalar_tac
  unfold InMemory at *; omega

/-- **For every value that a caller can build, the verdict is the judge, and its reasons are the true ones.** -/
theorem verdict_of_built_values (n : Names) (error : RunError → ℕ) (plan : Plan) (owed : Slice Obligation) (rs : Slice ValidRecord)
    (errors : Slice RunError) (fit : InMemory errors.val ∧ InMemory rs.val ∧ InMemory plan.jobs.val ∧ InMemory owed.val)
    (valid : ∀ r ∈ rs.val, ∃ p found, validate p found = ok (.Ok r)) (sets : ∀ r ∈ rs.val, MadeSets (ev r))
    (asked : ∀ o ∈ owed.val, MadeAsked o.minimum) :
    ∃ v, verdict.verdict plan owed rs errors = ok v ∧
      colour v = (if ∀ r ∈ rs.val, OfRun plan r then
        Spec3.Judge.judge (owed.val.map (obOf n)) (plan.jobs.val.map fun p => jobOf n p.job) (rs.val.map (recordOf n)) (errors.val.map error)
        else .red) ∧
      (∀ g, v = .Green g → g = ⟨plan.header.run, plan.header.tree⟩) ∧
      ∀ red, v = .Red red → red.val ≠ [] ∧ ∀ x, x ∈ red.val ↔ Says plan owed.val rs.val errors.val x := by
  have len := lengths_fit fit.1 fit.2.1 fit.2.2.1 fit.2.2.2
  obtain ⟨v, h, c, g⟩ := verdict_is_the_judge n error plan owed rs errors len
    (fun r hr => by obtain ⟨_, _, h⟩ := valid r hr; exact (validate_lets_through h).2.2)
    (fun r hr => made_sorted (sets r hr)) (fun o ho => made_asks (asked o ho))
  exact ⟨v, h, c, g, fun red e => verdict_says_why plan owed rs errors len red (e ▸ h)⟩
end translated
