import Spec3.P04Laws
import Spec3.P04Pool
import Shape
/-!
# Page 4: cases in which the hypotheses of its theorems hold, and what its goals reject

`case% t with E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Laws

/-- The law that fixes the answer: whether the number is even. -/
def lawEven (x : Nat) (y : Bool) : Prop := y = (x % 2 == 0)
theorem even_sat : Sat lawEven right := fun _ => ⟨_, rfl, rfl⟩
theorem even_determines : Determined lawEven right := fun _ _ _ h => ⟨_, rfl, h⟩

def alwaysRefuses : Nat → Option Bool := const false
def alwaysAccepts : Nat → Option Bool := const true
def neverReturns : Nat → Option Bool := fun _ => none

/-- Three functions that do no work do not pass a law that fixes the answer. -/
theorem lazy_functions_rejected :
    ¬ Sat lawEven alwaysRefuses ∧ ¬ Sat lawEven alwaysAccepts ∧ ¬ Sat lawEven neverReturns := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, h, h'⟩ := h 0; cases h; cases h'
  · obtain ⟨_, h, h'⟩ := h 1; cases h; cases h'
  · obtain ⟨_, h, _⟩ := h 0; cases h

/-- A law that accepts everything determines nothing and kills no mutant. -/
theorem silent_law_rejected : ¬ Determined lawTrue right ∧ ¬ Mut lawTrue id (· = alwaysRefuses) right := by
  constructor
  · intro h; obtain ⟨z, hz, e⟩ := h 0 trivial false trivial; cases hz; exact absurd e (by decide)
  · intro h
    rcases h _ rfl with ⟨x, hx⟩ | h
    · exact hx ⟨_, rfl, trivial⟩
    · exact absurd (h 0) (by decide)

/-- A function that always refuses does not get a grade, neither from a law that it breaks nor from one that says nothing:
there the right function is a mutant that nobody kills. -/
theorem always_refusing_rejected : ¬ Determined lawEven alwaysRefuses ∧ ¬ Determined lawTrue alwaysRefuses ∧
    ¬ Mut lawTrue id (· = right) alwaysRefuses := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, h, h'⟩ := h 0 trivial true rfl; cases h; cases h'
  · obtain ⟨_, h, h'⟩ := h 0 trivial true trivial; cases h; cases h'
  · rcases h _ rfl with ⟨x, hx⟩ | h
    · exact hx ⟨_, rfl, trivial⟩
    · exact absurd (h 0) (by decide)

theorem values_decide_uses.case : case% values_decide_uses with ∃ x y, f x ≠ f y := by
  refine ⟨⟨Nat × Nat, Nat × Nat × Nat, Nat, asValues fun _ => true, asValues fun s => s.1 != s.2, ?_, fun _ y => (y.map (·.1)).getD 0,
      (0, 0), (1, 0), by decide⟩, ⟨Unit, Bool, Option Bool, const true, const false, fun _ y => y, fun h => ?_⟩⟩
  · rintro ⟨a, b⟩; by_cases h : a = b <;> simp [asValues, h]
  · exact absurd (congrFun h ()) (by decide)

theorem nv_by_position.case : case% nv_by_position with ∃ c' ∈ p.2, c' ≠ c := by
  refine ⟨⟨Nat, Bool, Bool, lawEven, [(some, [true, false])], right, right, ?_, even_sat, _, List.mem_singleton.2 rfl, true, by decide, false, by decide, by decide⟩,
    ⟨Nat, Bool, Bool, lawEven, [(some, [true])], right, alwaysRefuses, (some, [true]), true, fun h => ?_⟩⟩
  · intro p hp c _
    cases List.mem_singleton.1 hp
    cases c
    · exact ⟨1, ⟨false, rfl, rfl, rfl⟩, fun y h => congrArg some h⟩
    · exact ⟨0, ⟨true, rfl, rfl, rfl⟩, fun y h => congrArg some h⟩
  · obtain ⟨_, _, h, h'⟩ := h; cases h; cases h'

/-- A tree: a node has a `bool` and two trees. The way to the `bool` goes through the tree twice. -/
def tree : Types Bool := fun t => if t then [(0, false), (1, true), (2, true)] else []

theorem every_type_has_a_position.case : case% every_type_has_a_position with a ≠ c ∧ ¬ ns.Nodup :=
  ⟨⟨Bool, inferInstance, tree, [true, false], true, false, [1, 0], [true, true, false],
      .step (b := true) (by decide) (.step (b := false) (by decide) (.here _)), by decide, by decide, by decide⟩,
    ⟨Bool, inferInstance, tree, [], true, false, [], [], fun ⟨q, h⟩ => by rw [positions] at h; cases h⟩⟩

/-- A law that leaves the far inputs open: one outcome is forced, at one input. -/
theorem nv_is_determination.case : case% nv_is_determination with Out L cls c ∧ ¬ Determined L f := by
  refine ⟨⟨Nat, Bool, Bool, lawTwoPoints, id, right, fun x => ⟨_, rfl, ?_⟩, true, ⟨0, fun _ h => h.1 rfl⟩, lawTwoPoints_needs_determination.2⟩,
    ⟨Bool, Bool, Bool, fun _ _ => False, id, const false, true, fun h => ?_⟩⟩
  · constructor <;> rintro rfl <;> rfl
  · obtain ⟨x, ⟨_, h, h'⟩, _⟩ := h.1 ⟨true, fun _ h => h.elim⟩; cases h; cases h'

theorem sat_singleton.case : case% sat_singleton with g ≠ f ∧ ∃ x, g x = f x :=
  ⟨⟨Nat, Bool, lawEven, right, even_sat, even_determines, alwaysRefuses,
      fun h => absurd (congrFun h 0) (by decide), 1, rfl⟩,
    ⟨Nat, Bool, lawTrue, right, alwaysRefuses, fun h => absurd (congrFun (h.1 fun _ => ⟨_, rfl, trivial⟩) 0) (by decide)⟩⟩

theorem a1.case : case% a1 with g ≠ f ∧ ∃ x, g x = f x := by
  refine ⟨⟨Nat, Bool, lawEven, right, even_sat, even_determines, alwaysRefuses,
      fun h => absurd (congrFun h 0) (by decide), 1, rfl⟩, ⟨Nat, Bool, lawTrue, right, alwaysRefuses, ?_⟩⟩
  rintro (h | ⟨h, _⟩)
  · exact absurd (congrFun h 0) (by decide)
  · exact h fun _ => ⟨_, rfl, trivial⟩

/-- The law reads the definition `true`; the one that changed is `false`. -/
theorem a2_cone.case : case% a2_cone with defs ≠ defs' ∧ ∃ x y, ¬ meaning defs x y := by
  refine ⟨⟨Bool, Bool, Bool, Bool → Bool, fun defs x y => y = defs true x, (· = true), ?_,
      fun _ => id, fun n => if n then id else not, ?_, some, some, fun x _ _ h => ⟨x, rfl, h⟩, fun x => ⟨x, rfl, rfl⟩, ?_,
      true, false, by decide⟩,
    ⟨Unit, Bool, Unit, Unit, fun _ _ _ => True, fun _ => True, fun _ => (), fun _ => (), const true, const false,
      fun h => absurd (congrFun h ()) (by decide)⟩⟩
  · intro d d' h; funext x y; show (y = d true x) = (y = d' true x); rw [h true rfl]
  · rintro _ rfl; rfl
  · intro h; exact absurd (congrFun (congrFun h false) true) (by decide)

theorem det_implies_mut.case : case% det_implies_mut with ∃ m, M m ∧ m ≠ f :=
  ⟨⟨Nat, Bool, Bool, lawEven, id, right, even_determines, (· = alwaysRefuses), _, rfl, fun h => absurd (congrFun h 0) (by decide)⟩,
    ⟨Nat, Bool, Bool, lawTrue, id, right, (· = alwaysRefuses), silent_law_rejected.2⟩⟩

/-- No grade for a function that nobody saw return, nor under a law that accepts everything. -/
theorem unlooked_rejected : ¬ Looked lawEven (· = right) neverReturns ∧ ¬ Looked lawTrue (· = right) alwaysRefuses :=
  ⟨fun ⟨_, _, _, _, _, h, _⟩ => (nomatch h), fun ⟨_, _, _, _, _, _, _, _, h⟩ => h trivial⟩

/-- The function is `right`, the mutant always refuses, and the law fixes the answer. -/
theorem even_looked : Looked lawEven (· = alwaysRefuses) right :=
  ⟨_, rfl, 0, true, false, rfl, rfl, rfl, fun h => (nomatch h)⟩

/-- **What a grade does not show**: that no law is idle. One that accepts everything stands beside one that looks, and the
function has the highest grade. -/
theorem idle_law_beside : ∃ (laws : List (Nat → Bool → Prop)) (M : (Nat → Option Bool) → Prop), Sat (All laws) right ∧
    Grade (Determined (All laws) right) (All laws) M right ∧ ∃ l ∈ laws, Idle l := by
  have all : ∀ x y, All [lawEven, lawTrue] x y ↔ lawEven x y := fun x y => by simp [All, lawTrue]
  refine ⟨[lawEven, lawTrue], (· = alwaysRefuses), fun x => ⟨_, rfl, (all ..).2 rfl⟩,
    ⟨fun x h y hy => even_determines x h y ((all ..).1 hy), ?_⟩, lawTrue, by simp, fun _ _ _ => Iff.rfl⟩
  exact ⟨_, rfl, 0, true, false, rfl, (all ..).2 rfl, rfl, fun h => (nomatch (all ..).1 h)⟩

theorem grade_has_a_law_that_looks.case : case% grade_has_a_law_that_looks with shown ∧ ∃ l ∈ laws, Idle l := by
  obtain ⟨laws, M, _, h, i⟩ := idle_law_beside
  exact ⟨⟨Nat, Bool, _, laws, M, right, h, h.1, i⟩, ⟨Nat, Bool, True, [], (· = right), right, fun ⟨_, h, _⟩ => (nomatch h)⟩⟩

theorem determined_is_looked_at.case : case% determined_is_looked_at with ∃ x', m x' = f x' :=
  ⟨⟨Nat, Bool, Bool, lawEven, id, right, alwaysRefuses, (· = alwaysRefuses), 0, false, even_sat, even_determines, rfl, rfl,
      by decide, 1, rfl⟩,
    ⟨Nat, Bool, Bool, lawTrue, id, alwaysRefuses, right, (· = right), 0, true, unlooked_rejected.2⟩⟩

theorem determined_implies_out.case : case% determined_implies_out with ∃ x' y', f x' = some y' ∧ cls y' ≠ c :=
  ⟨⟨Nat, Bool, Bool, lawEven, id, right, 0, true, true, even_determines, rfl, rfl, 1, false, rfl, by decide⟩,
    ⟨Nat, Bool, Bool, lawTrue, id, right, 0, true, true, fun ⟨_, h⟩ => absurd (h false trivial) (by decide)⟩⟩

/-- A file is written or not. `true` is the request that writes it; the other one only looks. -/
theorem effect_forces_request.case : case% effect_forces_request with ∃ r ∈ run, ¬ can r := by
  refine ⟨⟨Bool, Bool, fun w r => w || r, (· = true), (· = true), fun w r hr h => ?_, [false, true], false, by decide, by decide,
      false, by decide, by decide⟩, ⟨Bool, Bool, fun w _ => w, fun _ => True, fun _ => True, [], true, fun ⟨_, h, _⟩ => by cases h⟩⟩
  cases r
  · simpa using h
  · exact absurd rfl hr

/-- `right` is not in the list. -/
theorem wrong_functions_rejected.case : case% wrong_functions_rejected with g 1 = right 1 ∧ g 0 ≠ right 0 :=
  ⟨⟨const false, .head _, by decide⟩, ⟨right, fun h => h even_sat⟩⟩

/-- The artifact reaches 0 and 1. The law 2 is added, and it calls 1. -/
theorem derivation_terminates.case : case% derivation_terminates with
    (∃ f, added f ∧ ∃ g, calls' f g) ∧ ∃ f, ¬ root f ∧ Subject calls root f := by
  refine ⟨⟨Nat, fun f g => f = 0 ∧ g = 1, fun f g => (f = 0 ∨ f = 2) ∧ g = 1, (· = 0), (· = 2), ?_, ?_, ?_,
      ⟨2, rfl, 1, .inr rfl, rfl⟩, 1, by decide, 0, rfl, .step (.refl _) ⟨rfl, rfl⟩⟩,
    ⟨Unit, fun _ _ => False, fun _ _ => False, fun _ => True, fun _ => True, fun h => h.1 () trivial ⟨(), trivial, .refl _⟩⟩⟩
  · rintro _ rfl; decide
  · intro f g h; constructor
    · rintro ⟨h' | h', e⟩
      · exact ⟨h', e⟩
      · exact absurd h' h
    · exact fun ⟨h, e⟩ => ⟨.inl h, e⟩
  · rintro _ _ _ ⟨_, rfl⟩; decide

end Spec3.Laws

namespace Spec3.Pool

/-- One slot in use, at generation 3. -/
def one : Table := [⟨.occupied, 3⟩]

theorem law_determines_liveness.case : case% law_determines_liveness with o ≠ o' ∧ live t h = true :=
  ⟨⟨one, (0, 3), freeWith (nextRight 3) one (0, 3), freeWith (nextWrap 3) one (0, 3),
      (right_and_wrap_both_pass ..).1, (right_and_wrap_both_pass ..).2, by decide, by decide⟩,
    ⟨[], (0, 0), ([], true), ([], false), fun h => absurd h.1 (by decide)⟩⟩

theorem alloc_keeps_spent.case : case% alloc_keeps_spent with (alloc t).1 ≠ t :=
  ⟨⟨[⟨.free, 4⟩], (0, 3), ⟨_, rfl, .inl (by decide)⟩, by decide⟩,
    ⟨[], (0, 5), fun ⟨_, h, h'⟩ => by cases h; revert h'; decide⟩⟩

/-- The handle is freed, the slot is used again, and somebody frees the old handle once more. -/
theorem laws_keep_promise.case : case% laws_keep_promise with
    ∃ h', live (ops.foldl (applyWith free) (free t h).1) h' = true :=
  ⟨⟨freeWith (nextRight 9), (spent_kept 9).1, one, (0, 3), by decide, [.alloc, .free (0, 3)], (0, 4), by decide⟩,
    ⟨fun t _ => (t, true), one, (0, 3), [], by decide⟩⟩

theorem freed_stays_dead.case : case% freed_stays_dead with ∃ h', live (run (nextRight M) t (.free h :: ops)) h' = true :=
  ⟨⟨9, one, (0, 3), by decide, [.alloc, .free (0, 3)], (0, 4), by decide⟩, ⟨9, [], (0, 0), [.alloc], by decide⟩⟩

/-- A counter, and whether it is even: kept by counting on, and coarser than the number. -/
def evenly (s : Nat) : Bool := s % 2 == 0
def addOne (s : Nat) (_ : Unit) : Nat := s + 1

theorem evenly_same (ops : List Unit) : ∀ s s', s % 2 = s' % 2 → evenly (ops.foldl addOne s) = evenly (ops.foldl addOne s') := by
  induction ops with
  | nil => intro s s' h; simp [evenly, h]
  | cons _ ops ih => intro s s' h; exact ih _ _ (by simp only [addOne]; omega)

theorem same_is_congruence.case : case% same_is_congruence with s ≠ s' ∧ ∃ op, obs (step s op) ≠ obs s :=
  ⟨⟨Nat, Unit, Bool, addOne, evenly, 0, 2, fun ops => evenly_same ops 0 2 rfl, by decide, (), by decide⟩,
    ⟨Nat, Unit, Bool, addOne, evenly, 0, 1, fun h => absurd h.1 (by decide)⟩⟩

theorem same_is_coarsest.case : case% same_is_coarsest with s ≠ s' ∧ ∃ a b, ¬ R a b :=
  ⟨⟨Nat, Unit, Bool, addOne, evenly, fun a b => a % 2 = b % 2, fun _ _ h => by simp [evenly, h],
      fun _ _ _ h => by simp only [addOne]; omega, 0, 2, rfl, by decide, 0, 1, by decide⟩,
    ⟨Nat, Unit, Bool, addOne, evenly, fun _ _ => True, 0, 1, fun h => absurd (h []) (by decide)⟩⟩

/-- An operation with the answer that its caller gets. -/
def answered (t : Table) : Op → Table × Bool
  | .alloc => ((alloc t).1, true)
  | .free h => freeWith (nextRight 3) t h

/-- An observation that sees nothing. -/
def seesNothing (_ : Table) : Unit := ()

/-- Neither seeing nothing nor seeing which handles are live is kept by the operations of the pool. -/
theorem poor_observations_rejected : ¬ Laws.Cong answered seesNothing ∧ ¬ Laws.Cong answered live := by
  constructor
  · intro h; exact absurd (h one [] (.free (0, 3)) rfl).1 (by decide)
  · intro h
    exact absurd (congrFun (h _ _ .alloc liveness_is_not_preserved.1).2 (0, 0)) (by decide)

end Spec3.Pool
