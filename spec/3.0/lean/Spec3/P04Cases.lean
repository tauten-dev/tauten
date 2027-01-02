import Spec3.P04Laws
import Spec3.P04Source
import Spec3.P04Pool
import Shape
/-!
# Page 4: cases in which the hypotheses of its theorems hold, and what its goals reject

`case% t covering E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Laws

/-- The law that accepts everything, and the one that the answer is the input. -/
def lawOnBool (_ _ : Bool) : Prop := True
def lawIs (x y : Bool) : Prop := y = x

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

theorem values_decide_uses.case : case% values_decide_uses covering ∃ x y, f x ≠ f y := by
  refine ⟨⟨Nat × Nat, Nat × Nat × Nat, Nat, asValues fun _ => true, asValues fun s => s.1 != s.2, ?_, fun _ y => (y.map (·.1)).getD 0,
      ⟨(0, 0), trivial⟩, (0, 0), (1, 0), by decide⟩, ⟨Unit, Bool, Option Bool, const true, const false, fun _ y => y, fun h => ?_⟩⟩
  · rintro ⟨a, b⟩; by_cases h : a = b <;> simp [asValues, h]
  · exact absurd (congrFun h ()) (by decide)

/-- A law that accepts one answer at `false`, and nothing at `true`. -/
def half (x y : Bool) : Prop := x = false ∧ y = false

theorem out_needs_sat.case : case% out_needs_sat covering ∃ x' y', L x' y' :=
  ⟨⟨Bool, Bool, Bool, half, id, true, fun _ h => (nomatch h.1), true, ⟨true, trivial⟩, false, false, rfl, rfl⟩,
    ⟨Bool, Bool, Bool, lawOnBool, id, true, true, fun ⟨x, h⟩ => absurd (h false trivial) (by decide)⟩⟩
theorem out_needs_sat.case2 : case% out_needs_sat at 2 covering ∃ x', ∀ y', ¬ L x' y' :=
  ⟨⟨Bool, Bool, Bool, half, id, true, fun _ h => (nomatch h.1), false, false, fun _ h => h.2, false, ⟨rfl, rfl⟩,
      ⟨true, trivial⟩, true, fun _ h => (nomatch h.1)⟩,
    ⟨Bool, Bool, Bool, lawOnBool, id, true, true, true, false, by decide⟩⟩
theorem out_needs_sat.case3 : case% out_needs_sat at 3 covering ∃ x, f x = none :=
  ⟨⟨Bool, Bool, Bool, half, id, fun x => if x then none else some false, false, ⟨false, ⟨false, rfl, ⟨rfl, rfl⟩, rfl⟩, fun _ h => h.2⟩,
      ⟨false, ⟨⟨false, rfl, ⟨rfl, rfl⟩, rfl⟩, fun _ h => h.2⟩, false, ⟨rfl, rfl⟩, trivial⟩, true, rfl⟩,
    ⟨Bool, Bool, Bool, half, id, fun _ => none, false, fun ⟨_, _, h, _⟩ => (nomatch h)⟩⟩
theorem out_needs_sat.case4 : case% out_needs_sat at 4 covering ∃ x y, g x = some y :=
  ⟨⟨Bool, Bool, Bool, lawIs, id, some, false, ⟨false, ⟨false, rfl, rfl, rfl⟩, fun _ h => h⟩,
      const true, fun _ _ h => by cases h; decide, ⟨false, ⟨⟨false, rfl, rfl, rfl⟩, fun _ h => h⟩, false, rfl, trivial⟩,
      ⟨true, true, rfl, trivial⟩, true, true, rfl⟩,
    ⟨Bool, Bool, Bool, lawIs, id, some, false, some, fun h => h fun x => ⟨x, rfl, rfl⟩⟩⟩

theorem out_on_some_answers_misses.case : case% out_on_some_answers_misses covering tried = [0, 7] := by
  obtain ⟨L, f, g, h⟩ := out_on_some_answers_misses [0, 7]
  refine ⟨⟨[0, 7], L, ⟨f, g, h⟩, f, ⟨g, h⟩, g, h, 0, .head _, ?_, rfl⟩, ⟨[1], fun _ _ => True, const 0, const 0, 1, by decide⟩⟩
  obtain ⟨y, hy, hl⟩ := h.1 (); rw [h.2.1] at hy; cases hy; exact hl
theorem out_on_some_answers_misses.case2 : case% out_on_some_answers_misses at 2 covering y ∉ tried := by
  obtain ⟨L, f, g, h⟩ := out_on_some_answers_misses [0, 7]
  obtain ⟨y, hy, hl⟩ := h.2.2.2.1 ()
  exact ⟨⟨[0, 7], L, ⟨f, g, h⟩, f, ⟨g, h⟩, g, h, y, hy, fun hm => h.2.2.2.2 y hy (h.2.2.1 y hm hl)⟩,
    ⟨[], fun _ _ => True, const 0, const 0, 0, by decide⟩⟩

theorem lawTwoPoints_needs_determination.case : case% lawTwoPoints_needs_determination covering ∃ x', x' ≠ x ∧ ∀ y, lawTwoPoints x' y :=
  ⟨⟨true, 0, ⟨⟨true, rfl, fun _ => rfl, rfl⟩, fun _ h => h (by decide)⟩, true, fun _ => rfl, ⟨by decide, trivial⟩,
      2, by decide, fun _ h => absurd h (by decide)⟩, ⟨true, 0, false, by decide⟩⟩

/-- The type `bool`, and a function that gives its input back. -/
def boolType : Decls 1 := fun _ => [[], []]
def boolTree (b : Bool) : Answer boolType 0 := ⟨.node b.toNat [], .node (bs := []) (by cases b <;> rfl) rfl fun _ _ _ h => by simp at h⟩
def itself (b : Bool) : Option (Answer boolType 0) := some (boolTree b)
def lawItself (b : Bool) (y : Answer boolType 0) : Prop := y = boolTree b
theorem itself_sat : Sat lawItself itself := fun _ => ⟨_, rfl, rfl⟩
theorem bool_positions : positionsOf boolType 0 = [([], 0)] := by decide +kernel
theorem itself_shown : NV lawItself itself := by
  intro p hp c hc
  rw [bool_positions] at hp; cases List.mem_singleton.1 hp
  have hc : c = 0 ∨ c = 1 := by have : c < 2 := by simpa [choices, boolType] using hc
                                omega
  rcases hc with rfl | rfl
  · exact ⟨false, ⟨_, rfl, rfl, rfl⟩, fun _ h => h ▸ rfl⟩
  · exact ⟨true, ⟨_, rfl, rfl, rfl⟩, fun _ h => h ▸ rfl⟩

theorem nv_by_position.case : case% nv_by_position covering ∃ c' ∈ choices d p.2, c' ≠ c := by
  have hp : (([] : List (Nat × Nat)), (0 : Fin 1)) ∈ positionsOf boolType 0 := by rw [bool_positions]; exact .head _
  refine ⟨⟨Bool, 1, boolType, 0, lawItself, itself, itself, itself_shown, itself_sat, _, hp, 1, by decide,
      ⟨_, hp, 1, by decide, trivial⟩, ⟨true, trivial⟩, 0, by decide, by decide⟩,
    ⟨Bool, 1, boolType, 0, lawItself, itself, fun _ => itself false, ([], 0), 1, fun ⟨_, _, h, h'⟩ => ?_⟩⟩
  cases h; cases h'

theorem head_classes_miss_the_answer.case : case% head_classes_miss_the_answer covering c ≠ 0 :=
  ⟨⟨1, by decide, by decide⟩, 7, fun ⟨x, ⟨y, _, _, h⟩, _⟩ => by
    rcases variant_of_result y with e | e <;> simp [choiceAt, Tree.follow, e] at h⟩

/-- "Yes" is accepted where the answer should be yes, and the function says no. -/
theorem head_classes_miss_the_answer.case2 : case% head_classes_miss_the_answer at 2 covering neverYes x ≠ some y := by
  have no : okFalse ≠ okTrue := fun h => by simp [okFalse, okTrue, okOf] at h
  have accepts : ∀ y, neverYesLaw (true, true) y → choiceAt [] y = some 0 := fun y h => by
    rcases variant_of_result y with e | e
    · exact congrArg some e
    · cases h.2.1 e
  exact ⟨⟨0, by decide, (true, true), ⟨⟨_, rfl, ⟨fun h => absurd h no, by decide⟩, rfl⟩, accepts⟩, okTrue, ⟨fun _ => rfl, by decide⟩,
      ⟨rfl, trivial⟩, fun h => no (Option.some.inj h)⟩, ⟨7, (true, true), okFalse, by decide⟩⟩

/-- A tree: a node has a `bool` and two trees. The way to the `bool` goes through the tree twice. -/
def treeType : Decls 2 := fun a => match a with
  | 0 => [[], [1, 0, 0]]
  | 1 => [[], []]

theorem positions_whole.case : case% positions_whole covering a ≠ c ∧ ¬ ns.Nodup :=
  ⟨⟨2, treeType, 0, 1, [(1, 1), (1, 0)], [0, 0, 1],
      .step (b := 0) (by decide) (.step (b := 1) (by decide) (.here _)), by decide, by decide⟩,
    ⟨2, fun _ => [], 0, 1, [], [], fun ⟨q, h⟩ => by
      obtain ⟨_, h, _⟩ := (positions_exact ..).1 h
      cases h with | step he _ => exact absurd he (by simp [fields])⟩⟩

theorem two_sat : Sat lawTwoPoints right := fun x => ⟨_, rfl, fun h => by
  match x, h with | 0, _ => rfl | 1, _ => rfl⟩
theorem two_true : Out lawTwoPoints id true := ⟨0, fun _ h => h (by decide)⟩

/-- A law that leaves the far inputs open: one outcome is forced, at one input. -/
theorem nv_is_determination.case : case% nv_is_determination covering Out L cls c ∧ ¬ Determined L f :=
  ⟨⟨Nat, Bool, Bool, lawTwoPoints, id, right, two_sat, true, ⟨0, trivial⟩, two_true, lawTwoPoints_needs_determination.2⟩,
    ⟨Bool, Bool, Bool, fun _ _ => False, id, const false, true, fun h => by
      obtain ⟨x, ⟨_, h, h'⟩, _⟩ := h.1 ⟨true, fun _ h => h.elim⟩; cases h; cases h'⟩⟩
theorem nv_is_determination.case2 : case% nv_is_determination at 2 covering ¬ Determined L f :=
  ⟨⟨Nat, Bool, Bool, lawTwoPoints, id, right, two_sat, true, 0, fun _ h => h (by decide), true, fun _ => rfl, ⟨0, trivial⟩,
      lawTwoPoints_needs_determination.2⟩,
    ⟨Nat, Bool, Bool, lawTwoPoints, id, right, true, 2, false, by decide⟩⟩
theorem nv_is_determination.case3 : case% nv_is_determination at 3 covering ¬ Determined L f :=
  ⟨⟨Nat, Bool, Bool, lawTwoPoints, id, right, two_sat, true, 0, ⟨⟨true, rfl, rfl⟩, by rintro _ rfl y h; exact ⟨true, rfl, h (by decide)⟩⟩,
      0, rfl, true, fun _ => rfl, ⟨0, trivial⟩, lawTwoPoints_needs_determination.2⟩,
    ⟨Nat, Bool, Bool, lawTwoPoints, id, fun _ => none, true, 0, 0, true, fun ⟨_, h, _⟩ => nomatch h⟩⟩

theorem sat_singleton.case : case% sat_singleton covering g ≠ f ∧ ∃ x, g x = f x :=
  ⟨⟨Nat, Bool, lawEven, right, even_sat, even_determines, alwaysRefuses, ⟨0, trivial⟩,
      fun h => absurd (congrFun h 0) (by decide), 1, rfl⟩,
    ⟨Nat, Bool, lawTrue, right, alwaysRefuses, fun h => absurd (congrFun (h.1 fun _ => ⟨_, rfl, trivial⟩) 0) (by decide)⟩⟩

theorem a1.case : case% a1 covering g ≠ f ∧ ∃ x, g x = f x := by
  refine ⟨⟨Nat, Bool, lawEven, right, even_sat, even_determines, alwaysRefuses, ⟨0, trivial⟩,
      fun h => absurd (congrFun h 0) (by decide), 1, rfl⟩, ⟨Nat, Bool, lawTrue, right, alwaysRefuses, ?_⟩⟩
  rintro (h | ⟨h, _⟩)
  · exact absurd (congrFun h 0) (by decide)
  · exact h fun _ => ⟨_, rfl, trivial⟩

/-- No grade for a function that nobody saw return, nor under a law that accepts everything. -/
theorem unlooked_rejected : ¬ Looked lawEven (· = right) neverReturns ∧ ¬ Looked lawTrue (· = right) alwaysRefuses :=
  ⟨fun ⟨_, _, _, _, _, h, _⟩ => (nomatch h), fun ⟨_, _, _, _, _, _, _, _, h⟩ => h trivial⟩

/-- The function is `right`, the mutant always refuses, and the law fixes the answer. -/
theorem even_looked : Looked lawEven (· = alwaysRefuses) right :=
  ⟨_, rfl, 0, true, false, rfl, rfl, rfl, fun h => (nomatch h)⟩

/-- The answers 0 and 2 are accepted, and answers up to 1 were tried. -/
def zeroOrTwo (_ : Unit) (y : Nat) : Prop := y = 0 ∨ y = 2
theorem zeroOrTwo_open : Sat zeroOrTwo (const 0) ∧ (∀ x y, y ≤ 1 → zeroOrTwo x y → (const 0 : Unit → Option Nat) x = some y) ∧
    Sat zeroOrTwo (const 2) ∧ (const 2 : Unit → Option Nat) ≠ const 0 := by
  refine ⟨fun _ => ⟨0, rfl, .inl rfl⟩, ?_, fun _ => ⟨2, rfl, .inr rfl⟩, fun h => by cases congrFun h ()⟩
  rintro _ y hy (rfl | rfl)
  · rfl
  · exact absurd hy (by decide)
theorem bounded_determination_is_not_unique.case : case% bounded_determination_is_not_unique covering ∃ y', b < y' ∧ L x y' :=
  ⟨⟨1, zeroOrTwo, ⟨_, _, zeroOrTwo_open⟩, _, ⟨_, zeroOrTwo_open⟩, _, zeroOrTwo_open, (), 0, by decide, .inl rfl, 2, by decide, .inr rfl⟩,
    ⟨0, fun _ _ => True, const 0, const 0, (), 1, by decide⟩⟩

theorem determined_implies_out.case : case% determined_implies_out covering ∃ x' y', f x' = some y' ∧ cls y' ≠ c :=
  ⟨⟨Nat, Bool, Bool, lawEven, id, right, 0, true, true, even_determines, rfl, rfl, 1, false, rfl, by decide⟩,
    ⟨Nat, Bool, Bool, lawTrue, id, right, 0, true, true, fun ⟨_, h⟩ => absurd (h false trivial) (by decide)⟩⟩
theorem determined_implies_out.case2 : case% determined_implies_out at 2 covering ∃ x' y', f x' = some y' ∧ cls y' ≠ c :=
  ⟨⟨Nat, Bool, Bool, lawEven, id, right, 0, true, true, even_determines, rfl, rfl, 0, fun _ h => h, true, rfl, 1, false, rfl, by decide⟩,
    ⟨Nat, Bool, Bool, lawTrue, id, right, 0, true, true, 0, false, by decide⟩⟩

theorem shape_is_functional.case : case% shape_is_functional covering ∃ a b, e a ≠ e b :=
  ⟨⟨Nat, Bool, (· % 2 == 0), 0, true, true, rfl, rfl, 0, 1, by decide⟩, ⟨Nat, Bool, fun _ => true, 0, true, false, by decide⟩⟩

/-- A file is written or not. `true` is the request that writes it; the other one only looks. -/
theorem effect_forces_request.case : case% effect_forces_request covering ∃ r ∈ run, ¬ can r := by
  refine ⟨⟨Bool, Bool, fun w r => w || r, (· = true), (· = true), fun w r hr h => ?_, [false, true], false, by decide, by decide,
      ⟨true, false, by decide, by decide, trivial⟩, false, by decide, by decide⟩, ⟨Bool, Bool, fun w _ => w, fun _ => True, fun _ => True, [], true, fun ⟨_, h, _⟩ => by cases h⟩⟩
  cases r
  · simpa using h
  · exact absurd rfl hr

/-- `right` is not in the list. -/
theorem wrong_functions_rejected.case : case% wrong_functions_rejected covering g 1 = right 1 ∧ g 0 ≠ right 0 :=
  ⟨⟨const false, .head _, by decide⟩, ⟨right, fun h => h even_sat⟩⟩

end Spec3.Laws

namespace Spec3.Source
open Laws (Sat Det Determined Mut Looked Idle)

/-- Is the input 0, with the law that fixes the answer; and the function after a commit that writes it another way. -/
def fixed : Source :=
  [{ body := .same .input (.num 0), kind := .root, variants := 2 }, { body := .same .out (.same .input (.num 0)), kind := .law 0 }]
def rewritten : Source := fixed.set 0 { body := .choose .input (.num 0) (.num 1), kind := .root, variants := 2 }

theorem fixed_law (x y) : Law fixed 0 0 x y ↔ y = if x = 0 then 1 else 0 := by
  have : lawsOf fixed 0 = [1] := by decide
  unfold Law; rw [this]; simp [Laws.All, Accepts, fixed, eval, value]
theorem rewritten_law (x y) : Law rewritten 0 0 x y ↔ y = if x = 0 then 1 else 0 := by
  have : lawsOf rewritten 0 = [1] := by decide
  unfold Law; rw [this]; simp [Laws.All, Accepts, rewritten, fixed, eval, value]
theorem rewritten_answer (x) : answer rewritten 0 0 x = some (if x = 0 then 1 else 0) := by
  by_cases h : x = 0 <;> simp [answer, rewritten, fixed, eval, value, h]
theorem fixed_cone {d} (h : cone fixed 0 d) : d = 1 := by
  obtain ⟨l, hl, h⟩ := h
  have hl : l = 1 := by
    have : lawsOf fixed 0 = [1] := by decide
    rw [this] at hl; exact List.mem_singleton.1 hl
  subst hl
  refine (Facts.refers_least (P := names fixed) (fun a b => a = 1 → b = 1) (fun _ h => h) (fun v a b c h hv ha => ?_) h) rfl
  obtain ⟨D, hD, hv⟩ := hv
  rw [h ha] at hD; cases hD; cases hv

theorem no_drift.case : case% no_drift covering src ≠ src' ∧ cone src f 1 :=
  ⟨⟨fixed, rewritten, 0, 0, fun d h => by rw [fixed_cone h]; rfl,
      fun x _ y h => ⟨_, rfl, (fixed_law ..).1 h⟩, fun x => ⟨_, rewritten_answer x, (rewritten_law ..).2 rfl⟩,
      ⟨1, ⟨1, by decide, .self 1⟩, trivial⟩, by decide, 1, by decide, .self 1⟩,
    ⟨[{ body := .num 0 }], [{ body := .num 1 }], 0, 0, fun h => absurd (congrFun h 0) (by decide)⟩⟩

theorem withIdle_idle : ∃ l ∈ lawsOf withIdle 0, Idle (Accepts withIdle 0 l) :=
  ⟨2, by decide, fun _ _ _ => ⟨fun ⟨D, h, _⟩ => ⟨D, h, by cases h; rfl⟩, fun ⟨D, h, _⟩ => ⟨D, h, by cases h; rfl⟩⟩⟩

theorem form_determines.case : case% form_determines covering ∃ l' ∈ lawsOf src f, Idle (Accepts src deep l') :=
  ⟨⟨withIdle, 0, 0, 1, _, by decide, rfl, rfl, withIdle_determined.1.1, withIdle_idle⟩,
    ⟨onePoint, 0, 0, 0, { body := .input }, fun h => onePoint_open h.1⟩⟩

/-- The first mutant of `withIdle` asks whether the input is less than 0. -/
def neverLess : Source := withIdle.set 0 { body := .less .input (.num 0), kind := .root, variants := 2 }
theorem neverLess_mutant : neverLess ∈ mutants withIdle 0 := by decide
theorem neverLess_differs : answer neverLess 0 0 ≠ answer withIdle 0 0 := fun h => absurd (congrFun h 0) (by decide)
theorem withIdle_accepts : ∃ x, ∃ _ : True, ∃ y, ∃ _ : Law withIdle 0 0 x y, True := ⟨0, trivial, 1, (withIdle_law ..).2 rfl, trivial⟩

theorem determined_mutants.case : case% determined_mutants covering ∃ m, Mutants src deep f m ∧ m ≠ answer src deep f :=
  ⟨⟨withIdle, 0, 0, id, withIdle_determined.1.2, withIdle_accepts, _, ⟨_, neverLess_mutant, rfl⟩, neverLess_differs⟩,
    ⟨twoPoints, 0, 0, id, fun h => by obtain ⟨m, hm, hn⟩ := twoPoints_survivor; exact hn (h m hm)⟩⟩
theorem determined_mutants.case2 : case% determined_mutants at 2 covering m ≠ answer src deep f :=
  ⟨⟨withIdle, 0, 0, id, withIdle_determined.1.2, _, ⟨_, neverLess_mutant, rfl⟩, withIdle_accepts, neverLess_differs⟩,
    ⟨twoPoints, 0, 0, id, twoPoints_survivor.imp fun _ h => h.2⟩⟩

theorem nothing_looked : ¬ Looked (Law [] 0 0) (Mutants [] 0 0) (answer [] 0 0) := fun ⟨_, ⟨_, h, _⟩, _⟩ => nomatch h

theorem given_has_a_law_that_looks.case : case% given_has_a_law_that_looks covering ∃ l ∈ lawsOf src f, Idle (Accepts src deep l) :=
  ⟨⟨withIdle, 0, 0, .determined, withIdle_determined, withIdle_idle⟩, ⟨[], 0, 0, .mutants, fun ⟨_, h, _⟩ => nomatch h⟩⟩

theorem determined_is_looked_at.case : case% determined_is_looked_at covering ∃ x', answer s deep f x' = answer src deep f x' :=
  ⟨⟨withIdle, 0, 0, id, neverLess, 0, 0, withIdle_determined.1.1, withIdle_determined.1.2, neverLess_mutant, rfl, by decide,
      withIdle_accepts, 1, rfl⟩, ⟨[], 0, 0, id, [], 0, 0, nothing_looked⟩⟩

/-- Is a state 0? One operation puts 1 for 0 and 0 for anything else, and keeps that. The other asks whether the state is less
than 2, and does not. The function 1 gives some state that is not 0, and its law asks for no more. -/
def isZero (s : Nat) : Nat := if s = 0 then 0 else 1
def flag : Source := [{ body := .same .input (.num 0), writes := true }, { body := .num 1 }, { body := .less (.num 0) .out, kind := .law 1 }]
def below : Source := [{ body := .less .input (.num 2), writes := true }]

theorem flag_law (x y) : Law flag 0 1 x y ↔ 0 < y := by
  have : lawsOf flag 1 = [2] := by decide
  unfold Law; rw [this]; simp [Laws.All, Accepts, flag, eval, value, Nat.pos_iff_ne_zero]
def theFlag : {o // o ∈ operations flag} := ⟨0, by decide⟩
def theBelow : {o // o ∈ operations below} := ⟨0, by decide⟩
theorem flag_kept : Laws.Cong (step flag 0) isZero := by
  rintro s s' ⟨⟨o, ho⟩, a⟩ h
  have ho : o = 0 := by
    have : operations flag = [0] := by decide
    rw [this] at ho; exact List.mem_singleton.1 ho
  subst ho
  have e : ∀ s, step flag 0 s (⟨0, by decide⟩, a) = (if s = 0 then 1 else 0, true) := fun _ => rfl
  simp only [e]
  unfold isZero at h
  by_cases h1 : s = 0 <;> by_cases h2 : s' = 0 <;> simp [h1, h2] at h ⊢
theorem below_not_kept : ¬ Laws.Cong (step below 0) isZero := fun h => absurd (h 1 2 (theBelow, 0) rfl).2 (by decide)

theorem up_to_needs_operations.case : case% up_to_needs_operations covering s ≠ s' ∧ ops ≠ [] := by
  have det : Det (Law flag 0 1) isZero (fun _ => True) (answer flag 0 1) := fun x _ y h =>
    ⟨1, rfl, by have := (flag_law ..).1 h; simp [isZero, Nat.ne_of_gt this]⟩
  exact ⟨⟨flag, 0, isZero, flag_kept, 1, Laws.const 2, fun x => ⟨1, rfl, (flag_law ..).2 (by decide)⟩, det,
      fun x => ⟨2, rfl, (flag_law ..).2 (by decide)⟩, 0, 1, 2, rfl, rfl, [(theFlag, 0)],
      ⟨1, 2, (theFlag, 0), rfl, trivial⟩, ⟨0, trivial, 1, (flag_law ..).2 (by decide), trivial⟩, by decide, by decide⟩,
    ⟨[], 0, isZero, 0, Laws.const 0, 0, 0, 1, [], by decide⟩⟩
theorem up_to_needs_operations.case2 : case% up_to_needs_operations at 2 covering α 1 = α 2 :=
  ⟨⟨below, 0, isZero, below_not_kept, rfl⟩, ⟨[], 0, isZero, fun ⟨_, _, _, op, _⟩ => nomatch op.1.2⟩⟩
theorem up_to_needs_operations.case3 : case% up_to_needs_operations at 3 covering s ≠ s' ∧ α s = α s' := by
  have all : Det (fun (_ : Unit) y => isZero y = 1) isZero (fun _ => True) (Laws.const 1) ∧
      Sat (fun (_ : Unit) y => isZero y = 1) (Laws.const 1) ∧ Sat (fun (_ : Unit) y => isZero y = 1) (Laws.const 2) ∧
      Laws.seen (step below 0) isZero 1 [(theBelow, 0)] ≠ Laws.seen (step below 0) isZero 2 [(theBelow, 0)] :=
    ⟨fun _ _ _ h => ⟨1, rfl, h⟩, fun _ => ⟨1, rfl, rfl⟩, fun _ => ⟨2, rfl, rfl⟩, by decide⟩
  exact ⟨⟨below, 0, isZero, below_not_kept, _, ⟨1, 2, _, all⟩, 1, ⟨2, _, all⟩, 2, ⟨_, all⟩, _, all, (), trivial, 1, rfl, by decide, rfl⟩,
    ⟨below, 0, isZero, fun _ _ => True, 0, 0, (theBelow, 0), (), 1, fun ⟨z, h, h'⟩ => by cases h; cases h'⟩⟩

/-- A root that calls 1, and a law written behind them that calls 1 too. -/
def small : Source := [{ body := .call 1 .input (.num 0), kind := .root }, { body := .input }]
def smallLaw : Source := [{ body := .same .out (.call 1 .input (.num 0)), kind := .law 0 }]

theorem small_compiles : Compiles small := by
  rintro v d e ⟨D, hD, h⟩
  match d with
  | 0 => cases hD; simp [Term.names] at h; rw [h.2]; decide
  | 1 => cases hD; cases h
  | d + 2 => cases hD
theorem small_added : ∀ D ∈ smallLaw, D.kind.added = true := by decide
theorem small_names : ∃ v d e, ∃ _ : names small v d e, True := ⟨.call, 0, 1, ⟨_, rfl, .head _⟩, trivial⟩
theorem small_member : ∃ D, ∃ _ : D ∈ smallLaw, True := ⟨_, .head _, trivial⟩
theorem small_law_calls : ∃ d e, 2 ≤ d ∧ calls (small ++ smallLaw) d e := ⟨2, 1, by decide, .call, _, rfl, .head _⟩
theorem small_subject : Subject small 1 := ⟨0, ⟨_, rfl, rfl⟩, .step (.refl 0) ⟨.call, _, rfl, .head _⟩⟩

theorem one_pass.case : case% one_pass covering ∃ d e, src.length ≤ d ∧ calls (src ++ new) d e :=
  ⟨⟨small, smallLaw, small_compiles, small_added, small_names, small_member, small_law_calls⟩,
    ⟨[], [{ body := .input, kind := .root }], fun h => h.1 0 (by decide) ⟨0, ⟨_, rfl, rfl⟩, .refl _⟩⟩⟩
theorem one_pass.case2 : case% one_pass at 2 covering ∃ d e, src.length ≤ d ∧ calls (src ++ new) d e :=
  ⟨⟨small, smallLaw, small_compiles, small_added, 2, by decide, small_names, small_member, small_law_calls⟩,
    ⟨[], [{ body := .input, kind := .root }], 0, fun h => h ⟨0, ⟨_, rfl, rfl⟩, .refl _⟩⟩⟩
theorem one_pass.case3 : case% one_pass at 3 covering ¬ isRoot src f ∧ Subject src f :=
  ⟨⟨small, smallLaw, small_compiles, small_added, 1, by decide, small_names, small_member,
      (fun ⟨_, h, h'⟩ => by cases h; cases h'), small_subject⟩,
    ⟨[{ body := .input }], [{ body := .call 0 .input .input, kind := .root }], 0, fun h => by
      obtain ⟨r, ⟨D, hD, hk⟩, _⟩ := h.1 ⟨1, ⟨_, rfl, rfl⟩, .step (.refl 1) ⟨.call, _, rfl, .head _⟩⟩
      match r with
      | 0 => cases hD; cases hk
      | r + 1 => cases hD⟩⟩
theorem one_pass.case4 : case% one_pass at 4 covering ∃ d e, src.length ≤ d ∧ calls (src ++ new) d e :=
  ⟨⟨small, smallLaw, small_compiles, small_added, .case, .acceptedByLaws, by decide, small_names, small_member, small_law_calls⟩,
    ⟨[], [], .case, .aLaw, by decide⟩⟩

/-- No definition is given a grade that has no law. -/
def lawless : Source := [{ body := .same .input (.num 0), kind := .root, variants := 2 }]
theorem lawless_rejected (g : Grade) : ¬ Given lawless 0 0 g := fun h => by
  obtain ⟨l, hl, _⟩ := given_has_a_law_that_looks h
  have : lawsOf lawless 0 = [] := by decide
  rw [this] at hl; cases hl

end Spec3.Source

namespace Spec3.Pool

/-- One slot in use, at generation 3. -/
def one : Table := [⟨.occupied, 3⟩]

theorem one_spent : Spent (0, 0) one := ⟨_, rfl, .inl (by decide)⟩
theorem empty_unspent {h} : ¬ Spent h [] := fun ⟨_, h, _⟩ => nomatch h

theorem law_accepts_never_raising.case : case% law_accepts_never_raising covering live t h = true :=
  ⟨⟨one, (0, 3), (0, 4), by decide, by decide⟩, ⟨one, (0, 3), (0, 3), by decide⟩⟩

theorem spent_kept.case : case% spent_kept covering h.2 < M :=
  ⟨⟨9, one, (0, 3), by decide, by decide⟩, ⟨9, [], (0, 3), empty_unspent⟩⟩
theorem spent_kept.case2 : case% spent_kept at 2 covering live t h = true ∧ h.2 < M :=
  ⟨⟨9, one, (0, 3), (0, 0), one_spent, by decide, by decide⟩, ⟨9, [], (0, 3), (0, 0), empty_unspent⟩⟩
theorem spent_kept.case3 : case% spent_kept at 3 covering h.2 < M :=
  ⟨⟨9, one, (0, 3), by decide, by decide⟩, ⟨9, [], (0, 3), empty_unspent⟩⟩
theorem spent_kept.case4 : case% spent_kept at 4 covering live t h = true ∧ h.2 < M :=
  ⟨⟨9, one, (0, 3), (0, 0), one_spent, by decide, by decide⟩, ⟨9, [], (0, 3), (0, 0), empty_unspent⟩⟩

theorem law_determines_liveness.case : case% law_determines_liveness covering o ≠ o' ∧ live t h = true :=
  ⟨⟨one, (0, 3), freeWith (nextRight 3) one (0, 3), freeWith (nextWrap 3) one (0, 3),
      (right_and_wrap_both_pass ..).1, (right_and_wrap_both_pass ..).2,
      ⟨(0, 0), by decide, trivial⟩, ⟨(0, 0), by decide, trivial⟩, by decide, by decide⟩,
    ⟨[], (0, 0), ([], true), ([], false), fun h => absurd h.1 (by decide)⟩⟩

theorem alloc_keeps_spent.case : case% alloc_keeps_spent covering (alloc t).1 ≠ t :=
  ⟨⟨[⟨.free, 4⟩], (0, 3), ⟨_, rfl, .inl (by decide)⟩, by decide⟩,
    ⟨[], (0, 5), fun ⟨_, h, h'⟩ => by cases h; revert h'; decide⟩⟩

/-- The handle is freed, the slot is used again, and somebody frees the old handle once more. -/
theorem laws_keep_promise.case : case% laws_keep_promise covering
    ∃ h', live (ops.foldl (applyWith free) (free t h).1) h' = true :=
  ⟨⟨freeWith (nextRight 9), (spent_kept 9).1, one, (0, 3), by decide, [.alloc, .free (0, 3)], ⟨one, (0, 3), by decide, trivial⟩,
      ⟨one, (0, 0), (0, 0), one_spent, trivial⟩, (0, 4), by decide⟩,
    ⟨fun t _ => (t, true), one, (0, 3), [], by decide⟩⟩

theorem freed_stays_dead.case : case% freed_stays_dead covering ∃ h', live (run (nextRight M) t (.free h :: ops)) h' = true :=
  ⟨⟨9, one, (0, 3), by decide, [.alloc, .free (0, 3)], (0, 4), by decide⟩, ⟨9, [], (0, 0), [.alloc], by decide⟩⟩

/-- A counter, and whether it is even: kept by counting on, and coarser than the number. -/
def evenly (s : Nat) : Bool := s % 2 == 0
def addOne (s : Nat) (_ : Unit) : Nat := s + 1

theorem evenly_same (ops : List Unit) : ∀ s s', s % 2 = s' % 2 → evenly (ops.foldl addOne s) = evenly (ops.foldl addOne s') := by
  induction ops with
  | nil => intro s s' h; simp [evenly, h]
  | cons _ ops ih => intro s s' h; exact ih _ _ (by simp only [addOne]; omega)

theorem same_is_congruence.case : case% same_is_congruence covering s ≠ s' ∧ ∃ op, obs (step s op) ≠ obs s :=
  ⟨⟨Nat, Unit, Bool, addOne, evenly, 0, 2, fun ops => evenly_same ops 0 2 rfl, ⟨[()], trivial⟩, by decide, (), by decide⟩,
    ⟨Nat, Unit, Bool, addOne, evenly, 0, 1, fun h => absurd h.1 (by decide)⟩⟩

theorem same_is_coarsest.case : case% same_is_coarsest covering s ≠ s' ∧ ∃ a b, ¬ R a b :=
  ⟨⟨Nat, Unit, Bool, addOne, evenly, fun a b => a % 2 = b % 2, fun _ _ h => by simp [evenly, h],
      fun _ _ _ h => by simp only [addOne]; omega, 0, 2, rfl, ⟨0, 2, rfl, trivial⟩,
      ⟨0, 2, (), rfl, trivial⟩, by decide, 0, 1, by decide⟩,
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
