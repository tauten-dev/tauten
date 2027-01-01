/-!
# Page 4, sections 4.1, 4.3, 4.4: laws, outcomes, determination

Readings chosen here: a function that may not return is `X → Option Y`; `L_f` is a relation; where `f`
does not return, "`y` looks like `f(x)`" is false (the page writes `f(x)` without saying what it is then).
-/
namespace Spec3.Laws

variable {X Y Z C : Type}

/-- `Sat(L)`: every function that returns everywhere and passes the laws. -/
def Sat (L : X → Y → Prop) (g : X → Option Y) : Prop := ∀ x, ∃ y, g x = some y ∧ L x y

/-- `Det_{α,D}(f)` -/
def Det (L : X → Y → Prop) (α : Y → Z) (D : X → Prop) (f : X → Option Y) : Prop :=
  ∀ x, D x → ∀ y, L x y → ∃ z, f x = some z ∧ α y = α z

/-- `Det_{id,X}(f)` -/
abbrev Determined (L : X → Y → Prop) (f : X → Option Y) : Prop := Det L id (fun _ => True) f

/-- `Out(f, C)` -/
def Out (L : X → Y → Prop) (cls : Y → C) (c : C) : Prop := ∃ x, ∀ y, L x y → cls y = c

/-- A function that always gives `y`. -/
abbrev const (y : Y) : X → Option Y := fun _ => some y

/-! ## Outcomes -/

/-- 4.3: if `Out(f, c)` is shown, no function that never gives `c` passes the laws. -/
theorem out_excludes {L : X → Y → Prop} {cls : Y → C} {c} (h : Out L cls c) {g}
    (hg : ∀ x y, g x = some y → cls y ≠ c) : ¬ Sat L g := by
  obtain ⟨x, hx⟩ := h
  intro hs
  obtain ⟨y, hy, hl⟩ := hs x
  exact hg x y hy (hx y hl)

/-- **Countermodel: a law that accepts nothing at one input forces every outcome there.** Rule NV passes
for both classes, with one and the same case. -/
theorem out_vacuous : ∃ L : Bool → Bool → Prop, (∀ c, Out L id c) ∧ ∀ g, ¬ Sat L g :=
  ⟨fun _ _ => False, fun _ => ⟨true, fun _ h => h.elim⟩, fun g h => by obtain ⟨_, _, h⟩ := h true; exact h⟩

/-- Rule NV with its case also run: the function returns at the case, its law accepts the answer, and the
answer has the class. -/
def OutRun (L : X → Y → Prop) (cls : Y → C) (f : X → Option Y) (c : C) : Prop :=
  ∃ x, (∃ y, f x = some y ∧ L x y ∧ cls y = c) ∧ ∀ y, L x y → cls y = c

/-- "`α = cls`, `D` a set of cases with one of each class: this is exactly rule NV" is true for functions
that pass their laws. -/
theorem nv_is_determination {L : X → Y → Prop} {cls : Y → C} {f} (hf : Sat L f) (c : C) :
    Out L cls c ↔ ∃ x, (∃ y, f x = some y ∧ cls y = c) ∧ Det L cls (fun x' => x' = x) f := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hl⟩ := hf x
    exact ⟨x, ⟨y, hy, hx y hl⟩, fun _ e y' hy' => ⟨y, e ▸ hy, by rw [hx y hl, hx y' (e ▸ hy')]⟩⟩
  · rintro ⟨x, ⟨y, hy, hc⟩, hd⟩
    refine ⟨x, fun y' hy' => ?_⟩
    obtain ⟨z, hz, e⟩ := hd x rfl y' hy'
    rw [hy] at hz; cases hz; rw [e, hc]

/-- Without that hypothesis it is false: `Out` holds and no case of the class exists. -/
theorem nv_is_determination_needs_sat : ∃ (L : Bool → Bool → Prop) (f : Bool → Option Bool) (c : Bool),
    Out L id c ∧ ¬ ∃ x, (∃ y, f x = some y ∧ id y = c) ∧ Det L id (fun x' => x' = x) f :=
  ⟨fun _ _ => False, const false, true, ⟨true, fun _ h => h.elim⟩, by rintro ⟨x, ⟨y, h, h'⟩, _⟩; simp_all [const]⟩

/-! ## Determination -/

/-- **A1, as written.** -/
theorem a1 {L : X → Y → Prop} {f : X → Option Y} (_hf : Sat L f) (hd : Determined L f) (g : X → Option Y) :
    g = f ∨ (¬ Sat L g ∧ ∃ x, ¬ ∃ y, g x = some y ∧ L x y) := by
  by_cases h : Sat L g
  · left; funext x
    obtain ⟨y, hy, hl⟩ := h x
    obtain ⟨z, hz, e⟩ := hd x trivial y hl
    rw [hy, hz]; exact congrArg some e
  · exact .inr ⟨h, Classical.not_forall.1 h⟩

/-- `Sat(L_f) = {f}`, with the hypothesis the page leaves out where it says so. -/
theorem sat_singleton {L : X → Y → Prop} {f : X → Option Y} (hf : Sat L f) (hd : Determined L f) (g) :
    Sat L g ↔ g = f :=
  ⟨fun h => (a1 hf hd g).resolve_right fun h' => h'.1 h, fun h => h ▸ hf⟩

/-- **Countermodel to "then `Sat(L_f) = {f}`"** as it stands after the definition: the law `false`
determines every function, and nothing satisfies it. -/
theorem determined_by_false : ∃ (L : Unit → Bool → Prop) (f : Unit → Option Bool),
    Determined L f ∧ ¬ Sat L f := ⟨fun _ _ => False, const true, fun _ _ _ h => h.elim, fun h => by
  obtain ⟨_, _, h⟩ := h (); exact h⟩

/-- **A2, as written**, with "the laws" read as one relation before and after the commit. It does not need
that the old function passed its laws. -/
theorem a2 {L : X → Y → Prop} {f f' : X → Option Y} (hd : Determined L f) (hf' : Sat L f') : f' = f := by
  funext x
  obtain ⟨y, hy, hl⟩ := hf' x
  obtain ⟨z, hz, e⟩ := hd x trivial y hl
  rw [hy, hz]; exact congrArg some e

/-- **Countermodel: A2 with "hash for hash" read as the hash of the law's own text.** The text of the law
says "the output is `helper(x)`"; the commit changes `helper`. Text unchanged, both versions determined and
passing, and the behaviour changed. -/
theorem a2_fails_for_text : ∃ (meaning : (Bool → Bool) → Bool → Bool → Prop) (h h' : Bool → Bool)
    (f f' : Bool → Option Bool),
    Determined (meaning h) f ∧ Sat (meaning h) f ∧ Determined (meaning h') f' ∧ Sat (meaning h') f' ∧ f ≠ f' :=
  ⟨fun h x y => y = h x, id, not, fun x => some x, fun x => some !x,
    fun x _ y h => ⟨x, rfl, h⟩, fun x => ⟨x, rfl, rfl⟩, fun x _ y h => ⟨!x, rfl, h⟩, fun x => ⟨_, rfl, rfl⟩,
    fun h => by simpa using congrFun h true⟩

/-! ## The grades -/

/-- `Mut(f)` for a set `M` of mutants. -/
def Mut (L : X → Y → Prop) (α : Y → Z) (M : (X → Option Y) → Prop) (f : X → Option Y) : Prop :=
  ∀ m, M m → (∃ x, ¬ ∃ y, m x = some y ∧ L x y) ∨ ∀ x, (m x).map α = (f x).map α

/-- "`Det_{α,X}` implies `Mut`", for every observation. -/
theorem det_implies_mut {L : X → Y → Prop} {α : Y → Z} {f} (hd : Det L α (fun _ => True) f) (M) :
    Mut L α M f := by
  intro m _
  by_cases h : Sat L m
  · right; intro x
    obtain ⟨y, hy, hl⟩ := h x
    obtain ⟨z, hz, e⟩ := hd x trivial y hl
    rw [hy, hz]; exact congrArg some e
  · exact .inl (Classical.not_forall.1 h)

/-- "`determined` implies `outcomes` when each class has a case (then the case needs only a run)". -/
theorem determined_implies_out {L : X → Y → Prop} {cls : Y → C} {f x y c} (hd : Determined L f)
    (hx : f x = some y) (hc : cls y = c) : Out L cls c := by
  refine ⟨x, fun y' hy' => ?_⟩
  obtain ⟨z, hz, e⟩ := hd x trivial y' hy'
  rw [hx] at hz; cases hz; rw [show y' = y from e, hc]

/-- "`mutants` and `outcomes` are incomparable": both directions. -/
theorem mutants_outcomes_incomparable :
    (∃ (L : Bool → Bool → Prop) (f : Bool → Option Bool) (M : (Bool → Option Bool) → Prop),
      Sat L f ∧ (∃ m, M m) ∧ Mut L id M f ∧ ¬ ∀ c, Out L id c) ∧
    (∃ (L : Bool × Bool → Bool → Prop) (f : Bool × Bool → Option Bool) (M : (Bool × Bool → Option Bool) → Prop),
      Sat L f ∧ (∀ c, Out L id c) ∧ ¬ Mut L id M f) := by
  constructor
  · refine ⟨fun x y => y = true → x = true, some, fun m => m = const true, fun x => ⟨x, rfl, id⟩, ⟨_, rfl⟩, ?_, ?_⟩
    · rintro m rfl; left; exact ⟨false, by rintro ⟨y, h, h'⟩; cases h; exact absurd (h' rfl) (by decide)⟩
    · intro h; obtain ⟨x, hx⟩ := h true; exact absurd (hx false (by simp)) (by decide)
  · refine ⟨fun x y => x.2 = true → y = x.1, fun x => some x.1, fun m => m = fun x => some (x.1 && x.2),
      fun x => ⟨_, rfl, fun _ => rfl⟩, fun c => ⟨(c, true), fun y h => h rfl⟩, ?_⟩
    intro h
    rcases h _ rfl with ⟨x, hx⟩ | h
    · exact hx ⟨_, rfl, fun h => by simp [h]⟩
    · exact absurd (h (true, false)) (by decide)

/-- `Mut` is not determination restricted to the answers of mutants: a mutant killed at one input may be
accepted, with another answer, at a second one. -/
theorem mut_is_not_pointwise : ∃ (L : Bool → Bool → Prop) (f m : Bool → Option Bool),
    Sat L f ∧ Mut L id (· = m) f ∧ ∃ x y, m x = some y ∧ L x y ∧ f x ≠ some y := by
  refine ⟨fun x y => x = false ∨ y = false, const false, const true, fun _ => ⟨_, rfl, .inr rfl⟩, ?_,
    false, true, rfl, .inl rfl, by decide⟩
  rintro _ rfl; left; exact ⟨true, by rintro ⟨y, h, h'⟩; cases h; simp at h'⟩

/-- **Countermodel: `determined (explored)` is not `determined`.** Every accepted answer of size at most
`b` is `f`'s, and another function passes the same law. So A1, and with it "a determined function needs no
mutant", does not apply to the explored grade. -/
theorem bounded_determination_is_not_unique (b : Nat) : ∃ (L : Unit → Nat → Prop) (f g : Unit → Option Nat),
    Sat L f ∧ (∀ x y, y ≤ b → L x y → f x = some y) ∧ Sat L g ∧ g ≠ f := by
  refine ⟨fun _ y => y = 0 ∨ y = b + 1, const 0, const (b + 1), fun _ => ⟨0, rfl, .inl rfl⟩, ?_,
    fun _ => ⟨b + 1, rfl, .inr rfl⟩, fun h => ?_⟩
  · rintro _ y hy (rfl | rfl)
    · rfl
    · omega
  · have := congrFun h (); simp [const] at this

/-! ## "Det holds by the shape of the law" (4.7) and item 4 of Theorem G (page 9) -/

/-- What the form `out == e(x)` gives: at most one answer is accepted. It does not mention `f`. -/
def Functional (L : X → Y → Prop) : Prop := ∀ x y y', L x y → L x y' → y = y'

theorem shape_is_functional (e : X → Y) : Functional (fun x y => y = e x) := by
  rintro x y y' rfl rfl; rfl

/-- **Countermodel: the shape does not determine the function it is attached to.** The law `out == x` is
attached to a function that disagrees with it at one input, which a sampler can miss. The law has the
determining form, and another function satisfies it; so "no function other than `f` satisfies its laws" is
false. -/
theorem shape_does_not_determine : ∃ (e : Nat → Nat) (f g : Nat → Option Nat),
    Functional (fun x y => y = e x) ∧ (∀ x, x < 1000 → f x = some (e x)) ∧
    ¬ Determined (fun x y => y = e x) f ∧ Sat (fun x y => y = e x) g ∧ g ≠ f := by
  refine ⟨id, fun x => if x = 1000 then some 0 else some x, some, shape_is_functional id, ?_, ?_,
    fun x => ⟨x, rfl, rfl⟩, ?_⟩
  · intro x hx; simp only [id]; rw [ite_eq_right (by omega)]
  · intro h
    obtain ⟨z, hz, e⟩ := h 1000 trivial 1000 rfl
    simp only [↓reduceIte, Option.some.injEq] at hz; simp only [id] at e; omega
  · intro h; have := congrFun h 1000; simp at this

/-- **Repair**: the shape and the law, both for all inputs, give determination, and then item 4 of G. -/
theorem g4_repaired {L : X → Y → Prop} {f : X → Option Y} (hs : Functional L) (hf : Sat L f) :
    Determined L f ∧ ∀ g, Sat L g ↔ g = f := by
  have hd : Determined L f := by
    intro x _ y hy
    obtain ⟨z, hz, hl⟩ := hf x
    exact ⟨z, hz, hs x y z hy hl⟩
  exact ⟨hd, sat_singleton hf hd⟩

/-- When `Det_{id,X}(f)` itself was shown for all inputs and answers, item 4 holds with no more. -/
theorem g4_full {L : X → Y → Prop} {f : X → Option Y} (hd : Determined L f) (g) (hg : Sat L g) : g = f :=
  a2 hd hg

/-- "What no grade shows": the graph of any function, right or wrong, determines it. -/
theorem restated_code_is_determined (f : X → Y) :
    Determined (fun x y => y = f x) (fun x => some (f x)) ∧ Sat (fun x y => y = f x) (fun x => some (f x)) :=
  ⟨fun x _ _ h => ⟨f x, rfl, h⟩, fun x => ⟨f x, rfl, rfl⟩⟩

/-! ## Wrong laws and wrong functions against the adequacy criteria

`right` says whether a number is even. Each pair is what an author who wants green would write. -/

def right (x : Nat) : Option Bool := some (x % 2 == 0)
def lawTrue (_ : Nat) (_ : Bool) : Prop := True
def lawFalse (_ : Nat) (_ : Bool) : Prop := False
/-- "whatever is accepted is valid" -/
def lawSafe (x : Nat) (y : Bool) : Prop := y = true → x % 2 = 0
/-- speaks about one input only -/
def lawOnePoint (x : Nat) (y : Bool) : Prop := x = 0 → y = true
/-- right at two inputs, silent elsewhere -/
def lawTwoPoints (x : Nat) (y : Bool) : Prop := (x = 0 → y = true) ∧ (x = 1 → y = false)

/-- Rule NV with its case run rejects the first four laws. -/
theorem weak_laws_rejected_by_outcomes :
    (¬ ∀ c, OutRun lawTrue id right c) ∧ (¬ ∀ c, OutRun lawFalse id right c) ∧
    (¬ ∀ c, OutRun lawSafe id right c) ∧ (¬ ∀ c, OutRun lawOnePoint id right c) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, h⟩ := h true; exact absurd (h false trivial) (by decide)
  · obtain ⟨_, ⟨_, _, h, _⟩, _⟩ := h true; exact h
  · obtain ⟨_, _, h⟩ := h true; exact absurd (h false (by simp [lawSafe])) (by decide)
  · obtain ⟨_, _, h⟩ := h false
    exact absurd (h true (fun _ => rfl)) (by decide)

/-- Rule NV as written lets the law that accepts nothing through. -/
theorem lawFalse_passes_written_nv : ∀ c, Out lawFalse id c := fun _ => ⟨0, fun _ h => h.elim⟩

/-- The fifth passes rule NV and is rejected by determination only. -/
theorem lawTwoPoints_needs_determination :
    (∀ c, OutRun lawTwoPoints id right c) ∧ ¬ Determined lawTwoPoints right := by
  constructor
  · intro c; cases c
    · exact ⟨1, ⟨false, rfl, ⟨by simp, by simp⟩, rfl⟩, fun y h => h.2 rfl⟩
    · exact ⟨0, ⟨true, rfl, ⟨by simp, by simp⟩, rfl⟩, fun y h => h.1 rfl⟩
  · intro h
    obtain ⟨z, hz, e⟩ := h 2 trivial false ⟨by simp, by simp⟩
    simp [right] at hz; simp_all

/-- Wrong functions under a determining law: always refuses, always accepts, does not return, wrong at one
far input. None of them passes. -/
theorem wrong_functions_rejected : ∀ g ∈ [(const false : Nat → Option Bool), const true, fun _ => none,
    fun x => if x = 1000003 then some true else right x], ¬ Sat (fun x y => y = (x % 2 == 0)) g := by
  intro g hg h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · obtain ⟨y, h1, h2⟩ := h 0; cases h1; exact absurd h2 (by decide)
  · obtain ⟨y, h1, h2⟩ := h 1; cases h1; exact absurd h2 (by decide)
  · obtain ⟨y, h1, _⟩ := h 0; cases h1
  · obtain ⟨y, h1, h2⟩ := h 1000003
    simp only [↓reduceIte] at h1; cases h1; exact absurd h2 (by decide)

/-! ## The obligation "a decision owes a law" has no finite solution -/

/-- 4.3 and 4.6 as written: every function that returns `bool` is a decision, every decision owes a law,
and a law is a function that returns `bool` and takes the subject's inputs **and** its output. If laws are
themselves functions of a kernel crate, each has a law with a larger input, so no finite non-empty set of
functions owes nothing. `size` is the size of the input type. -/
theorem law_of_law_regress {F : Type} (size : F → Nat) (decisions : List F)
    (hlaw : ∀ f ∈ decisions, ∃ l ∈ decisions, size f < size l) : decisions = [] := by
  have bound : ∀ l : List F, ∃ b, ∀ f ∈ l, size f ≤ b := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨max b (size a), fun f hf => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · omega
      · have := hb f hf; omega
  obtain ⟨b, hb⟩ := bound decisions
  have climb : ∀ n, (∃ f ∈ decisions, n ≤ size f) ∨ decisions = [] := by
    intro n
    induction n with
    | zero =>
      cases decisions with
      | nil => exact .inr rfl
      | cons a l => exact .inl ⟨a, List.mem_cons_self .., Nat.zero_le _⟩
    | succ n ih =>
      rcases ih with ⟨f, hf, hn⟩ | h
      · obtain ⟨l, hl, hlt⟩ := hlaw f hf; exact .inl ⟨l, hl, by omega⟩
      · exact .inr h
  rcases climb (b + 1) with ⟨f, hf, hn⟩ | h
  · have := hb f hf; omega
  · exact h

end Spec3.Laws
