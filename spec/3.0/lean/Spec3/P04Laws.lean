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

/-- **The rule with its run.** Without the run, a law that accepts nothing at one input has every outcome forced there. With
it, an outcome is shown only where the function returned and the law accepted the answer; and what was shown excludes every
function that never gives the outcome. -/
theorem out_needs_sat :
    (∀ {X Y C : Type} (L : X → Y → Prop) (cls : Y → C) (x : X), (∀ y, ¬ L x y) → ∀ c, Out L cls c) ∧
    (∀ {X Y C : Type} (L : X → Y → Prop) (cls : Y → C) (f : X → Option Y) (c : C), OutRun L cls f c →
      ∃ x y, f x = some y ∧ L x y ∧ cls y = c) ∧
    ∀ {X Y C : Type} (L : X → Y → Prop) (cls : Y → C) (f : X → Option Y) (c : C), OutRun L cls f c →
      ∀ g : X → Option Y, (∀ x y, g x = some y → cls y ≠ c) → ¬ Sat L g :=
  ⟨fun _ _ x h _ => ⟨x, fun y hy => absurd hy (h y)⟩, fun _ _ _ _ ⟨x, ⟨y, h⟩, _⟩ => ⟨x, y, h⟩,
    fun _ _ _ _ ⟨x, _, h⟩ _ hg => out_excludes ⟨x, h⟩ hg⟩

/-- **The statement above as first written had a premise that nothing meets**: it named one law under which every outcome is
forced and none is shown. Such a law accepts no answer at any input where it forces an outcome. -/
theorem forced_and_never_shown {L : Bool → Bool → Prop} (h : (∀ c, Out L id c) ∧ ∀ f c, ¬ OutRun L id f c) {c x}
    (hx : ∀ y, L x y → id y = c) (y) : ¬ L x y :=
  fun hy => h.2 (const y) c ⟨x, ⟨y, rfl, hy, hx y hy⟩, hx⟩

/-- **Countermodel: the claim about every answer, tried on a list of answers.** Whatever finite list a sampler or a
bounded search draws, there is a law that forces the outcome among the answers of the list, and a function that
passes the law and never gives the outcome. -/
theorem out_on_some_answers_misses (tried : List Nat) : ∃ (L : Unit → Nat → Prop) (f g : Unit → Option Nat),
    Sat L f ∧ f () = some 0 ∧ (∀ y ∈ tried, L () y → (y == 0) = true) ∧
    Sat L g ∧ ∀ y, g () = some y → (y == 0) ≠ true := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ y ∈ tried, y ≤ b := by
    induction tried with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨max a b, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := hb y hy; omega
  refine ⟨fun _ y => y = 0 ∨ y = b + 1, const 0, const (b + 1), fun _ => ⟨0, rfl, .inl rfl⟩, rfl, ?_,
    fun _ => ⟨b + 1, rfl, .inr rfl⟩, ?_⟩
  · rintro y hy (rfl | rfl)
    · rfl
    · have := hb _ hy; omega
  · rintro y h; cases h; simp

/-! ## Outcomes by position -/

/-- A place in an answer where a choice shows: the choice made there, or nothing when this answer has no such place. -/
abbrev Position (Y C : Type) := Y → Option C

/-- `c` is shown at the position `p`: at one input the function returns, the law accepts the answer, the answer has `c`
at `p`, and every answer that the law accepts there has it. -/
def OutAt (L : X → Y → Prop) (p : Position Y C) (f : X → Option Y) (c : C) : Prop :=
  ∃ x, (∃ y, f x = some y ∧ L x y ∧ p y = some c) ∧ ∀ y, L x y → p y = some c

/-! ## The positions of a type

A type is a node, with an edge for each field of each variant. A position is a way from the type of the answer to a
type inside it. -/

abbrev Types (K N : Type) := N → List (K × N)

/-- `Way g a p ns c`: the fields `p`, one after the other, lead from `a` to `c`, through the types `ns`. -/
inductive Way {K N : Type} (g : Types K N) : N → List K → List N → N → Prop
  | here (a) : Way g a [] [a] a
  | step {a b c field p ns} : (field, b) ∈ g a → Way g b p ns c → Way g a (field :: p) (a :: ns) c

/-- **Countermodel: every way is a position.** A type with a field of its own type has more ways than any list. -/
theorem all_positions_are_infinite : ∃ g : Types Nat Unit, ∀ listed : List (List Nat), ∃ p ns, Way g () p ns () ∧ p ∉ listed := by
  refine ⟨fun _ => [(0, ())], fun listed => ?_⟩
  have long : ∀ k, ∃ p ns, Way (fun _ : Unit => [(0, ())]) () p ns () ∧ p.length = k := by
    intro k
    induction k with
    | zero => exact ⟨_, _, .here _, rfl⟩
    | succ k ih => obtain ⟨p, ns, h, e⟩ := ih; exact ⟨_, _, .step (List.mem_singleton.2 rfl) h, by simp [e]⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ p ∈ listed, p.length ≤ b := by
    induction listed with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨max a.length b, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := hb y hy; omega
  obtain ⟨p, ns, h, e⟩ := long (b + 1)
  exact ⟨p, ns, h, fun hp => by have := hb p hp; omega⟩

variable {K N : Type} [DecidableEq N]

def without (closed : List N) (a : N) : List N := closed.filter (· ≠ a)

theorem without_shorter {closed : List N} {a : N} (h : a ∈ closed) : (without closed a).length < closed.length :=
  List.length_filter_lt_length_iff_exists.2 ⟨a, h, by simp⟩

/-- The positions that are owed. `closed` are the types not yet entered on this way: a type is not entered again
inside itself. -/
def positions (g : Types K N) (closed : List N) (a : N) : List (List K × N) :=
  if _h : a ∈ closed then
    ([], a) :: (g a).flatMap fun e => (positions g (without closed a) e.2).map fun p => (e.1 :: p.1, p.2)
  else []
termination_by closed.length
decreasing_by exact without_shorter ‹_›

/-- They are exactly the ways on which no type comes twice. `positions` returns a list, so they are finitely many. -/
theorem positions_spec (g : Types K N) (closed : List N) (a : N) (p : List K) (c : N) :
    (p, c) ∈ positions g closed a ↔ ∃ ns, Way g a p ns c ∧ ns.Nodup ∧ ∀ n ∈ ns, n ∈ closed := by
  induction p generalizing closed a with
  | nil =>
    rw [positions]
    constructor
    · intro h
      split at h
      · rename_i ha
        simp only [List.mem_cons, Prod.mk.injEq, true_and, List.mem_flatMap, List.mem_map, reduceCtorEq, false_and,
          and_false, exists_false, or_false] at h
        subst h; exact ⟨[c], .here _, by simp, by simpa using ha⟩
      · cases h
    · rintro ⟨ns, h, _, hc⟩
      cases h
      rw [dite_eq_left (hc _ (by simp))]; exact List.mem_cons_self ..
  | cons l p ih =>
    rw [positions]
    constructor
    · intro h
      split at h
      · rename_i ha
        simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or, List.mem_flatMap, List.mem_map] at h
        obtain ⟨⟨l', b⟩, he, ⟨p', c'⟩, hp, e⟩ := h
        simp only [List.cons.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
        obtain ⟨ns, hw, hn, hc⟩ := (ih _ _).1 hp
        refine ⟨a :: ns, .step he hw, List.nodup_cons.2 ⟨fun h => ?_, hn⟩, fun n hm => ?_⟩
        · have := List.mem_filter.1 (hc a h); simp at this
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact ha
          · exact (List.mem_filter.1 (hc n hm)).1
      · cases h
    · rintro ⟨ns, h, hn, hc⟩
      cases h with
      | step he hw =>
        rename_i b ns
        have hn := List.nodup_cons.1 hn
        rw [dite_eq_left (hc a (by simp))]
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨(l, b), he, List.mem_map.2 ⟨(p, c), ?_, rfl⟩⟩)
        refine (ih _ _).2 ⟨ns, hw, hn.2, fun n hm => List.mem_filter.2 ⟨hc n (List.mem_cons_of_mem _ hm), ?_⟩⟩
        have : n ≠ a := fun e => hn.1 (e ▸ hm)
        simpa using this

omit [DecidableEq N] in
/-- The rest of a way from a type on it. -/
theorem rest_of_way {g : Types K N} {a b c : N} {q ms} (hw : Way g b q ms c) : ms.Nodup → a ∈ ms →
    ∃ q' ms', Way g a q' ms' c ∧ ms'.Nodup ∧ ∀ m ∈ ms', m ∈ ms := by
  induction hw with
  | here d => intro _ h; cases List.mem_singleton.1 h; exact ⟨_, _, .here _, by simp, fun _ h => h⟩
  | @step d _ _ _ _ _ he hw ih =>
    intro hn h
    by_cases hd : a = d
    · subst hd; exact ⟨_, _, .step he hw, hn, fun _ h => h⟩
    · obtain ⟨q', ms', h1, h2, h3⟩ := ih (List.nodup_cons.1 hn).2 ((List.mem_cons.1 h).resolve_left hd)
      exact ⟨q', ms', h1, h2, fun m hm => List.mem_cons_of_mem _ (h3 m hm)⟩

/-- What the boundary leaves out is never a whole type: each type that the answer can hold has a position. -/
theorem every_type_has_a_position {g : Types K N} {closed : List N} {a c : N} {p ns} (h : Way g a p ns c)
    (hc : ∀ n ∈ ns, n ∈ closed) : ∃ q, (q, c) ∈ positions g closed a := by
  have short : ∃ q ms, Way g a q ms c ∧ ms.Nodup ∧ ∀ m ∈ ms, m ∈ ns := by
    clear hc
    induction h with
    | here a => exact ⟨_, _, .here a, by simp, fun _ h => h⟩
    | @step a b c l p ns he _ ih =>
      obtain ⟨q, ms, hw, hn, hs⟩ := ih
      by_cases ha : a ∈ ms
      · -- the way comes back to `a`: take the rest from there
        obtain ⟨q', ms', h1, h2, h3⟩ := rest_of_way hw hn ha
        exact ⟨q', ms', h1, h2, fun m hm => List.mem_cons_of_mem _ (hs m (h3 m hm))⟩
      · refine ⟨_, _, .step he hw, List.nodup_cons.2 ⟨ha, hn⟩, fun m hm => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hs m hm)
  obtain ⟨q, ms, hw, hn, hs⟩ := short
  exact ⟨q, (positions_spec ..).2 ⟨ms, hw, hn, fun m hm => hc m (hs m hm)⟩⟩

/-! ## The answers of a type, and rule NV

What the compiler knows of a type: its variants, and the types of the fields of each. A `struct` has one variant. From this
the positions and their choices are computed; nobody hands them in. -/

section Answers
variable {n : Nat}

/-- `n` types. For each its variants, and for each variant the types of its fields. -/
abbrev Decls (n : Nat) := Fin n → List (List (Fin n))

/-- The fields of each type: which variant, which field of it, and its type. -/
def fields (d : Decls n) : Types (Nat × Nat) (Fin n) := fun a =>
  (d a).zipIdx.flatMap fun (bs, v) => bs.zipIdx.map fun (b, i) => ((v, i), b)

/-- The positions of an answer of type `a`. -/
def positionsOf (d : Decls n) (a : Fin n) : List (List (Nat × Nat) × Fin n) := positions (fields d) (List.finRange n) a

/-- The choices that show at a position of type `a`: its variants, when there is more than one. -/
def choices (d : Decls n) (a : Fin n) : List Nat := if 2 ≤ (d a).length then List.range (d a).length else []

/-- A value: which variant, and its fields. -/
inductive Tree where
  | node (variant : Nat) (parts : List Tree)

/-- The value has the type. -/
inductive Has (d : Decls n) : Fin n → Tree → Prop
  | node {a v parts bs} : (d a)[v]? = some bs → parts.length = bs.length →
      (∀ (i : Nat) b t, bs[i]? = some b → parts[i]? = some t → Has d b t) → Has d a (.node v parts)

abbrev Answer (d : Decls n) (a : Fin n) := {t : Tree // Has d a t}

def Tree.variant : Tree → Nat
  | .node v _ => v
def Tree.parts : Tree → List Tree
  | .node _ parts => parts

/-- The value at the end of a way through the fields, if this value has the variants on it. -/
def Tree.follow : List (Nat × Nat) → Tree → Option Tree
  | [], t => some t
  | (v, i) :: p, t => if t.variant = v then (t.parts[i]?).bind (follow p) else none

/-- The choice that an answer shows at a position. -/
def choiceAt {d : Decls n} {a : Fin n} (p : List (Nat × Nat)) : Position (Answer d a) Nat :=
  fun t => (t.1.follow p).map Tree.variant

/-- **The positions of a type** are exactly the ways through its fields on which no type comes twice. -/
theorem positions_exact (d : Decls n) (a : Fin n) (p : List (Nat × Nat)) (c : Fin n) :
    (p, c) ∈ positionsOf d a ↔ ∃ ns, Way (fields d) a p ns c ∧ ns.Nodup :=
  (positions_spec ..).trans ⟨fun ⟨ns, h, h', _⟩ => ⟨ns, h, h'⟩, fun ⟨ns, h, h'⟩ => ⟨ns, h, h', fun _ _ => List.mem_finRange _⟩⟩

/-- **No type is left out**: if a way leads to a type, some position does. -/
theorem positions_whole {d : Decls n} {a c : Fin n} {p ns} (h : Way (fields d) a p ns c) : ∃ q, (q, c) ∈ positionsOf d a :=
  every_type_has_a_position h fun _ _ => List.mem_finRange _

/-- Rule NV: each choice of each position of the answer's type is shown. -/
def NV {d : Decls n} {a : Fin n} (L : X → Answer d a → Prop) (f : X → Option (Answer d a)) : Prop :=
  ∀ p ∈ positionsOf d a, ∀ c ∈ choices d p.2, OutAt L (choiceAt p.1) f c

/-- Under rule NV, whatever passes the laws gives every choice of every position at some input. -/
theorem nv_by_position {d : Decls n} {a : Fin n} {L : X → Answer d a → Prop} {f g : X → Option (Answer d a)}
    (h : NV L f) (hg : Sat L g) :
    ∀ p ∈ positionsOf d a, ∀ c ∈ choices d p.2, ∃ x y, g x = some y ∧ choiceAt p.1 y = some c := by
  intro p hp c hc
  obtain ⟨x, _, all⟩ := h p hp c hc
  obtain ⟨y, hy, hl⟩ := hg x
  exact ⟨x, y, hy, all y hl⟩

/-- `Result<bool, Malformed>`, `bool` and `Malformed`. -/
def resultTypes : Decls 3 := fun a => match a with
  | 0 => [[1], [2]]
  | 1 => [[], []]
  | 2 => [[]]

def okOf (b : Nat) (h : b < 2) : Answer resultTypes 0 := ⟨.node 0 [.node b []], by
  refine .node (bs := [1]) rfl rfl fun i b' t h1 h2 => ?_
  match i with
  | 0 =>
    cases h1; cases h2
    have : (resultTypes 1)[b]? = some [] := by match b with | 0 => rfl | 1 => rfl
    exact .node this rfl fun _ _ _ h => by simp at h
  | i + 1 => simp at h1⟩
def okFalse := okOf 0 (by decide)
def okTrue := okOf 1 (by decide)
def malformed : Answer resultTypes 0 := ⟨.node 1 [.node 0 []], by
  refine .node (bs := [2]) rfl rfl fun i b' t h1 h2 => ?_
  match i with
  | 0 => cases h1; cases h2; exact .node (bs := []) rfl rfl fun _ _ _ h => by simp at h
  | i + 1 => simp at h1⟩

/-- A check that answers "malformed", "no" or "yes". The first part of the input says whether it is well formed, the second
whether the answer should be yes. This one never says yes. -/
def neverYes (x : Bool × Bool) : Option (Answer resultTypes 0) := some (if x.1 then okFalse else malformed)
def neverYesLaw (x : Bool × Bool) (y : Answer resultTypes 0) : Prop :=
  (y = okTrue → x.2 = true) ∧ (y.1.variant = 1 ↔ x.1 = false)

theorem variant_of_result (y : Answer resultTypes 0) : y.1.variant = 0 ∨ y.1.variant = 1 := by
  obtain ⟨t, h⟩ := y
  cases h with
  | @node _ v _ _ h _ _ =>
    match v, h with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr rfl
    | v + 2, h => simp [resultTypes] at h

/-- **Countermodel: only the head of the type.** A function that never says yes passes its laws and has a case for `Ok` and
one for `Err`. By position it is rejected. -/
theorem head_classes_miss_the_answer :
    Sat neverYesLaw neverYes ∧ (∀ c ∈ choices resultTypes 0, OutAt neverYesLaw (choiceAt []) neverYes c) ∧
    (∀ x, neverYes x ≠ some okTrue) ∧ ¬ NV neverYesLaw neverYes := by
  have f : okFalse ≠ okTrue := fun h => by simp [okFalse, okTrue, okOf] at h
  have m : malformed ≠ okTrue := fun h => by simp [malformed, okTrue, okOf] at h
  have sat : Sat neverYesLaw neverYes := by
    rintro ⟨a, b⟩; cases a
    · exact ⟨_, rfl, fun h => absurd h m, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · exact ⟨_, rfl, fun h => absurd h f, ⟨fun h => (nomatch h), fun h => (nomatch h)⟩⟩
  refine ⟨sat, fun c hc => ?_, ?_, fun h => ?_⟩
  · have hc : c = 0 ∨ c = 1 := by
      have : c < 2 := by simpa [choices, resultTypes] using hc
      omega
    rcases hc with rfl | rfl
    · obtain ⟨y, hy, hl⟩ := sat (true, false)
      cases hy
      refine ⟨(true, false), ⟨_, rfl, hl, rfl⟩, fun y h => ?_⟩
      rcases variant_of_result y with e | e
      · exact congrArg some e
      · cases h.2.1 e
    · obtain ⟨y, hy, hl⟩ := sat (false, false)
      cases hy
      exact ⟨(false, false), ⟨_, rfl, hl, rfl⟩, fun y h => congrArg some (h.2.2 rfl)⟩
  · rintro ⟨a, b⟩ h; cases a
    · exact m (Option.some.inj h)
    · exact f (Option.some.inj h)
  · obtain ⟨⟨a, b⟩, ⟨y, hy, _, hc⟩, _⟩ := h ([(0, 0)], 1)
      ((positions_exact ..).2 ⟨[0, 1], .step (b := 1) (by decide) (.here _), by decide⟩) 1 (by decide)
    cases a <;> cases b <;> cases hy <;> exact absurd hc (by decide)

/-- Rule NV with positions that somebody hands in. -/
def NVgiven (L : X → Y → Prop) (owed : List (Position Y C × List C)) (f : X → Option Y) : Prop :=
  ∀ p ∈ owed, ∀ c ∈ p.2, OutAt L p.1 f c

/-- **Countermodel: positions from outside.** With an empty list the check that never says yes meets the rule. -/
theorem given_positions_can_be_empty : NVgiven (C := Nat) neverYesLaw [] neverYes ∧ ¬ NV neverYesLaw neverYes :=
  ⟨fun _ h => (nomatch h), head_classes_miss_the_answer.2.2.2⟩

end Answers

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

/-- `meaning defs` is the law when names stand for the definitions `defs`; `cone` holds every name it depends on. -/
def ReadsOnly {Name Def : Type} (meaning : (Name → Def) → X → Y → Prop) (cone : Name → Prop) : Prop :=
  ∀ defs defs', (∀ n, cone n → defs n = defs' n) → meaning defs = meaning defs'

/-- **A2.** The law determined the function, no definition in the law's cone changed, and the law holds of the new
function: then the new function is the old one. -/
theorem a2_cone {Name Def : Type} {meaning : (Name → Def) → X → Y → Prop} {cone : Name → Prop}
    (hr : ReadsOnly meaning cone) {defs defs' : Name → Def} (same : ∀ n, cone n → defs n = defs' n)
    {f f' : X → Option Y} (hd : Determined (meaning defs) f) (hf' : Sat (meaning defs') f') : f' = f :=
  a2 hd (hr defs defs' same ▸ hf')

/-! ## Functions that hand out a mutable reference

Two numbers `a` and `b` are lent to a function that returns one of the two loans. `true` stands for the loan of `a`.
Its answer as values is the number behind the loan and both numbers after the call. What a caller can do with the
answer is more: write through it. -/

def asValues (pick : Nat × Nat → Bool) (s : Nat × Nat) : Option (Nat × Nat × Nat) :=
  some (if pick s then s.1 else s.2, s)
def writeThrough (pick : Nat × Nat → Bool) (s : Nat × Nat) (v : Nat) : Nat × Nat :=
  if pick s then (v, s.2) else (s.1, v)

/-- **Countermodel: determination for a function that returns a loan.** One law determines the function, by values;
another function passes the same law; a caller that writes through the answer tells them apart. The second gives the
other loan exactly when both numbers are equal. -/
theorem loans_are_not_values : ∃ (L : Nat × Nat → Nat × Nat × Nat → Prop) (f g : Nat × Nat → Bool),
    Determined L (asValues f) ∧ Sat L (asValues f) ∧ Sat L (asValues g) ∧ asValues g = asValues f ∧
    ∃ s v, writeThrough f s v ≠ writeThrough g s v := by
  have e : asValues (fun s => s.1 != s.2) = asValues (fun _ => true) := by
    funext ⟨a, b⟩
    by_cases h : a = b <;> simp [asValues, h]
  refine ⟨fun s y => y = (s.1, s), fun _ => true, fun s => s.1 != s.2, fun s _ y h => ⟨_, rfl, h⟩,
    fun s => ⟨_, rfl, rfl⟩, ?_, e, (0, 0), 1, by decide⟩
  rw [e]; exact fun s => ⟨_, rfl, rfl⟩

/-- Inside the fragment: a caller that has the answer as a value, and nothing else of it, cannot tell two functions
apart that are equal on every value. -/
theorem values_decide_uses {f g : X → Option Y} (h : ∀ x, f x = g x) (use : X → Option Y → Z) :
    (fun x => use x (f x)) = fun x => use x (g x) := by
  funext x; rw [h x]

/-! ## Determination up to an observation -/

section Cong
variable {S Op R : Type} (step : S → Op → S × R) (α : S → Z)

/-- Every operation keeps the observation: states that look the same give the same answers and go on looking the same. -/
def Cong : Prop := ∀ s s' op, α s = α s' → (step s op).2 = (step s' op).2 ∧ α (step s op).1 = α (step s' op).1

/-- The answers of a sequence of operations, and how the state looks at the end. -/
def seen (s : S) : List Op → List R × Z
  | [] => ([], α s)
  | op :: ops => let r := step s op; (r.2 :: (seen r.1 ops).1, (seen r.1 ops).2)

theorem cong_seen (hc : Cong step α) : ∀ ops s s', α s = α s' → seen step α s ops = seen step α s' ops := by
  intro ops
  induction ops with
  | nil => intro s s' h; simp [seen, h]
  | cons op ops ih =>
    intro s s' h
    obtain ⟨h1, h2⟩ := hc s s' op h
    simp only [seen, h1, ih _ _ h2]

/-- **What the grade "up to `α`" needs.** If every operation keeps `α`, then two functions that pass laws which
determine up to `α` cannot be told apart by any later use. If one operation does not keep it, there are laws that
determine up to `α` and two functions that pass them, and that operation tells them apart. -/
theorem cong_required :
    (Cong step α → ∀ {X : Type} (L : X → S → Prop) (f g : X → Option S), Sat L f → Det L α (fun _ => True) f → Sat L g →
      ∀ x s s', f x = some s → g x = some s' → ∀ ops, seen step α s ops = seen step α s' ops) ∧
    (¬ Cong step α → ∃ (L : Unit → S → Prop) (s s' : S) (op : Op), Det L α (fun _ => True) (const s) ∧
      Sat L (const s) ∧ Sat L (const s') ∧ seen step α s [op] ≠ seen step α s' [op]) := by
  constructor
  · intro hc X L f g _ hd hg x s s' hs hs' ops
    obtain ⟨y, hy, hl⟩ := hg x
    obtain ⟨z, hz, e⟩ := hd x trivial y hl
    rw [hs'] at hy; rw [hs] at hz; cases hy; cases hz
    exact cong_seen step α hc ops s s' e.symm
  · intro hc
    apply Classical.byContradiction
    intro none
    refine hc fun s s' op h => Classical.byContradiction fun differ => none ?_
    refine ⟨fun _ y => α y = α s, s, s', op, fun _ _ y hy => ⟨s, rfl, hy⟩, fun _ => ⟨s, rfl, rfl⟩,
      fun _ => ⟨s', rfl, h.symm⟩, fun e => differ ?_⟩
    simpa [seen] using e

end Cong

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

/-- A law is **idle** when its verdict does not depend on the answer: at each input it accepts every answer or none. -/
def Idle (L : X → Y → Prop) : Prop := ∀ x y y', L x y ↔ L x y'

/-- **Countermodel: the grade `mutants` while every law is idle.** The law accepts everything. The one mutant never
returns, and that kills it. With no mutant at all the grade holds as well. -/
theorem idle_laws_get_a_grade : ∃ (L : Nat → Bool → Prop) (f m : Nat → Option Bool), Sat L f ∧ Idle L ∧ m ≠ f ∧
    Mut L id (· = m) f ∧ Mut L id (fun _ => False) f :=
  ⟨fun _ _ => True, const true, fun _ => none, fun _ => ⟨true, rfl, trivial⟩, fun _ _ _ => Iff.rfl,
    fun h => (nomatch congrFun h 0), fun m h => .inl ⟨0, by subst h; rintro ⟨_, h, _⟩; cases h⟩, fun _ h => h.elim⟩

/-- **What every grade needs beside its claim**: a mutant that a law kills by looking at the answer. At one input the laws
accept the function's answer and reject the mutant's. A mutant that gives no answer does not count. -/
def Looked (L : X → Y → Prop) (M : (X → Option Y) → Prop) (f : X → Option Y) : Prop :=
  ∃ m, M m ∧ ∃ x y y', f x = some y ∧ L x y ∧ m x = some y' ∧ ¬ L x y'

/-- A grade whose claim somebody hands in. -/
def Grade (shown : Prop) (L : X → Y → Prop) (M : (X → Option Y) → Prop) (f : X → Option Y) : Prop :=
  shown ∧ Looked L M f

/-- All laws of a function, as one. -/
def All (laws : List (X → Y → Prop)) (x : X) (y : Y) : Prop := ∀ l ∈ laws, l x y

/-- **Repair: no grade is given while every law is idle**, whatever its claim is. -/
theorem grade_has_a_law_that_looks {shown : Prop} {laws : List (X → Y → Prop)} {M} {f : X → Option Y}
    (h : Grade shown (All laws) M f) : ∃ l ∈ laws, ¬ Idle l := by
  obtain ⟨_, m, _, x, y, y', _, hy, _, hy'⟩ := h
  apply Classical.byContradiction
  intro none
  exact hy' fun l hl => Classical.byContradiction fun hn =>
    none ⟨l, hl, fun idle => hn ((idle x y y').1 (hy l hl))⟩

/-- **It costs a determined function nothing**, as soon as one mutant gives an answer that looks different. -/
theorem determined_is_looked_at {L : X → Y → Prop} {α : Y → Z} {f m : X → Option Y} {M : (X → Option Y) → Prop} {x y'}
    (hf : Sat L f) (hd : Det L α (fun _ => True) f) (hm : M m) (hy' : m x = some y')
    (differs : (f x).map α ≠ some (α y')) : Looked L M f := by
  obtain ⟨y, hy, hl⟩ := hf x
  refine ⟨m, hm, x, y, y', hy, hl, hy', fun h => differs ?_⟩
  obtain ⟨z, hz, e⟩ := hd x trivial y' h
  rw [hz]; exact congrArg some e.symm

/-- "`determined` implies `outcomes` when each class has a case (then the case needs only a run)". -/
theorem determined_implies_out {L : X → Y → Prop} {cls : Y → C} {f x y c} (hd : Determined L f)
    (hx : f x = some y) (hc : cls y = c) : Out L cls c := by
  refine ⟨x, fun y' hy' => ?_⟩
  obtain ⟨z, hz, e⟩ := hd x trivial y' hy'
  rw [hx] at hz; cases hz; rw [show y' = y from e, hc]

/-- "`mutants` and `outcomes` are incomparable": both directions, each with a law that looks. -/
theorem mutants_outcomes_incomparable :
    (∃ (L : Bool → Bool → Prop) (f : Bool → Option Bool) (M : (Bool → Option Bool) → Prop),
      Sat L f ∧ Grade (Mut L id M f) L M f ∧ ¬ ∀ c, Out L id c) ∧
    (∃ (L : Bool × Bool → Bool → Prop) (f : Bool × Bool → Option Bool) (M : (Bool × Bool → Option Bool) → Prop),
      Sat L f ∧ Grade (∀ c, Out L id c) L M f ∧ ¬ Mut L id M f) := by
  constructor
  · refine ⟨fun x y => y = true → x = true, some, fun m => m = const true, fun x => ⟨x, rfl, id⟩,
      ⟨?_, _, rfl, false, false, true, rfl, id, rfl, fun h => absurd (h rfl) (by decide)⟩, ?_⟩
    · rintro m rfl; left; exact ⟨false, by rintro ⟨y, h, h'⟩; cases h; exact absurd (h' rfl) (by decide)⟩
    · intro h; obtain ⟨x, hx⟩ := h true; exact absurd (hx false (by simp)) (by decide)
  · refine ⟨fun x y => x.2 = true → y = x.1, fun x => some x.1,
      fun m => m = (fun x => some (x.1 && x.2)) ∨ m = fun x => some !x.1,
      fun x => ⟨_, rfl, fun _ => rfl⟩, ⟨fun c => ⟨(c, true), fun y h => h rfl⟩,
        _, .inr rfl, (true, true), true, false, rfl, fun _ => rfl, rfl, fun h => absurd (h rfl) (by decide)⟩, ?_⟩
    intro h
    rcases h _ (.inl rfl) with ⟨x, hx⟩ | h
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

/-- What a claim about runs does force of a step function: a run that makes `φ` true has made a request that can
make it true. `perform` is what the world does with a request, and only the requests in `can` change whether `φ` holds. -/
theorem effect_forces_request {W Req : Type} (perform : W → Req → W) (φ : W → Prop) (can : Req → Prop)
    (others : ∀ w r, ¬ can r → φ (perform w r) → φ w) (run : List Req) (w : W)
    (before : ¬ φ w) (after : φ (run.foldl perform w)) : ∃ r ∈ run, can r := by
  induction run generalizing w with
  | nil => exact absurd after before
  | cons r rest ih =>
    by_cases hc : can r
    · exact ⟨r, List.mem_cons_self .., hc⟩
    · obtain ⟨r', hm, h⟩ := ih (perform w r) (fun h => before (others w r hc h)) after
      exact ⟨r', List.mem_cons_of_mem _ hm, h⟩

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
def lawTwoPoints (x : Nat) (y : Bool) : Prop := x < 2 → y = (x == 0)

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
    · exact ⟨1, ⟨false, rfl, fun _ => rfl, rfl⟩, fun y h => h (by decide)⟩
    · exact ⟨0, ⟨true, rfl, fun _ => rfl, rfl⟩, fun y h => h (by decide)⟩
  · intro h
    obtain ⟨z, hz, e⟩ := h 2 trivial false (fun h => absurd h (by decide))
    cases hz; cases e

/-- **The law on two inputs as first written was two laws, and their premises never meet**: at every input one of the two
accepts every answer. So no case showed both at work. -/
theorem two_halves_never_meet (x : Nat) : (∀ y : Bool, x = 0 → y = true) ∨ ∀ y : Bool, x = 1 → y = false := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · exact .inr fun _ h => nomatch h
  · exact .inl fun _ h' => absurd h' (Nat.ne_of_gt h)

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

/-! ## Two levels

A function is a **subject** when the artifact reaches it from a root. Every other function of a kernel crate is a
**statement**: a law, a case, a generator and so on. -/

section Levels
variable {F : Type}

inductive Reaches (calls : F → F → Prop) : F → F → Prop
  | refl (f) : Reaches calls f f
  | step {f g h} : Reaches calls f g → calls g h → Reaches calls f h

def Subject (calls : F → F → Prop) (root : F → Prop) (f : F) : Prop := ∃ r, root r ∧ Reaches calls r f

/-- What a statement is for. A predicate that is meant to be false somewhere says so. -/
inductive Role where
  | case | generator | predicate (bothOutcomes : Bool)
deriving DecidableEq

inductive Claim where
  | returns | aLaw | outcomes | adequacy          -- owed for a subject
  | kernelShape | apartFromSubject                -- owed for every statement, with `returns`
  | acceptedByLaws                                -- a case: its subject returns there and the laws accept
  | draws                                         -- a generator: it gives an input
  | trueSomewhere | falseSomewhere                -- a predicate: committed inputs
deriving DecidableEq

/-- Which claims can only be met by writing one more function: a law, or the cases of the outcomes. -/
def Claim.asksForFunction : Claim → Bool
  | .aLaw | .outcomes => true
  | _ => false

def owedBySubject : List Claim := [.returns, .aLaw, .outcomes, .adequacy]

def owedByStatement (role : Role) : List Claim :=
  [.kernelShape, .returns, .apartFromSubject] ++ match role with
    | .case => [.acceptedByLaws]
    | .generator => [.draws]
    | .predicate true => [.trueSomewhere, .falseSomewhere]
    | .predicate false => [.trueSomewhere]

/-- **The derivation ends after one pass.** Add functions that no earlier function calls and that are no roots, as
laws and cases are. Then the subjects are the same as before, no added function is one, and nothing owed for an
added function asks for another function. -/
theorem derivation_terminates (calls calls' : F → F → Prop) (root added : F → Prop)
    (notRoot : ∀ f, added f → ¬ root f) (unchanged : ∀ f g, ¬ added f → (calls' f g ↔ calls f g))
    (notCalled : ∀ f g, ¬ added f → calls f g → ¬ added g) :
    (∀ f, added f → ¬ Subject calls' root f) ∧
    (∀ f, ¬ added f → (Subject calls' root f ↔ Subject calls root f)) ∧
    ∀ role, ∀ c ∈ owedByStatement role, c.asksForFunction = false := by
  have there : ∀ {r f}, Reaches calls' r f → root r → ¬ added f ∧ Reaches calls r f := by
    intro r f h hr
    induction h with
    | refl => exact ⟨fun ha => notRoot _ ha hr, .refl _⟩
    | step _ hc ih =>
      obtain ⟨ha, h⟩ := ih
      have hc := (unchanged _ _ ha).1 hc
      exact ⟨notCalled _ _ ha hc, .step h hc⟩
  have back : ∀ {r f}, Reaches calls r f → root r → ¬ added f ∧ Reaches calls' r f := by
    intro r f h hr
    induction h with
    | refl => exact ⟨fun ha => notRoot _ ha hr, .refl _⟩
    | step _ hc ih =>
      obtain ⟨ha, h⟩ := ih
      exact ⟨notCalled _ _ ha hc, .step h ((unchanged _ _ ha).2 hc)⟩
  refine ⟨fun f ha ⟨r, hr, h⟩ => (there h hr).1 ha, fun f _ => ?_, ?_⟩
  · exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, (there h hr).2⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, (back h hr).2⟩⟩
  · intro role; cases role with
    | predicate b => cases b <;> decide
    | _ => decide

/-- What a predicate owes that is meant to hold everywhere, and what one owes that is meant to have both outcomes. -/
def TrueSomewhere {I : Type} (f : I → Bool) : Prop := ∃ i, f i = true
def BothSomewhere {I : Type} (f : I → Bool) : Prop := TrueSomewhere f ∧ ∃ i, f i = false

/-- **What a predicate owes, as first written, had its role as a premise.** For one that is meant to hold everywhere nothing
meets that premise, so this half held of every predicate and said nothing. -/
theorem role_as_a_premise {I : Type} (f : I → Bool) :
    ((∃ i, f i = true) ∧ (false = true → ∃ i, f i = false)) ↔ TrueSomewhere f :=
  ⟨fun h => h.1, fun h => ⟨h, nofun⟩⟩

/-- **Countermodel: one false and one true input for every statement.** A case has no arguments and holds, so it has no
input at which it is false. By role: a predicate meant to hold everywhere can meet what it owes, one meant to have
both outcomes can too, and a predicate that is always true cannot pass for the second kind. -/
theorem examples_by_role :
    (∀ case : Unit → Bool, ¬ BothSomewhere case) ∧ TrueSomewhere (fun _ : Unit => true) ∧
    BothSomewhere (id : Bool → Bool) ∧ ∀ (I : Type), ¬ BothSomewhere (fun _ : I => true) := by
  refine ⟨fun case ⟨⟨u, h⟩, ⟨u', h'⟩⟩ => ?_, ⟨(), rfl⟩, ⟨⟨true, rfl⟩, false, rfl⟩, fun I ⟨_, _, h⟩ => nomatch h⟩
  cases u; cases u'; rw [h] at h'; cases h'

end Levels

end Spec3.Laws
