import Spec3.P01Facts
import Spec3.P04Laws
/-!
# Page 4: the words of the page, computed from a source

The page says that the cone, the laws of a function, its mutants, the operations on a state and the two levels are found in
the program, and that nobody hands them in. Here is a small language in which that can be said: a source is a list of
definitions over numbers, and each of these words is a function of the source. The statements about them have the source as
their input, and nothing beside it. Chains of calls may be `deep` long; a longer one gives no answer.
-/
namespace Spec3.Source
open Facts (Via)
open Laws (Sat Det Determined Mut Looked Idle All OutRun Cong Claim)

/-! ## The language -/

inductive Term where
  /-- the argument -/
  | input
  /-- the second argument: for a law the answer that it looks at, for an operation what it is given beside the state -/
  | out
  | num (n : Nat)
  /-- a constant of the source -/
  | use (d : Nat)
  | call (d : Nat) (a b : Term)
  /-- 1 or 0 -/
  | same (a b : Term)
  | less (a b : Term)
  /-- the second where the first is not 0, otherwise the third -/
  | choose (c a b : Term)
deriving DecidableEq

/-- What a definition is there for. Only the first is a root of the artifact. -/
inductive Kind where
  | root | plain | law (of : Nat) | case (of : Nat)
deriving DecidableEq

structure Def where
  body : Term
  kind : Kind := .plain
  /-- how many variants the type of the answer has; 0 for a number -/
  variants : Nat := 0
  /-- it may change the state: in Rust, it takes it by `&mut` -/
  writes : Bool := false
deriving DecidableEq

abbrev Source := List Def

/-- The value of a term, when `enter` is the value of the body of another definition. -/
def value (src : Source) (enter : Term → Nat × Nat → Option Nat) : Term → Nat × Nat → Option Nat
  | .input, e => some e.1
  | .out, e => some e.2
  | .num n, _ => some n
  | .use d, _ => src[d]?.bind fun D => enter D.body (0, 0)
  | .call d a b, e => (value src enter a e).bind fun x => (value src enter b e).bind fun y =>
      src[d]?.bind fun D => enter D.body (x, y)
  | .same a b, e => (value src enter a e).bind fun x => (value src enter b e).map fun y => if x = y then 1 else 0
  | .less a b, e => (value src enter a e).bind fun x => (value src enter b e).map fun y => if x < y then 1 else 0
  | .choose c a b, e => (value src enter c e).bind fun x => if x ≠ 0 then value src enter a e else value src enter b e

def eval (src : Source) : Nat → Term → Nat × Nat → Option Nat
  | 0 => value src fun _ _ => none
  | deep + 1 => value src (eval src deep)

/-- The function that the definition `f` is. -/
def answer (src : Source) (deep f x : Nat) : Option Nat := src[f]?.bind fun D => eval src deep D.body (x, 0)

/-! ## What the page calls found -/

/-- The laws of `f`: every definition that says so. -/
def lawsOf (src : Source) (f : Nat) : List Nat :=
  (List.range src.length).filter fun l => src[l]?.any (·.kind = .law f)

/-- The law `l` gives 1 for the input and the answer. -/
def Accepts (src : Source) (deep l x y : Nat) : Prop := ∃ D, src[l]? = some D ∧ eval src deep D.body (x, y) = some 1

/-- All laws of `f`. -/
def Law (src : Source) (deep f : Nat) : Nat → Nat → Prop := All ((lawsOf src f).map (Accepts src deep))

def Term.names : Term → List (Via × Nat)
  | .input | .out | .num _ => []
  | .use d => [(.constant, d)]
  | .call d a b => (.call, d) :: (a.names ++ b.names)
  | .same a b | .less a b => a.names ++ b.names
  | .choose c a b => c.names ++ (a.names ++ b.names)

/-- What each definition names, as page 1 has it. Its cone is `Facts.Cone` of this. -/
def names (src : Source) : Facts.Program Nat := fun v d e => ∃ D, src[d]? = some D ∧ (v, e) ∈ D.body.names

/-- One small change, at one place: another comparison, another constant, a call left out, two branches swapped. -/
def Term.changes : Term → List Term
  | .input | .out | .use _ => []
  | .num n => [.num (n + 1)]
  | .call d a b => a :: (a.changes.map fun a' => .call d a' b) ++ b.changes.map fun b' => .call d a b'
  | .same a b => .less a b :: (a.changes.map fun a' => .same a' b) ++ b.changes.map fun b' => .same a b'
  | .less a b => .same a b :: (a.changes.map fun a' => .less a' b) ++ b.changes.map fun b' => .less a b'
  | .choose c a b => .choose c b a :: (c.changes.map fun c' => .choose c' a b) ++
      (a.changes.map fun a' => .choose c a' b) ++ b.changes.map fun b' => .choose c a b'

/-- The mutants of `f`: the source with one small change in the body of `f`. -/
def mutants (src : Source) (f : Nat) : List Source := match src[f]? with
  | none => []
  | some D => D.body.changes.map fun t => src.set f { D with body := t }

def Mutants (src : Source) (deep f : Nat) (m : Nat → Option Nat) : Prop := ∃ s ∈ mutants src f, m = answer s deep f

/-- The operations: the definitions that may change the state. -/
def operations (src : Source) : List Nat := (List.range src.length).filter fun o => src[o]?.any (·.writes)

/-- A call of an operation: the next state, and whether it returned. -/
def step (src : Source) (deep s : Nat) (op : {o // o ∈ operations src} × Nat) : Nat × Bool :=
  match src[op.1.1]?.bind fun D => eval src deep D.body (s, op.2) with
  | some s' => (s', true)
  | none => (s, false)

/-! ## The cone, and drift -/

theorem refers_trans {D : Type} {P : Facts.Program D} {a b c : D} (h : Facts.Refers P a b) (h' : Facts.Refers P b c) :
    Facts.Refers P a c := by
  induction h' with
  | self => exact h
  | along v _ hv ih => exact .along v ih hv

theorem value_same {src src' : Source} {enter enter' : Term → Nat × Nat → Option Nat} : ∀ (t : Term),
    (∀ q ∈ t.names, src[q.2]? = src'[q.2]? ∧ ∀ D : Def, src[q.2]? = some D → ∀ e, enter D.body e = enter' D.body e) →
    ∀ e, value src enter t e = value src' enter' t e := by
  have go : ∀ d : Nat, (src[d]? = src'[d]? ∧ ∀ D : Def, src[d]? = some D → ∀ e, enter D.body e = enter' D.body e) →
      ∀ e, (src[d]?.bind fun D : Def => enter D.body e) = src'[d]?.bind fun D : Def => enter' D.body e := by
    intro d h e
    rw [← h.1]
    cases hd : src[d]? with
    | none => rfl
    | some D => exact h.2 D hd e
  intro t
  induction t with
  | input | out | num => intros; rfl
  | use d => intro h e; exact go d (h (.constant, d) (List.mem_cons_self ..)) (0, 0)
  | call d a b iha ihb =>
    intro h e
    simp only [value, iha (fun q hq => h q (by simp [Term.names, hq])), ihb (fun q hq => h q (by simp [Term.names, hq])),
      go d (h (.call, d) (List.mem_cons_self ..))]
  | same a b iha ihb | less a b iha ihb =>
    intro h e
    simp only [value, iha (fun q hq => h q (by simp [Term.names, hq])), ihb (fun q hq => h q (by simp [Term.names, hq]))]
  | choose c a b ihc iha ihb =>
    intro h e
    simp only [value, ihc (fun q hq => h q (by simp [Term.names, hq])), iha (fun q hq => h q (by simp [Term.names, hq])),
      ihb (fun q hq => h q (by simp [Term.names, hq]))]

/-- A term means the same in two sources that agree on everything it refers to. -/
theorem eval_same {src src' : Source} : ∀ (deep : Nat) (t : Term),
    (∀ q ∈ t.names, ∀ d, Facts.Refers (names src) q.2 d → src[d]? = src'[d]?) →
    ∀ e, eval src deep t e = eval src' deep t e := by
  intro deep
  induction deep with
  | zero => intro t h; exact value_same t fun q hq => ⟨h q hq _ (.self _), fun _ _ _ => rfl⟩
  | succ deep ih =>
    intro t h
    refine value_same t fun q hq => ⟨h q hq _ (.self _), fun D hD => ih D.body fun q' hq' d hd => ?_⟩
    exact h q hq d (refers_trans (.along q'.1 (.self _) ⟨D, hD, hq'⟩) hd)

/-- The cone of the laws of `f`. -/
def cone (src : Source) (f : Nat) : Nat → Prop := Facts.Cone (names src) (· ∈ lawsOf src f)

theorem law_kept {src src' : Source} {deep f : Nat} (same : ∀ d, cone src f d → src[d]? = src'[d]?) {x y}
    (h : Law src' deep f x y) : Law src deep f x y := by
  rintro _ hm
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
  have e := same l ⟨l, hl, .self l⟩
  have hk := (List.mem_filter.1 hl).2
  cases hD : src[l]? with
  | none => rw [hD] at hk; cases hk
  | some D =>
    rw [hD] at e hk
    have hl' : l ∈ lawsOf src' f := List.mem_filter.2
      ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 e.symm).1, by rw [← e]; exact hk⟩
    obtain ⟨D', hD', hy⟩ := h _ (List.mem_map.2 ⟨l, hl', rfl⟩)
    rw [← e] at hD'; cases hD'
    refine ⟨D, hD, ?_⟩
    rw [eval_same deep D.body fun q hq d hd => same d ⟨l, hl, refers_trans (.along q.1 (.self l) ⟨D, hD, hq⟩) hd⟩]
    exact hy

/-- **A2, with the cone computed.** The laws of `f` determined it; a commit changed no definition in their cone; and the new
`f` passes its laws, of which there may be more. Then the new `f` is the old one. -/
theorem no_drift {src src' : Source} {deep f : Nat} (same : ∀ d, cone src f d → src[d]? = src'[d]?)
    (hd : Determined (Law src deep f) (answer src deep f)) (hf : Sat (Law src' deep f) (answer src' deep f)) :
    answer src' deep f = answer src deep f :=
  Laws.a2 hd fun x => (hf x).imp fun _ h => ⟨h.1, law_kept same h.2⟩

/-! ## The form "the answer equals this expression of the input" -/

/-- It does not look at the answer. -/
def Term.blind : Term → Bool
  | .input | .num _ | .use _ => true
  | .out => false
  | .call _ a b | .same a b | .less a b => a.blind && b.blind
  | .choose c a b => c.blind && a.blind && b.blind

/-- The form, read off the body of a law. The `==` is the language's own. -/
def Term.fixes : Term → Bool
  | .same .out e => e.blind
  | _ => false

theorem blind_same {src : Source} {enter} : ∀ (t : Term), t.blind = true → ∀ x y y',
    value src enter t (x, y) = value src enter t (x, y') := by
  intro t
  induction t with
  | input | num | use => intros; rfl
  | out => intro h; cases h
  | call d a b iha ihb | same a b iha ihb | less a b iha ihb =>
    intro h x y y'
    simp only [Term.blind, Bool.and_eq_true] at h
    simp only [value, iha h.1 x y y', ihb h.2 x y y']
  | choose c a b ihc iha ihb =>
    intro h x y y'
    simp only [Term.blind, Bool.and_eq_true] at h
    simp only [value, ihc h.1.1 x y y', iha h.1.2 x y y', ihb h.2 x y y']

theorem eval_eq (src : Source) (deep : Nat) : ∃ enter, eval src deep = value src enter := by
  cases deep <;> exact ⟨_, rfl⟩

/-- **The form determines.** One law of `f` has the form, and `f` passes its laws: then they determine it, and it is the only
function that passes them. -/
theorem form_determines {src : Source} {deep f l : Nat} {D : Def} (hl : l ∈ lawsOf src f) (hD : src[l]? = some D)
    (form : D.body.fixes = true) (hf : Sat (Law src deep f) (answer src deep f)) :
    Determined (Law src deep f) (answer src deep f) ∧ ∀ g, Sat (Law src deep f) g ↔ g = answer src deep f := by
  refine Laws.g4_repaired (fun x y y' h h' => ?_) hf
  have out : ∀ {y}, Law src deep f x y → eval src deep D.body (x, y) = some 1 := by
    intro y h
    obtain ⟨D', h1, h2⟩ := h _ (List.mem_map.2 ⟨l, hl, rfl⟩)
    rw [hD] at h1; cases h1; exact h2
  obtain ⟨enter, he⟩ := eval_eq src deep
  rw [he] at out
  have h := out h; have h' := out h'
  obtain ⟨body, _, _, _⟩ := D
  match body, form with
  | .same .out e, form =>
    simp only [value, Option.bind_some, Option.map_eq_some_iff] at h h'
    obtain ⟨z, hz, h⟩ := h
    obtain ⟨z', hz', h'⟩ := h'
    rw [blind_same e form x y y', hz'] at hz; cases hz
    have h : y = z := Classical.byContradiction fun n => by simp [n] at h
    have h' : y' = z := Classical.byContradiction fun n => by simp [n] at h'
    exact h.trans h'.symm

/-! ## Mutants and grades -/

/-- Determination implies that each mutant of the list is killed or looks the same. -/
theorem determined_mutants {src : Source} {deep f : Nat} {α : Nat → Nat}
    (hd : Det (Law src deep f) α (fun _ => True) (answer src deep f)) :
    Mut (Law src deep f) α (Mutants src deep f) (answer src deep f) := Laws.det_implies_mut hd _

inductive Grade where
  | determined | upTo (α : Nat → Nat) | mutants | outcomes

/-- What the name of each grade claims. The cone, whose change is counted, belongs to page 7. An answer here is a number
or a choice without fields, so its type has one position at most. -/
def Claims (src : Source) (deep f : Nat) : Grade → Prop
  | .determined => Sat (Law src deep f) (answer src deep f) ∧ Determined (Law src deep f) (answer src deep f)
  | .upTo α => Sat (Law src deep f) (answer src deep f) ∧ Det (Law src deep f) α (fun _ => True) (answer src deep f) ∧
      Cong (step src deep) α
  | .mutants => Mut (Law src deep f) id (Mutants src deep f) (answer src deep f)
  | .outcomes => ∀ c, c < (src[f]?.map Def.variants).getD 0 → OutRun (Law src deep f) id (answer src deep f) c

/-- A grade is given: what its name claims was shown, and one of the mutants was killed by a law that looked. -/
def Given (src : Source) (deep f : Nat) (g : Grade) : Prop :=
  Claims src deep f g ∧ Looked (Law src deep f) (Mutants src deep f) (answer src deep f)

/-- **No grade is given while every law of the function is idle.** -/
theorem given_has_a_law_that_looks {src : Source} {deep f : Nat} {g : Grade} (h : Given src deep f g) :
    ∃ l ∈ lawsOf src f, ¬ Idle (Accepts src deep l) := by
  obtain ⟨_, hm, hi⟩ := Laws.grade_has_a_law_that_looks h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
  exact ⟨l, hl, hi⟩

/-- **It costs a determined function nothing**, as soon as one mutant of the list gives an answer that looks different. -/
theorem determined_is_looked_at {src : Source} {deep f : Nat} {α : Nat → Nat} {s : Source} {x y' : Nat}
    (hf : Sat (Law src deep f) (answer src deep f)) (hd : Det (Law src deep f) α (fun _ => True) (answer src deep f))
    (hs : s ∈ mutants src f) (hy' : answer s deep f x = some y')
    (differs : (answer src deep f x).map α ≠ some (α y')) :
    Looked (Law src deep f) (Mutants src deep f) (answer src deep f) :=
  Laws.determined_is_looked_at hf hd (M := Mutants src deep f) ⟨s, hs, rfl⟩ hy' differs

/-- **The grade "up to", with the operations of the source.** If each keeps the observation, then whatever passes the laws
of `f` cannot be told from `f` by any later use of them. If one does not, there are laws that determine up to the
observation, and two functions that pass them and that one operation tells apart. -/
theorem up_to_needs_operations (src : Source) (deep : Nat) (α : Nat → Nat) :
    (Cong (step src deep) α → ∀ (f : Nat) (g : Nat → Option Nat), Sat (Law src deep f) (answer src deep f) →
      Det (Law src deep f) α (fun _ => True) (answer src deep f) → Sat (Law src deep f) g →
      ∀ x s s', answer src deep f x = some s → g x = some s' →
        ∀ ops, Laws.seen (step src deep) α s ops = Laws.seen (step src deep) α s' ops) ∧
    (¬ Cong (step src deep) α → ∃ (L : Unit → Nat → Prop) (s s' : Nat) (op : {o // o ∈ operations src} × Nat),
      Det L α (fun _ => True) (Laws.const s) ∧ Sat L (Laws.const s) ∧ Sat L (Laws.const s') ∧
      Laws.seen (step src deep) α s [op] ≠ Laws.seen (step src deep) α s' [op]) :=
  ⟨fun h _ _ => (Laws.cong_required _ α).1 h _ _ _, (Laws.cong_required _ α).2⟩

/-! ### Sources for the limits of the grades -/

/-- 0: is the input 0? Its first law fixes the answer, its second accepts everything. -/
def withIdle : Source :=
  [{ body := .same .input (.num 0), kind := .root, variants := 2 }, { body := .same .out (.same .input (.num 0)), kind := .law 0 },
   { body := .num 1, kind := .law 0 }]

theorem withIdle_laws : lawsOf withIdle 0 = [1, 2] := by decide
theorem withIdle_answer (x) : answer withIdle 0 0 x = some (if x = 0 then 1 else 0) := rfl
theorem withIdle_law (x y) : Law withIdle 0 0 x y ↔ y = if x = 0 then 1 else 0 := by
  unfold Law; rw [withIdle_laws]; simp [All, Accepts, withIdle, eval, value]
theorem withIdle_determined : Given withIdle 0 0 .determined := by
  refine ⟨⟨fun x => ⟨_, withIdle_answer x, (withIdle_law ..).2 rfl⟩, fun x _ y h => ⟨_, withIdle_answer x, (withIdle_law ..).1 h⟩⟩,
    _, ⟨_, List.mem_cons_self .., rfl⟩, 0, 1, 0, rfl, (withIdle_law ..).2 rfl, rfl, fun h => ?_⟩
  exact absurd ((withIdle_law ..).1 h) (by decide)

/-- **What a grade does not show**: that no law is idle. One that accepts everything stands beside one that looks, and the
function has the highest grade. -/
theorem idle_law_beside : ∃ (src : Source) (deep f : Nat), Given src deep f .determined ∧
    ∃ l ∈ lawsOf src f, Idle (Accepts src deep l) :=
  ⟨withIdle, 0, 0, withIdle_determined, 2, by decide, fun _ _ _ => ⟨fun ⟨D, h, _⟩ => ⟨D, h, by cases h; rfl⟩,
    fun ⟨D, h, _⟩ => ⟨D, h, by cases h; rfl⟩⟩⟩

/-- The same function with a law that speaks about the input 0 only. -/
def onePoint : Source :=
  [{ body := .same .input (.num 0), kind := .root, variants := 2 },
   { body := .choose (.same .input (.num 0)) (.same .out (.num 1)) (.num 1), kind := .law 0 }]

/-- Is the input less than 2? The law speaks about 0 and 5. -/
def twoPoints : Source :=
  [{ body := .less .input (.num 2), kind := .root, variants := 2 },
   { body := .choose (.same .input (.num 0)) (.same .out (.num 1))
      (.choose (.same .input (.num 5)) (.same .out (.num 0)) (.num 1)), kind := .law 0 }]

theorem onePoint_law (x y) : Law onePoint 0 0 x y ↔ (x = 0 → y = 1) := by
  have : lawsOf onePoint 0 = [1] := by decide
  unfold Law; rw [this]
  by_cases h : x = 0 <;> simp [All, Accepts, onePoint, eval, value, h]
theorem twoPoints_law (x y) : Law twoPoints 0 0 x y ↔ (x = 0 → y = 1) ∧ (x = 5 → y = 0) := by
  have : lawsOf twoPoints 0 = [1] := by decide
  unfold Law; rw [this]
  by_cases h : x = 0
  · subst h; simp [All, Accepts, twoPoints, eval, value]
  · by_cases h' : x = 5
    · subst h'; simp [All, Accepts, twoPoints, eval, value]
    · simp [All, Accepts, twoPoints, eval, value, h, h']

/-- Its law does not determine it. -/
theorem onePoint_open : ¬ Determined (Law onePoint 0 0) (answer onePoint 0 0) := by
  intro h
  obtain ⟨z, hz, e⟩ := h 1 trivial 7 ((onePoint_law ..).2 (by decide))
  cases hz; cases e

/-- One mutant of it is neither killed nor looks the same. -/
theorem twoPoints_survivor : ∃ m, Mutants twoPoints 0 0 m ∧
    ¬ ((∃ x, ¬ ∃ y, m x = some y ∧ Law twoPoints 0 0 x y) ∨ ∀ x, (m x).map id = (answer twoPoints 0 0 x).map id) := by
  have hm : twoPoints.set 0 { body := .less .input (.num 3), kind := .root, variants := 2 } ∈ mutants twoPoints 0 := by decide
  refine ⟨_, ⟨_, hm, rfl⟩, ?_⟩
  rintro (⟨x, hx⟩ | h)
  · refine hx ⟨if x < 3 then 1 else 0, rfl, (twoPoints_law ..).2 ⟨?_, ?_⟩⟩ <;> rintro rfl <;> rfl
  · exact absurd (h 2) (by decide)

/-- **`mutants` and `outcomes` are incomparable**: each is given to a function that does not get the other. -/
theorem mutants_outcomes_incomparable :
    (∃ (src : Source) (deep f : Nat), Given src deep f .mutants ∧ ¬ Given src deep f .outcomes) ∧
    ∃ (src : Source) (deep f : Nat), Given src deep f .outcomes ∧ ¬ Given src deep f .mutants := by
  refine ⟨⟨onePoint, 0, 0, ⟨?_, ?_⟩, ?_⟩, twoPoints, 0, 0, ⟨?_, ?_⟩, ?_⟩
  · rintro m ⟨s, hs, rfl⟩
    have hs : s = onePoint.set 0 { body := .less .input (.num 0), kind := .root, variants := 2 } ∨
        s = onePoint.set 0 { body := .same .input (.num 1), kind := .root, variants := 2 } := by
      simpa [mutants, onePoint, Term.changes] using hs
    left
    refine ⟨0, ?_⟩
    rintro ⟨y, h, h'⟩
    have h' := (onePoint_law ..).1 h' rfl
    rcases hs with rfl | rfl <;> cases h <;> cases h'
  · exact ⟨_, ⟨_, List.mem_cons_self .., rfl⟩, 0, 1, 0, rfl, (onePoint_law ..).2 fun _ => rfl, rfl,
      fun h => absurd ((onePoint_law ..).1 h rfl) (by decide)⟩
  · rintro ⟨h, _⟩
    obtain ⟨x, ⟨y, hy, _, hc⟩, all⟩ := h 0 (by decide)
    by_cases hx : x = 0
    · subst hx; cases hy; cases hc
    · exact absurd (all 1 ((onePoint_law ..).2 fun _ => rfl)) (by decide)
  · intro c hc
    have hc : c = 0 ∨ c = 1 := by have : c < 2 := hc; omega
    rcases hc with rfl | rfl
    · exact ⟨5, ⟨0, rfl, (twoPoints_law ..).2 (by decide), rfl⟩, fun y h => ((twoPoints_law ..).1 h).2 rfl⟩
    · exact ⟨0, ⟨1, rfl, (twoPoints_law ..).2 (by decide), rfl⟩, fun y h => ((twoPoints_law ..).1 h).1 rfl⟩
  · exact ⟨_, ⟨_, List.mem_cons_self .., rfl⟩, 0, 1, 0, rfl, (twoPoints_law ..).2 (by decide), rfl,
      fun h => absurd (((twoPoints_law ..).1 h).1 rfl) (by decide)⟩
  · rintro ⟨h, _⟩
    obtain ⟨m, hm, hn⟩ := twoPoints_survivor
    exact hn (h m hm)

/-- **Countermodel: a claim from outside.** A grade whose claim somebody hands in is given to a function that its law does
not determine. -/
theorem claim_from_outside : ∃ (src : Source) (deep f : Nat),
    Laws.Grade True (Law src deep f) (Mutants src deep f) (answer src deep f) ∧ ¬ Claims src deep f .determined :=
  ⟨onePoint, 0, 0, ⟨trivial, _, ⟨_, List.mem_cons_self .., rfl⟩, 0, 1, 0, rfl, (onePoint_law ..).2 fun _ => rfl, rfl,
      fun h => absurd ((onePoint_law ..).1 h rfl) (by decide)⟩, fun ⟨_, h⟩ => onePoint_open h⟩

/-! ## The two levels -/

def calls (src : Source) (d e : Nat) : Prop := ∃ v, names src v d e
def isRoot (src : Source) (d : Nat) : Prop := ∃ D, src[d]? = some D ∧ D.kind = .root

/-- A chain of calls of the source leads to it from a root. What it is there for does not matter. -/
def Subject (src : Source) : Nat → Prop := Laws.Subject (calls src) (isRoot src)

/-- It names only what is in it. -/
def Compiles (src : Source) : Prop := ∀ v d e, names src v d e → e < src.length

/-- A law or a case. -/
def Kind.added : Kind → Bool
  | .law _ | .case _ => true
  | _ => false

/-- **The derivation ends after one pass.** Laws and cases are written behind a source that compiles. Then none of them is a
subject, the subjects are the same as before, and nothing owed for a statement asks for another function. -/
theorem one_pass {src new : Source} (whole : Compiles src) (added : ∀ D ∈ new, D.kind.added = true) :
    (∀ f, src.length ≤ f → ¬ Subject (src ++ new) f) ∧
    (∀ f, f < src.length → (Subject (src ++ new) f ↔ Subject src f)) ∧
    ∀ role, ∀ c ∈ Laws.owedByStatement role, c.asksForFunction = false := by
  have old : ∀ {d}, d < src.length → (src ++ new)[d]? = src[d]? := fun h => List.getElem?_append_left h
  have root : ∀ {f}, src.length ≤ f → ¬ isRoot (src ++ new) f := by
    rintro f hf ⟨D, hD, hk⟩
    rw [List.getElem?_append_right hf] at hD
    have := added D (List.mem_of_getElem? hD)
    rw [hk] at this; cases this
  have same : ∀ {f}, f < src.length → (isRoot (src ++ new) f ↔ isRoot src f) := fun h => by unfold isRoot; rw [old h]
  obtain ⟨h1, h2, h3⟩ := Laws.derivation_terminates (calls src) (calls (src ++ new)) (isRoot (src ++ new)) (src.length ≤ ·)
    (fun _ h => root h) (fun f g h => by unfold calls names; rw [old (Nat.lt_of_not_le h)])
    (fun f g _ ⟨v, h⟩ => Nat.not_le_of_lt (whole v f g h))
  refine ⟨h1, fun f hf => (h2 f (Nat.not_le_of_lt hf)).trans ⟨?_, ?_⟩, h3⟩
  · rintro ⟨r, hr, h⟩
    by_cases hl : src.length ≤ r
    · exact absurd hr (root hl)
    · exact ⟨r, (same (Nat.lt_of_not_le hl)).1 hr, h⟩
  · rintro ⟨r, ⟨D, hD, hk⟩, h⟩
    exact ⟨r, (same (List.getElem?_eq_some_iff.1 hD).1).2 ⟨D, hD, hk⟩, h⟩

end Spec3.Source
