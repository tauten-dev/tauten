/-!
# Page 4, section 4.7: the pool kernel, and what an observation has to respect

The functions are those of `crates/tauten-pool-kernel/src/lib.rs` (`is_live`, `free_slot`, `alloc_slot`),
with the largest generation as a parameter `M` (there `2^64 - 1`).
-/
namespace Spec3.Pool

inductive State where | free | occupied | retired
deriving DecidableEq, Repr

structure Slot where
  state : State
  gen : Nat
deriving DecidableEq, Repr

abbrev Table := List Slot
/-- index and generation -/
abbrev Handle := Nat × Nat

def live (t : Table) (h : Handle) : Bool :=
  match t[h.1]? with
  | some s => s.state == .occupied && s.gen == h.2
  | none => false

/-- `free_slot` with the slot it leaves behind as a parameter. -/
def freeWith (next : Nat → Slot) (t : Table) (h : Handle) : Table × Bool :=
  if live t h then (t.set h.1 (next h.2), true) else (t, false)

/-- The shipped function: retire at the largest generation, else raise by one. -/
def nextRight (M g : Nat) : Slot := if g = M then ⟨.retired, g⟩ else ⟨.free, g + 1⟩
/-- The mutant: wrap to zero. -/
def nextWrap (M g : Nat) : Slot := if g = M then ⟨.free, 0⟩ else ⟨.free, g + 1⟩

def alloc : Table → Table × Handle
  | [] => ([⟨.occupied, 0⟩], (0, 0))
  | s :: t => if s.state = .free then ({ s with state := .occupied } :: t, (0, s.gen))
      else let r := alloc t; (s :: r.1, (r.2.1 + 1, r.2.2))

/-- The law of 4.7. -/
def Law (t : Table) (h : Handle) (out : Table × Bool) : Prop :=
  out.2 = live t h ∧ live out.1 h = false ∧ ∀ h', h' ≠ h → live out.1 h' = live t h'

theorem live_iff {t : Table} {h : Handle} : live t h = true ↔ t[h.1]? = some ⟨.occupied, h.2⟩ := by
  unfold live
  cases ht : t[h.1]? with
  | none => simp
  | some s => obtain ⟨st, g⟩ := s; simp

/-- **Countermodel: the law accepts every function that leaves the slot unoccupied**, whatever it writes
there: the shipped one and the one that wraps, at every table and every generation. The page says the law's
third part rejects the wrapping mutant at generation `M`. -/
theorem law_accepts_any_unoccupied (next : Nat → Slot) (hn : ∀ g, (next g).state ≠ .occupied) (t h) :
    Law t h (freeWith next t h) := by
  unfold freeWith
  cases hl : live t h
  · exact ⟨hl.symm, hl, fun _ _ => rfl⟩
  · have hh := live_iff.1 hl
    have hlt : h.1 < t.length := by
      rcases Nat.lt_or_ge h.1 t.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hh; cases hh
    have dead : ∀ h' : Handle, h'.1 = h.1 → live (t.set h.1 (next h.2)) h' = false := by
      intro h' he
      cases hc : live (t.set h.1 (next h.2)) h'
      · rfl
      · rw [live_iff, he, List.getElem?_set_self hlt] at hc
        exact absurd (by rw [Option.some.inj hc]) (hn h.2)
    refine ⟨hl.symm, dead h rfl, fun h' hne => ?_⟩
    show live (t.set h.1 (next h.2)) h' = live t h'
    by_cases he : h'.1 = h.1
    · rw [dead h' he]
      cases hc : live t h'
      · rfl
      · rw [live_iff, he, hh] at hc
        simp only [Option.some.injEq, Slot.mk.injEq, true_and] at hc
        exact absurd (Prod.ext he hc.symm) hne
    · have : (t.set h.1 (next h.2))[h'.1]? = t[h'.1]? := List.getElem?_set_ne (Ne.symm he)
      unfold live
      rw [this]

theorem right_and_wrap_both_pass (M t h) :
    Law t h (freeWith (nextRight M) t h) ∧ Law t h (freeWith (nextWrap M) t h) :=
  ⟨law_accepts_any_unoccupied _ (by intro g; unfold nextRight; split <;> simp) t h,
   law_accepts_any_unoccupied _ (by intro g; unfold nextWrap; split <;> simp) t h⟩

/-- "It determines the table up to liveness" is true, and that is why the mutant passes: two outputs the
law accepts have the same live handles, now. -/
theorem law_determines_liveness {t h o o'} (h1 : Law t h o) (h2 : Law t h o') : o.2 = o'.2 ∧ live o.1 = live o'.1 := by
  refine ⟨h1.1.trans h2.1.symm, funext fun h' => ?_⟩
  by_cases e : h' = h
  · subst e; rw [h1.2.1, h2.2.1]
  · rw [h1.2.2 h' e, h2.2.2 h' e]

/-! ## Histories -/

inductive Op where | alloc | free (h : Handle)
deriving DecidableEq

def apply (next : Nat → Slot) (t : Table) : Op → Table
  | .alloc => (alloc t).1
  | .free h => (freeWith next t h).1

def run (next : Nat → Slot) (t : Table) (ops : List Op) : Table := ops.foldl (apply next) t

/-- **The difference shows one operation later**: after the free no handle is live in either table; after
the next allocation the handle `(0,0)`, freed long ago, is live in the mutant's. -/
theorem wrap_differs_after_alloc :
    let t : Table := [⟨.occupied, 3⟩]
    live (run (nextRight 3) t [.free (0, 3)]) (0, 0) = false ∧
    live (run (nextWrap 3) t [.free (0, 3)]) (0, 0) = false ∧
    live (run (nextRight 3) t [.free (0, 3), .alloc]) (0, 0) = false ∧
    live (run (nextWrap 3) t [.free (0, 3), .alloc]) (0, 0) = true := by decide

/-- A full history from the empty table that breaks the promise of page 0 in the mutant: `(0,0)` is freed
and becomes live again. -/
theorem wrap_breaks_promise :
    let ops := [Op.alloc, .free (0, 0)]
    live (run (nextWrap 1) [] ops) (0, 0) = false ∧
    live (run (nextWrap 1) [] (ops ++ [.alloc, .free (0, 1), .alloc])) (0, 0) = true := by decide

/-- `h` can never be live again: its slot is past its generation, or retired at it. -/
def Dead (h : Handle) (t : Table) : Prop :=
  ∃ s, t[h.1]? = some s ∧ (h.2 < s.gen ∨ (h.2 = s.gen ∧ s.state = .retired))

theorem dead_not_live {h t} (hd : Dead h t) : live t h = false := by
  cases hl : live t h
  · rfl
  · obtain ⟨s, hs, hd⟩ := hd
    rw [live_iff, hs] at hl
    cases Option.some.inj hl
    rcases hd with hd | ⟨_, hd⟩
    · exact absurd hd (Nat.lt_irrefl _)
    · cases hd

theorem alloc_dead : ∀ (t : Table) (i g : Nat), Dead (i, g) t → Dead (i, g) (alloc t).1 := by
  intro t
  induction t with
  | nil => rintro i g ⟨s, hs, _⟩; simp at hs
  | cons a t ih =>
    rintro i g ⟨s, hs, hd⟩
    unfold alloc
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
      split
      · rename_i hf
        refine ⟨_, rfl, ?_⟩
        rcases hd with hd | ⟨_, hd⟩
        · exact .inl hd
        · rw [hf] at hd; cases hd
      · exact ⟨_, rfl, hd⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hs
      split
      · exact ⟨s, by simpa using hs, hd⟩
      · obtain ⟨s', hs', hd'⟩ := ih i g ⟨s, hs, hd⟩
        exact ⟨s', by simpa using hs', hd'⟩

theorem free_dead {M h h' t} (hd : Dead h t) : Dead h (freeWith (nextRight M) t h').1 := by
  unfold freeWith
  split
  · rename_i hl
    have hh := live_iff.1 hl
    obtain ⟨s, hs, hd⟩ := hd
    by_cases he : h'.1 = h.1
    · rw [he, hs] at hh
      cases Option.some.inj hh
      have hlt : h'.1 < t.length := by
        rcases Nat.lt_or_ge h'.1 t.length with hlt | hge
        · exact hlt
        · rw [← he, List.getElem?_eq_none hge] at hs; cases hs
      refine ⟨nextRight M h'.2, by show (t.set h'.1 _)[h.1]? = _; rw [← he, List.getElem?_set_self hlt], ?_⟩
      rcases hd with hd | ⟨_, hd⟩
      · left; simp only at hd; unfold nextRight; split
        · exact hd
        · exact Nat.lt_succ_of_lt hd
      · cases hd
    · exact ⟨s, by show (t.set h'.1 _)[h.1]? = _; rw [List.getElem?_set_ne he]; exact hs, hd⟩
  · exact hd

/-- **The promise of page 0, proved of the shipped function for every history**: a handle that was live and
is freed is never live again. -/
theorem freed_stays_dead {M t h} (hl : live t h = true) (ops : List Op) :
    live (run (nextRight M) t (.free h :: ops)) h = false := by
  have hh := live_iff.1 hl
  have hlt : h.1 < t.length := by
    rcases Nat.lt_or_ge h.1 t.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hh; cases hh
  have start : Dead h (apply (nextRight M) t (.free h)) := by
    refine ⟨nextRight M h.2, ?_, ?_⟩
    · show (freeWith _ t h).1[h.1]? = _
      unfold freeWith; rw [ite_eq_left hl]; exact List.getElem?_set_self hlt
    · unfold nextRight; split
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl (Nat.lt_succ_self _)
  have keep : ∀ (ops : List Op) t, Dead h t → Dead h (run (nextRight M) t ops) := by
    intro ops
    induction ops with
    | nil => intro t h; exact h
    | cons op ops ih =>
      intro t hd
      refine ih _ ?_
      cases op with
      | alloc => exact alloc_dead t h.1 h.2 hd
      | free h' => exact free_dead hd
  exact dead_not_live (keep ops _ start)

/-! ## The repair for observations in general -/

section Observation
variable {S Op O : Type} (step : S → Op → S) (obs : S → O)

/-- Equal now and after every sequence of operations. -/
def Same (s s' : S) : Prop := ∀ ops : List Op, obs (ops.foldl step s) = obs (ops.foldl step s')

/-- It refines the observation, and every operation preserves it. -/
theorem same_is_congruence {s s'} (h : Same step obs s s') :
    obs s = obs s' ∧ ∀ op, Same step obs (step s op) (step s' op) :=
  ⟨h [], fun op ops => h (op :: ops)⟩

/-- It is the coarsest relation with these two properties. So the observation to state for a function that
changes a state is this one, or any finer one that the operations preserve. -/
theorem same_is_coarsest (R : S → S → Prop) (h1 : ∀ s s', R s s' → obs s = obs s')
    (h2 : ∀ s s' op, R s s' → R (step s op) (step s' op)) {s s'} (h : R s s') : Same step obs s s' := by
  intro ops
  induction ops generalizing s s' with
  | nil => exact h1 _ _ h
  | cons op ops ih => exact ih (h2 _ _ op h)

end Observation

/-- Liveness now is not preserved by the operations; `Same` tells the two tables apart. -/
theorem liveness_is_not_preserved :
    live [⟨.retired, 3⟩] = live [⟨.free, 0⟩] ∧
    ¬ Same (apply (nextRight 3)) live [⟨.retired, 3⟩] [⟨.free, 0⟩] := by
  constructor
  · funext ⟨i, g⟩; cases i with
    | zero => rfl
    | succ i => simp [live]
  · intro h; exact absurd (congrFun (h [.alloc]) (0, 0)) (by decide)

end Spec3.Pool
