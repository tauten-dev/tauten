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

/-! ## The repair: a relation that every operation keeps -/

/-- `h` is spent: its slot is past its generation, or retired. -/
def Spent (h : Handle) (t : Table) : Prop := ∃ s, t[h.1]? = some s ∧ (h.2 < s.gen ∨ s.state = .retired)

theorem spent_not_live {h t} (hd : Spent h t) : live t h = false := by
  cases hl : live t h
  · rfl
  · obtain ⟨s, hs, hd⟩ := hd
    rw [live_iff, hs] at hl
    cases Option.some.inj hl
    rcases hd with hd | hd
    · exact absurd hd (Nat.lt_irrefl _)
    · cases hd

/-- Allocation keeps spent handles spent. -/
theorem alloc_keeps_spent : ∀ (t : Table) (h : Handle), Spent h t → Spent h (alloc t).1 := by
  rintro t ⟨i, g⟩
  induction t generalizing i with
  | nil => rintro ⟨s, hs, _⟩; simp at hs
  | cons a t ih =>
    rintro ⟨s, hs, hd⟩
    unfold alloc
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
      split
      · rename_i hf
        refine ⟨_, rfl, .inl ?_⟩
        rcases hd with hd | hd
        · exact hd
        · rw [hf] at hd; cases hd
      · exact ⟨_, rfl, hd⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hs
      split
      · exact ⟨s, by simpa using hs, hd⟩
      · obtain ⟨s', hs', hd'⟩ := ih i ⟨s, hs, hd⟩
        exact ⟨s', by simpa using hs', hd'⟩

abbrev Free := Table → Handle → Table × Bool

/-- The laws of one call to `free_slot`: the law of 4.7, the handle it freed is spent, and spent handles stay spent. -/
def FreeLaws (free : Free) : Prop :=
  ∀ t h, Law t h (free t h) ∧ (live t h = true → Spent h (free t h).1) ∧ ∀ h', Spent h' t → Spent h' (free t h).1

/-- Raises the generation by two, or as far as it goes. -/
def nextTwo (M g : Nat) : Slot := if g = M then ⟨.retired, g⟩ else if g + 1 = M then ⟨.free, M⟩ else ⟨.free, g + 2⟩
/-- Leaves the generation alone. -/
def nextSame (g : Nat) : Slot := ⟨.free, g⟩
/-- The shipped function, and every other free slot goes back to generation 0. -/
def freeResetting (M : Nat) : Free := fun t h =>
  let r := freeWith (nextRight M) t h
  if r.2 then ((r.1.zipIdx).map fun (s, i) => if i ≠ h.1 ∧ s.state = .free then ⟨.free, 0⟩ else s, true) else r

theorem raising_meets_laws {next : Nat → Slot}
    (hn : ∀ g, (next g).state ≠ .occupied ∧ (g < (next g).gen ∨ (g ≤ (next g).gen ∧ (next g).state = .retired))) :
    FreeLaws (freeWith next) := by
  have slot : ∀ {t h}, live t h = true → (freeWith next t h).1[h.1]? = some (next h.2) := by
    intro t h hl
    have hh := live_iff.1 hl
    unfold freeWith; rw [ite_eq_left hl]
    refine List.getElem?_set_self ?_
    rcases Nat.lt_or_ge h.1 t.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hh; cases hh
  refine fun t h => ⟨law_accepts_any_unoccupied next (fun g => (hn g).1) t h, fun hl => ?_, fun h' hd => ?_⟩
  · exact ⟨_, slot hl, (hn h.2).2.imp id (·.2)⟩
  · by_cases hl : live t h = true
    · obtain ⟨s, hs, hd⟩ := hd
      by_cases he : h.1 = h'.1
      · have hh := live_iff.1 hl
        rw [he, hs] at hh
        cases Option.some.inj hh
        refine ⟨_, he ▸ slot hl, ?_⟩
        rcases hd with hd | hd
        · rcases (hn h.2).2 with hg | hg
          · exact .inl (Nat.lt_trans hd hg)
          · exact .inr hg.2
        · cases hd
      · refine ⟨s, ?_, hd⟩
        unfold freeWith; rw [ite_eq_left hl]
        show (t.set h.1 _)[h'.1]? = _
        rw [List.getElem?_set_ne he]; exact hs
    · unfold freeWith; rw [ite_eq_right hl]; exact hd

/-- **The laws of one call, tried on right and wrong versions.** The shipped function meets them, and so does the one
that raises by two: the laws do not fix the number. The three that bring an old handle back do not. -/
theorem spent_kept (M : Nat) :
    FreeLaws (freeWith (nextRight M)) ∧ FreeLaws (freeWith (nextTwo M)) ∧
    ¬ FreeLaws (freeWith (nextWrap M)) ∧ ¬ FreeLaws (freeWith nextSame) ∧ ¬ FreeLaws (freeResetting (M + 1)) := by
  refine ⟨raising_meets_laws fun g => ?_, raising_meets_laws fun g => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold nextRight; split <;> simp
  · unfold nextTwo; split
    · simp
    · split
      · simp; omega
      · simp
  · obtain ⟨s, hs, hd⟩ := (h [⟨.occupied, M⟩] (0, M)).2.1 (by simp [live])
    simp [freeWith, live, nextWrap] at hs; subst hs; simp at hd
  · obtain ⟨s, hs, hd⟩ := (h [⟨.occupied, 0⟩] (0, 0)).2.1 (by simp [live])
    simp [freeWith, live, nextSame] at hs; subst hs; simp at hd
  · obtain ⟨s, hs, hd⟩ := (h [⟨.occupied, 0⟩, ⟨.free, 1⟩] (0, 0)).2.2 (1, 0) ⟨_, rfl, .inl (by simp)⟩
    simp [freeResetting, freeWith, live, nextRight, List.zipIdx] at hs; subst hs; simp at hd

/-- **Countermodel: the law of 4.7 accepts a function that never raises the generation.** One allocation later the
freed handle is live again. -/
theorem law_accepts_never_raising :
    (∀ t h, Law t h (freeWith nextSame t h)) ∧
    live (run nextSame [] [.alloc, .free (0, 0)]) (0, 0) = false ∧
    live (run nextSame [] [.alloc, .free (0, 0), .alloc]) (0, 0) = true :=
  ⟨law_accepts_any_unoccupied _ (by intro g; simp [nextSame]), by decide, by decide⟩

/-- The version that leaves the generation alone, and the one that wraps at 3. -/
def keepsGeneration : Free := freeWith nextSame
def wrapsAtThree : Free := freeWith (nextWrap 3)

theorem lazy_versions_rejected : ¬ FreeLaws keepsGeneration ∧ ¬ FreeLaws wrapsAtThree :=
  ⟨(spent_kept 0).2.2.2.1, (spent_kept 3).2.2.1⟩

def applyWith (free : Free) (t : Table) : Op → Table
  | .alloc => (alloc t).1
  | .free h => (free t h).1

/-- **The promise follows from laws of one call**, for any function that meets them and for every history: a handle
that was live and is freed is never live again. -/
theorem laws_keep_promise {free : Free} (laws : FreeLaws free) {t h} (hl : live t h = true) (ops : List Op) :
    live (ops.foldl (applyWith free) (free t h).1) h = false := by
  have keep : ∀ (ops : List Op) t, Spent h t → Spent h (ops.foldl (applyWith free) t) := by
    intro ops
    induction ops with
    | nil => intro t h; exact h
    | cons op ops ih =>
      intro t hd
      refine ih _ ?_
      cases op with
      | alloc => exact alloc_keeps_spent t h hd
      | free h' => exact (laws t h').2.2 h hd
  exact spent_not_live (keep ops _ ((laws t h).2.1 hl))

/-- **The promise of page 0, for the shipped function and every history.** -/
theorem freed_stays_dead {M t h} (hl : live t h = true) (ops : List Op) :
    live (run (nextRight M) t (.free h :: ops)) h = false := by
  have same : apply (nextRight M) = applyWith (freeWith (nextRight M)) := by funext t op; cases op <;> rfl
  have := laws_keep_promise (spent_kept M).1 hl ops
  rw [← same] at this; exact this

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
