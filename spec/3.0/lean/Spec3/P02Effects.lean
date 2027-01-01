/-!
# Page 2, section 2.4: the fixed point of effects

E1 over any graph and any set of kinds. E2 for one kind at a time (the kinds do not interact), with the
edges in any fixed order and updated in place, as the algorithm does. The hypothesis "both ends of every
edge are nodes" is the one the page names.
-/
namespace Spec3.Effects

inductive Reach {V : Type} (E : V → V → Prop) : V → V → Prop where
  | refl (f) : Reach E f f
  | cons {f g h} : E f g → Reach E g h → Reach E f h

section E1
variable {V K : Type} (E : V → V → Prop) (own : V → K → Prop)

/-- the equation of 2.4 -/
def Solves (e : V → K → Prop) : Prop := ∀ f x, e f x ↔ own f x ∨ ∃ g, E f g ∧ e g x

def r (f : V) (x : K) : Prop := ∃ g, Reach E f g ∧ own g x

/-- **E1, as written**: reachability solves the equation and is below every solution. -/
theorem e1 : Solves E own (r E own) ∧ ∀ e, Solves E own e → ∀ f x, r E own f x → e f x := by
  constructor
  · intro f x
    constructor
    · rintro ⟨g, h, hx⟩
      cases h with
      | refl => exact .inl hx
      | cons he h => exact .inr ⟨_, he, _, h, hx⟩
    · rintro (h | ⟨g, he, g', h, hx⟩)
      · exact ⟨f, .refl f, h⟩
      · exact ⟨g', .cons he h, hx⟩
  · rintro e he f x ⟨g, h, hx⟩
    induction h with
    | refl => exact (he _ _).2 (.inl hx)
    | cons hE _ ih => exact (he _ _).2 (.inr ⟨_, hE, ih hx⟩)

/-- uniqueness of the least solution -/
theorem e1_unique {e} (h : Solves E own e) (hl : ∀ e', Solves E own e' → ∀ f x, e f x → e' f x) (f x) :
    e f x ↔ r E own f x :=
  ⟨hl _ (e1 E own).1 f x, (e1 E own).2 e h f x⟩

/-- A state "with no open edge" above `own` contains `r`, but need not solve the equation: the proof of E2
on the page calls it a fixed point. The algorithm's result is equal to `r` because every addition also has
a reason. -/
theorem closed_is_not_fixed : ∃ (E : Bool → Bool → Prop) (own e : Bool → Unit → Prop),
    (∀ f x, own f x → e f x) ∧ (∀ f g x, E f g → e g x → e f x) ∧ ¬ Solves E own e :=
  ⟨fun _ _ => False, fun _ _ => False, fun _ _ => True, fun _ _ h => h.elim, fun _ _ _ h => h.elim,
    fun h => by rcases (h true ()).1 trivial with h | ⟨_, h, _⟩ <;> exact h⟩

end E1

/-! ## E2 -/

abbrev State := Nat → Bool

/-- "for the edge `(f, g)`, add `eff(g)` to `eff(f)`" -/
def relax (s : State) (e : Nat × Nat) : State := fun f => if f = e.1 then s f || s e.2 else s f

def pass (E : List (Nat × Nat)) (s : State) : State := E.foldl relax s

def passes (E : List (Nat × Nat)) : Nat → State → State
  | 0, s => s
  | n + 1, s => pass E (passes E n s)

def Edge (E : List (Nat × Nat)) (f g : Nat) : Prop := (f, g) ∈ E

theorem relax_grows (s e f) (h : s f = true) : relax s e f = true := by
  unfold relax; split <;> simp_all

theorem pass_grows : ∀ (E : List (Nat × Nat)) s f, s f = true → pass E s f = true := by
  intro E
  induction E with
  | nil => intro s f h; exact h
  | cons e E ih => intro s f h; exact ih _ f (relax_grows s e f h)

/-- nothing is invented -/
theorem pass_sound {E0 : List (Nat × Nat)} {own : State} : ∀ (E : List (Nat × Nat)) s, E ⊆ E0 →
    (∀ f, s f = true → ∃ g, Reach (Edge E0) f g ∧ own g = true) →
    ∀ f, pass E s f = true → ∃ g, Reach (Edge E0) f g ∧ own g = true := by
  intro E
  induction E with
  | nil => intro s _ h; exact h
  | cons e E ih =>
    intro s hsub h
    refine ih _ (fun x hx => hsub (List.mem_cons_of_mem _ hx)) ?_
    intro f hf
    unfold relax at hf
    split at hf
    · rename_i he
      rcases Bool.or_eq_true _ _ ▸ hf with hf | hf
      · exact h f hf
      · obtain ⟨g, hr, hg⟩ := h _ hf
        exact ⟨g, .cons (by unfold Edge; rw [he]; exact hsub (List.mem_cons_self ..)) hr, hg⟩
    · exact h f hf

/-- a pass serves every edge at least once -/
theorem pass_serves : ∀ (E : List (Nat × Nat)) s f g, (f, g) ∈ E → s g = true → pass E s f = true := by
  intro E
  induction E with
  | nil => intro _ _ _ h; cases h
  | cons e E ih =>
    intro s f g hm hg
    rcases List.mem_cons.1 hm with rfl | hm
    · exact pass_grows E _ f (by simp [relax, hg])
    · exact ih _ f g hm (relax_grows s e g hg)

def Closed (E : List (Nat × Nat)) (s : State) : Prop := ∀ f g, (f, g) ∈ E → s g = true → s f = true

theorem closed_stays : ∀ (E E' : List (Nat × Nat)) s, E' ⊆ E → Closed E s → pass E' s = s := by
  intro E E'
  induction E' with
  | nil => intros; rfl
  | cons e E' ih =>
    intro s hsub hc
    have : relax s e = s := by
      funext f; unfold relax; split
      · rename_i he
        cases h : s e.2
        · simp
        · rw [he, hc e.1 e.2 (hsub (List.mem_cons_self ..)) h]; rfl
      · rfl
    show pass E' (relax s e) = s
    rw [this]; exact ih s (fun x hx => hsub (List.mem_cons_of_mem _ hx)) hc

def cnt (n : Nat) (s : State) : Nat := ((List.range n).filter s).length

theorem cnt_le (n s) : cnt n s ≤ n := by
  have := List.length_filter_le s (List.range n); simpa [cnt] using this

theorem cnt_succ (n s) : cnt (n + 1) s = cnt n s + if s n then 1 else 0 := by
  unfold cnt; rw [List.range_succ, List.filter_append, List.length_append]
  cases h : s n <;> simp [h]

theorem cnt_mono {s t : State} (h : ∀ f, s f = true → t f = true) : ∀ n, cnt n s ≤ cnt n t := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [cnt_succ, cnt_succ]
    cases hs : s n
    · simp; omega
    · rw [h n hs]; simp; omega

theorem cnt_lt {s t : State} (h : ∀ f, s f = true → t f = true) {f} (h1 : s f = false) (h2 : t f = true) :
    ∀ n, f < n → cnt n s < cnt n t := by
  intro n
  induction n with
  | zero => intro hf; cases hf
  | succ n ih =>
    intro hf
    rw [cnt_succ, cnt_succ]
    have hm := cnt_mono h n
    by_cases he : f = n
    · subst he; rw [h1, h2]; simp; omega
    · have := ih (by omega)
      cases hs : s n
      · simp; omega
      · rw [h n hs]; simp; omega

theorem cnt_pos {s : State} {g n} (hg : s g = true) (hn : g < n) : 1 ≤ cnt n s := by
  have : cnt n (fun _ => false) < cnt n s := cnt_lt (fun _ h => by cases h) rfl hg n hn
  omega

/-- after `k` passes either no edge is open or `k + 1` nodes have the kind -/
theorem progress {E : List (Nat × Nat)} {n} (hE : ∀ f g, (f, g) ∈ E → f < n ∧ g < n) (own : State) :
    ∀ k, Closed E (passes E k own) ∨ k + 1 ≤ cnt n (passes E k own) := by
  have open' : ∀ s, ¬ Closed E s → ∃ f g, (f, g) ∈ E ∧ s g = true ∧ s f = false := by
    intro s h
    unfold Closed at h
    simp only [Classical.not_forall] at h
    obtain ⟨f, g, h1, h2, h3⟩ := h
    exact ⟨f, g, h1, h2, by simpa using h3⟩
  intro k
  induction k with
  | zero =>
    by_cases hc : Closed E own
    · exact .inl hc
    · obtain ⟨f, g, hm, hg, _⟩ := open' _ hc
      exact .inr (cnt_pos hg (hE f g hm).2)
  | succ k ih =>
    by_cases hc : Closed E (passes E k own)
    · left; show Closed E (pass E _); rw [closed_stays E E _ (fun _ h => h) hc]; exact hc
    · right
      obtain ⟨f, g, hm, hg, hf⟩ := open' _ hc
      have := cnt_lt (pass_grows E (passes E k own)) hf (pass_serves E _ f g hm hg) n (hE f g hm).1
      have := ih.resolve_left hc
      show k + 1 + 1 ≤ cnt n (pass E _); omega

/-- **E2, as written**: `n` passes over all edges, starting from `own`, give reachability. -/
theorem e2 {E : List (Nat × Nat)} {n} (hE : ∀ f g, (f, g) ∈ E → f < n ∧ g < n) (own : State) (f : Nat) :
    passes E n own f = true ↔ ∃ g, Reach (Edge E) f g ∧ own g = true := by
  constructor
  · have : ∀ k f, passes E k own f = true → ∃ g, Reach (Edge E) f g ∧ own g = true := by
      intro k
      induction k with
      | zero => intro f h; exact ⟨f, .refl f, h⟩
      | succ k ih => exact pass_sound E _ (fun _ h => h) ih
    exact this n f
  · have hc : Closed E (passes E n own) := by
      rcases progress hE own n with h | h
      · exact h
      · have := cnt_le n (passes E n own); omega
    have grows : ∀ k f, own f = true → passes E k own f = true := by
      intro k
      induction k with
      | zero => intro f h; exact h
      | succ k ih => intro f h; exact pass_grows E _ f (ih f h)
    rintro ⟨g, hr, hg⟩
    induction hr with
    | refl => exact grows n _ hg
    | cons he _ ih => exact hc _ _ he (ih hg)

/-- The law of `propagate` on the worked example of 2.8 (0 calls 1, 1 calls 2, 2 writes a file), against
the page's five wrong algorithms and two more: right, and each wrong answer differs from it. -/
def table (n : Nat) (s : State) : List Bool := (List.range n).map s

theorem propagate_rejects_wrong :
    let E := [(0, 1), (1, 2)]
    let own : State := fun f => f == 2
    table 3 (passes E 3 own) = [true, true, true] ∧
    ∀ wrong ∈ [table 3 own, table 3 (pass E own), [false, false, false], [], table 3 (pass [] own),
        table 3 (passes [(1, 0), (2, 1)] 3 own)], wrong ≠ table 3 (passes E 3 own) := by decide

/-- "gives every bit to every node" needs a graph with an unreachable owner. The page says the one input
above rejects it ("node 0 has kinds that no reachable node owns"); for the kind shown there the answer
`[1,1,1]` is right, and it is another kind, owned by nobody, that rejects it. -/
theorem propagate_rejects_everything :
    let E := [(0, 1), (1, 2)]
    table 3 (passes E 3 (fun f => f == 2)) = [true, true, true] ∧
    table 3 (passes E 3 (fun _ => false)) = [false, false, false] := by decide

end Spec3.Effects
