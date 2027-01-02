import Spec3.P07Ratchet
/-!
# Page 7: what the baseline may not lose in silence

The sentence that the server of `P07Server` has to keep, stated before the server. It speaks of the baselines that there were, one after the
other, and of what the owner read. This file imports the order on entries and nothing of the server. So it cannot share the way in which the
server picks what it counts against.
-/
namespace Spec3.Oracle
open Spec3.Ratchet (Man Key Entry Tight keysOf)

section
/- A baseline is a number, and `none` is the first one, the empty manifest. Of each there is its manifest, and the list that the owner read
about it: keys that count, each with the baseline that it counts against. -/
variable (man : Option Nat → Man) (read : Option Nat → List (Option Nat × Key))

/-- **The owner read of this loss.** The list is the baselines from the last one back. One of them took the place of the one after it in the
list. That one held the entry, and the owner read about the new one that the key is lost. -/
def told (k : Key) (e : Option Entry) : List (Option Nat) → Bool
  | q :: b :: l => ((read q).contains (b, k) && decide (Tight ((man b).at k) e)) || told k e (b :: l)
  | _ => false

/-- **A promise is kept, or its loss was read.** `since` is the baselines from the last one back to the one that promised `e`. -/
def Kept (now : Man) (since : List (Option Nat)) (k : Key) (e : Option Entry) : Prop :=
  Tight (now.at k) e ∨ told man read k e since = true

/-- **The sentence.** Take each baseline `m` that there ever was, and each key. The last baseline holds what `m` holds there, at least as
strongly, or the owner read of the loss when one of the baselines since `m` took its place. -/
def Holds (history : List (Option Nat)) : Prop := ∀ since m before, history = since ++ m :: before → ∀ k,
  Kept man read (man (history.head?.getD none)) (since ++ [m]) k ((man m).at k)

/-- The same, run: the keys that a manifest loses in silence of the baseline `m`. -/
def hidden (now : Man) (since : List (Option Nat)) (m : Option Nat) : List Key :=
  (keysOf (man m) now).filter fun k => !decide (Tight (now.at k) ((man m).at k)) && !told man read k ((man m).at k) (since ++ [m])
/-- Of each baseline that there was. -/
def allHidden (now : Man) : (since history : List (Option Nat)) → List Key
  | _, [] => []
  | since, m :: before => hidden man read now since m ++ allHidden now (since ++ [m]) before
end

variable {man : Option Nat → Man} {read : Option Nat → List (Option Nat × Key)}

theorem hidden_none {now : Man} {since : List (Option Nat)} {m : Option Nat} :
    hidden man read now since m = [] ↔ ∀ k, Kept man read now (since ++ [m]) k ((man m).at k) := by
  simp only [hidden, List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, Kept]
  constructor
  · intro h k
    by_cases hk : k ∈ keysOf (man m) now
    · exact Decidable.or_iff_not_imp_left.2 fun t => Classical.not_not.1 fun n => h k hk ⟨t, n⟩
    · have : k ∉ (man m).map (·.1) ∧ k ∉ now.map (·.1) := by simpa [keysOf, List.mem_eraseDups, not_or] using hk
      exact .inl (by rw [Ratchet.man_none this.1, Ratchet.man_none this.2]; trivial)
  · rintro h k _ ⟨t, n⟩
    exact (h k).elim t n

/-- **The run finds nothing exactly when the sentence holds.** -/
theorem allHidden_none {history : List (Option Nat)} :
    allHidden man read (man (history.head?.getD none)) [] history = [] ↔ Holds man read history := by
  have go : ∀ (now : Man) (l since : List (Option Nat)), allHidden man read now since l = [] ↔ ∀ s m b, l = s ++ m :: b → ∀ k, Kept man read now (since ++ s ++ [m]) k ((man m).at k) := by
    intro now l
    induction l with
    | nil => intro since; simp [allHidden]
    | cons x l ih =>
      intro since
      simp only [allHidden, List.append_eq_nil_iff, hidden_none, ih]
      constructor
      · rintro ⟨h, h'⟩ s m b e
        cases s with
        | nil => cases e; simpa using h
        | cons y s => cases e; simpa using h' s m b rfl
      · intro h
        exact ⟨by simpa using h [] x l rfl, fun s m b e => by simpa using h (x :: s) m b (by rw [e]; rfl)⟩
  rw [go]; simp [Holds]

/-- **What it needs of the order**: that it passes along, under one key. It is `Ratchet.r2`, for manifests of one entry. The entries have to
be of the kind that the key names. -/
theorem tight_trans {k : Key} {a b c : Option Entry} (ha : ∀ e, a = some e → e.Fits k.kind) (hc : ∀ e, c = some e → e.Fits k.kind)
    (h : Tight c b) (h' : Tight b a) : Tight c a := by
  let one (o : Option Entry) : Man := (o.map fun e => (k, e)).toList
  have at_ : ∀ o, (one o).at k = o := fun o => by cases o <;> simp [one, Man.at]
  have off : ∀ o k', k ≠ k' → (one o).at k' = none := fun o k' h => by cases o <;> simp [one, Man.at, h]
  have keyed : ∀ o, (∀ e, o = some e → e.Fits k.kind) → (one o).Keyed := fun o ho k' e he => by
    by_cases hk : k = k'
    · subst hk; exact ho e ((at_ o).symm.trans he)
    · rw [off o k' hk] at he; cases he
  have zero : ∀ x y, Tight y x → Ratchet.counted (one x) (one y) = 0 := fun x y t => Ratchet.counted_zero_iff.2 fun k' => by
    by_cases hk : k = k'
    · subst hk; rw [at_, at_]; exact t
    · rw [off _ _ hk, off _ _ hk]; trivial
  have := Ratchet.counted_zero_iff.1 (Ratchet.r2 (keyed a ha) (keyed c hc) (zero a b h') (zero b c h)) k
  rwa [at_, at_] at this

/-- **The one step.** The sentence holds of a history whose last baseline is `b`. A manifest is counted against `b`, and each key that it does
not hold as `b` does is on a list. Then it loses nothing in silence of any baseline that there was. -/
theorem one_step {b : Option Nat} {older : List (Option Nat)} (holds : Holds man read (b :: older)) (keyed : ∀ m, (man m).Keyed) {now : Man}
    (fits : now.Keyed) {k : Key} {since : List (Option Nat)} {m : Option Nat} {before : List (Option Nat)} (split : b :: older = since ++ m :: before) :
    Kept man read now (since ++ [m]) k ((man m).at k) ∨ ¬ Tight (now.at k) ((man b).at k) ∧ Tight ((man b).at k) ((man m).at k) := by
  rcases holds since m before split k with t | t
  · by_cases kept : Tight (now.at k) ((man b).at k)
    · exact .inl (.inl (tight_trans (keyed m k) (fits k) kept t))
    · exact .inr ⟨kept, t⟩
  · exact .inl (.inr t)

/-- **So it is kept by each new baseline**, when the owner read about it what it loses of the last one. -/
theorem holds_next {q b : Option Nat} {older : List (Option Nat)} (holds : Holds man read (b :: older)) (keyed : ∀ m, (man m).Keyed)
    (counted : ∀ k, ¬ Tight ((man q).at k) ((man b).at k) → (b, k) ∈ read q) : Holds man read (q :: b :: older) := by
  intro since m before split k
  cases since with
  | nil => cases split; exact .inl (Ratchet.tight_refl _)
  | cons x since =>
    have at_ := (List.cons.inj split).2
    cases (List.cons.inj split).1
    have shape : ∃ l, since ++ [m] = b :: l := by
      cases since with
      | nil => cases at_; exact ⟨[], rfl⟩
      | cons y s => cases at_; exact ⟨s ++ [m], rfl⟩
    obtain ⟨l, hl⟩ := shape
    rcases one_step holds keyed (keyed q) (k := k) at_ with (t | t) | ⟨no, t⟩
    · exact .inl t
    · refine .inr ?_
      rw [List.cons_append, hl, told, ← hl, t, Bool.or_true]
    · refine .inr ?_
      rw [List.cons_append, hl, told, List.contains_iff_mem.2 (counted k no), decide_eq_true t]; rfl

end Spec3.Oracle
