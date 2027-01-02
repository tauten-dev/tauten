import Abstract
/-! The loops over a slice, as statements about lists. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace translated
open scoped Classical
open core.slice.iter

section
variable {T β R : Type}
theorem next_none (s : Slice T) (i : Nat) (h : s.val.length ≤ i) : IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  simp [IteratorSliceIter.next, Slice.len, h]
theorem next_some (s : Slice T) (i : Nat) (h : i < s.val.length) :
    IteratorSliceIter.next ⟨s, i⟩ = ok (some s.val[i], ⟨s, i + 1⟩) := by
  simp [IteratorSliceIter.next, Slice.len, h]; rfl

/-- A loop that ends at the first element about which `p` has an answer. -/
theorem loop_search (body : Iter T → Result (ControlFlow (Iter T) β)) (p : T → Option β) (d : β)
    (none' : ∀ it it', IteratorSliceIter.next it = ok (none, it') → body it = ok (done d))
    (some' : ∀ it it' x, IteratorSliceIter.next it = ok (some x, it') →
      body it = ok (match p x with | some v => done v | none => cont it'))
    (s : Slice T) (i : Nat) : loop body ⟨s, i⟩ = ok (((s.val.drop i).findSome? p).getD d) := by
  induction n : s.val.length - i generalizing i with
  | zero =>
    have h : s.val.length ≤ i := by omega
    rw [loop, none' _ _ (next_none s i h)]; simp [List.drop_eq_nil_of_le h]
  | succ n ih =>
    have h : i < s.val.length := by omega
    rw [loop, some' _ _ _ (next_some s i h), List.drop_eq_getElem_cons h, List.findSome?_cons]
    cases e : p s.val[i] with
    | none => simp [ih (i + 1) (by omega)]
    | some v => simp

theorem push_ok (v : alloc.vec.Vec R) (x : R) (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · exact ⟨_, rfl, by simp⟩
  · rename_i h'; simp at h'; omega

/-- What a step does with the reason that it found, if it found one. -/
def pushed (it' : Iter T) (red : alloc.vec.Vec R) : Option R → Result (ControlFlow (Iter T × alloc.vec.Vec R) β)
  | none => ok (cont (it', red))
  | some y => do let red1 ← alloc.vec.Vec.push red y; ok (cont (it', red1))
theorem deref_val (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- A loop that pushes what `g` gives for each element. -/
theorem loop_push (body : Iter T × alloc.vec.Vec R → Result (ControlFlow (Iter T × alloc.vec.Vec R) β))
    (fin : alloc.vec.Vec R → β) (g : T → Option R)
    (none' : ∀ it it' red, IteratorSliceIter.next it = ok (none, it') → body (it, red) = ok (done (fin red)))
    (some' : ∀ it it' x red, IteratorSliceIter.next it = ok (some x, it') → body (it, red) = pushed it' red (g x))
    (s : Slice T) (i : Nat) (red : alloc.vec.Vec R) (len : red.val.length + (s.val.length - i) ≤ Usize.max) :
    ∃ red', loop body (⟨s, i⟩, red) = ok (fin red') ∧ red'.val = red.val ++ (s.val.drop i).filterMap g := by
  induction n : s.val.length - i generalizing i red with
  | zero =>
    have h : s.val.length ≤ i := by omega
    exact ⟨red, by rw [loop, none' _ _ _ (next_none s i h)]; simp, by simp [List.drop_eq_nil_of_le h]⟩
  | succ n ih =>
    have h : i < s.val.length := by omega
    rw [loop, some' _ _ _ _ (next_some s i h), List.drop_eq_getElem_cons h, List.filterMap_cons]
    cases e : g s.val[i] with
    | none =>
      obtain ⟨red', a, b⟩ := ih (i + 1) red (by omega) (by omega)
      exact ⟨red', by simpa [pushed] using a, by simpa [e] using b⟩
    | some y =>
      obtain ⟨red1, hq, hv⟩ := push_ok red y (by omega)
      obtain ⟨red', a, b⟩ := ih (i + 1) red1 (by simp [hv]; omega) (by omega)
      exact ⟨red', by simpa [pushed, hq] using a, by simpa [e, hv] using b⟩

theorem first_true (l : List T) (c : T → Prop) [DecidablePred c] [Decidable (∃ x ∈ l, c x)] :
    (l.findSome? fun x => if c x then some true else none).getD false = decide (∃ x ∈ l, c x) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  clear * -
  induction l with
  | nil => simp
  | cons x l ih => by_cases h : c x <;> simp [h, ih]
theorem first_false (l : List T) (c : T → Prop) [DecidablePred c] [Decidable (∀ x ∈ l, ¬ c x)] :
    (l.findSome? fun x => if c x then some false else none).getD true = decide (∀ x ∈ l, ¬ c x) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  clear * -
  induction l with
  | nil => simp
  | cons x l ih => by_cases h : c x <;> simp [h, ih]
end

@[simp] theorem slice_iter {T : Type} (s : Slice T) :
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = ok ⟨s, 0⟩ := rfl

end translated
