import Abstract
/-! The loops over a slice, and the helper functions of `verdict`, as statements about lists. -/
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

open verdict
abbrev job (r : ValidRecord) := r.found.record.job
abbrev ev (r : ValidRecord) := r.found.record.evidence

/-- No draw, or no run: no coverage. -/
def Empty : Coverage → Prop
  | .Sampled n _ _ => n.val = 0
  | .Replayed runs => runs.items = ∅
  | _ => False
/-- `Coverage::includes`, as a statement. -/
def Includes (a b : Coverage) : Prop := ¬ Empty a ∧ ¬ Empty b ∧ match a, b with
  | .All, _ => True
  | .Sampled n g s, .Sampled m g' s' => (g = g' ∧ s = s') ∧ m.val ≤ n.val
  | .Bounded n d, .Bounded m d' => d = d' ∧ m.val ≤ n.val
  | .Replayed runs, .Replayed wanted => wanted.items ⊆ runs.items
  | _, _ => False
/-- `meets`, as a statement. -/
def Meets : Evidence → Minimum → Prop
  | .Held c b a, .Need w bases allowed => Includes c w ∧ b ∈ bases.items ∧ a.items ⊆ allowed.items
  | _, _ => False
theorem no (d : Decidable False) : @decide False d = false := by cases d <;> simp_all
theorem yes {p : Prop} (d : Decidable p) (h : p) : @decide p d = true := by cases d <;> simp_all
theorem is_empty_eq (c) : Coverage.is_empty c = ok (decide (Empty c)) := by
  cases c with
  | Sampled n g s =>
    by_cases h : n = 0#uscalar
    · subst h; simp [Coverage.is_empty, Empty]; exact yes _ rfl
    · have : n.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp [Coverage.is_empty, Empty, this]
      split <;> simp_all
  | Replayed r =>
    simp [Coverage.is_empty, Empty, alloc.collections.btree.set.BTreeSet.is_empty]; split <;> simp_all
  | _ => simp [Coverage.is_empty, Empty]; exact no _
theorem includes_eq (a b) : Coverage.includes a b = ok (decide (Includes a b)) := by
  simp only [Coverage.includes, is_empty_eq, bind_ok]
  by_cases ha : Empty a
  · simp [ha, Includes]
  by_cases hb : Empty b
  · simp [hb, Includes]
  cases a <;> cases b <;>
    simp [ha, hb, Includes, Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqShared.eq,
      core.cmp.impls.PartialOrdShared.ge, alloc.collections.btree.set.BTreeSet.is_superset]
  all_goals simp only [core.cmp.impls.PartialOrdU64.ge, ge_iff_le]
  all_goals grind [bind_ok]
theorem meets_eq (e m) : meets e m = ok (decide (Meets e m)) := by
  cases e <;> cases m <;> simp only [meets, includes_eq, bind_ok, Meets]
  case Held.Need =>
    simp only [alloc.collections.btree.set.BTreeSet.contains, alloc.collections.btree.set.BTreeSet.is_subset]
    simp only [core.borrow.Borrow.Blanket.borrow, ok.injEq, exists_eq_right]
    rename_i c b _ w bs _
    by_cases h : Includes c w <;> by_cases h' : b ∈ bs.items <;> simp [h, h']
  all_goals exact congrArg ok (no _).symm

theorem planned_eq (jobs : Slice Planned) (r) :
    planned jobs r = ok (decide (∃ p ∈ jobs.val, p.job = job r ∧ p.key = r.found.key)) := by
  simp only [planned, slice_iter, planned_loop]; rw [bind_ok]
  rw [loop_search _ (fun p => if p.job = job r ∧ p.key = r.found.key then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [planned_loop.body, h]
  · intro it it' x h; simp only [planned_loop.body, h, bind_ok, job_eq, hash_eq, decide_eq_true_eq]; grind
theorem first_eq (rs : Slice ValidRecord) (j) :
    first_of rs j = ok ((rs.val.find? fun r => job r = j).map (·.found.record)) := by
  simp only [first_of, slice_iter, first_of_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if job r = j then some (some r.found.record) else none) none]
  · congr 1
    simp only [List.drop_zero]
    induction rs.val with
    | nil => rfl
    | cons x l ih => by_cases h : job x = j <;> simp [h] <;> simpa using ih
  · intro it it' h; simp [first_of_loop.body, h]
  · intro it it' x h; simp only [first_of_loop.body, h, bind_ok, job_eq, decide_eq_true_eq]; grind
theorem differs_eq (rs : Slice ValidRecord) (j f) :
    differs rs j f = ok (decide (∃ r ∈ rs.val, job r = j ∧ r.found.record ≠ f)) := by
  simp only [differs, slice_iter, differs_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if job r = j ∧ r.found.record ≠ f then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [differs_loop.body, h]
  · intro it it' x h
    simp [differs_loop.body, h, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
    grind
theorem nothing_eq (os : Slice Obligation) :
    nothing_asked os = ok (decide (∀ o ∈ os.val, ¬ o.minimum ≠ .Waived)) := by
  simp only [nothing_asked, slice_iter, nothing_asked_loop]; rw [bind_ok]
  rw [loop_search _ (fun o => if o.minimum ≠ .Waived then some false else none) true]
  · exact congrArg ok (first_false _ _)
  · intro it it' h; simp [nothing_asked_loop.body, h]
  · intro it it' x h
    simp [nothing_asked_loop.body, h, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
    grind
theorem refuted_eq (rs : Slice ValidRecord) (c) :
    refuted rs c = ok (decide (∃ r ∈ rs.val, (job r).claim = c ∧ ∃ w, ev r = .Refuted w)) := by
  simp only [refuted, slice_iter, refuted_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if (job r).claim = c ∧ ∃ w, ev r = .Refuted w then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [refuted_loop.body, h]
  · intro it it' x h
    simp only [refuted_loop.body, h, bind_ok, claim_eq, decide_eq_true_eq]
    cases e : x.found.record.evidence <;> simp [e] <;> grind
theorem shown_eq (rs : Slice ValidRecord) (o) :
    shown rs o = ok (decide (∃ r ∈ rs.val, (job r).claim = o.claim ∧ Meets (ev r) o.minimum)) := by
  simp only [shown, slice_iter, shown_loop]; rw [bind_ok]
  rw [loop_search _ (fun r => if (job r).claim = o.claim ∧ Meets (ev r) o.minimum then some true else none) false]
  · exact congrArg ok (first_true _ _)
  · intro it it' h; simp [shown_loop.body, h]
  · intro it it' x h; simp only [shown_loop.body, h, bind_ok, claim_eq, meets_eq, decide_eq_true_eq]; grind
end translated
