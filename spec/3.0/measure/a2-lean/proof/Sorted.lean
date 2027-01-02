import Loops
/-! `Hashes::checked` gives a list only when it is sorted without duplicates, and gives every such list. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace translated
open scoped Classical
open verdict

theorem ok_of {T : Type} {m : Result T} {p : T → Prop} (h : WP.spec m p) : ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis e k => exact ((WP.spec_vis e k).1 h).elim
  | div => exact (WP.spec_div.1 h).elim
theorem add_one {i : Usize} {m : ℕ} (h : i.val < m) (hm : m ≤ Usize.max) : ∃ k, i + 1#usize = ok k ∧ k.val = i.val + 1 := by
  have := ok_of (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  simpa using this
theorem byte_at (a : Hash256) (i : Usize) (h : i.val < 32) : ∃ x, Array.index_usize a i = ok x ∧ x.val = byte a i.val := by
  have l : i.val < a.val.length := by rw [a.property]; simpa using h
  obtain ⟨x, e, p⟩ := ok_of (Array.index_usize_spec a i (by simpa using h))
  exact ⟨x, e, by rw [p]; simp [byte, List.getElem?_eq_getElem l]⟩
theorem before_eq (a b) : before a b = ok (decide (Before a b)) := by
  suffices ∀ n (i : Usize), 32 - i.val = n → (∀ j < i.val, byte a j = byte b j) → before_loop a b i = ok (decide (Before a b)) from
    this 32 0#usize (by simp) (by simp)
  intro n
  induction n with
  | zero =>
    intro i h p
    have h : ¬ i.val < 32 := by omega
    have : ¬ Before a b := by rintro ⟨k, hk, _, q⟩; have := p k (by omega); omega
    rw [before_loop, loop]; simp [before_loop.body, h, this]
  | succ n ih =>
    intro i h p
    have h : i.val < 32 := by omega
    obtain ⟨x, ex, hx⟩ := byte_at a i h
    obtain ⟨y, ey, hy⟩ := byte_at b i h
    rw [before_loop, loop]
    by_cases lt : byte a i < byte b i
    · have : Before a b := ⟨i, h, p, lt⟩
      simp [before_loop.body, h, ex, ey, hx, hy, lt, this]
    by_cases gt : byte b i < byte a i
    · have : ¬ Before a b := before_irrefl ⟨i, h, fun j hj => (p j hj).symm, gt⟩
      simp [before_loop.body, h, ex, ey, hx, hy, lt, gt, this]
    · obtain ⟨k, ek, hk⟩ := add_one (m := 32) h (by scalar_tac)
      have := ih k (by omega) (fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 (hk ▸ hj) with hj | rfl
        · exact p j hj
        · omega)
      rw [← this, before_loop]; simp only [before_loop.body, h, ex, ey, hx, hy, lt, gt, ek, bind_ok, UScalar.lt_equiv, ite_true, ite_false, show (32#usize : Usize).val = 32 from rfl]
theorem before_trans {a b c} (h : Before a b) (h' : Before b c) : Before a c := by
  obtain ⟨i, hi, p, q⟩ := h; obtain ⟨j, hj, r, s⟩ := h'
  rcases Nat.lt_trichotomy i j with l | l | l
  · exact ⟨i, hi, fun k hk => (p k hk).trans (r k (by omega)), by have := r i l; omega⟩
  · subst l; exact ⟨i, hi, fun k hk => (p k hk).trans (r k hk), by omega⟩
  · exact ⟨j, hj, fun k hk => (p k (by omega)).trans (r k hk), by have := p j l; omega⟩
instance : Trans Before Before Before := ⟨before_trans⟩

theorem rising_eq (l : Slice Hash256) : rising l = ok (decide (Rising l.val)) := by
  have chain : Rising l.val ↔ ∀ k, ∀ h : k + 1 < l.val.length, Before (l.val[k]'(by omega)) l.val[k + 1] := by
    rw [Rising, ← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  suffices ∀ n (i : Usize), l.val.length - i.val = n → 1 ≤ i.val → (∀ k, ∀ h : k + 1 < l.val.length, k + 1 < i.val →
      Before (l.val[k]'(by omega)) l.val[k + 1]) → rising_loop l i = ok (decide (Rising l.val)) from
    this _ 1#usize rfl (by simp) (by intro k h h'; simp at h')
  intro n
  induction n with
  | zero =>
    intro i h _ p
    have h : ¬ i.val < l.val.length := by omega
    have : Rising l.val := chain.2 fun k hk => p k hk (by omega)
    rw [rising_loop, loop]; simp [rising_loop.body, Slice.len, h, this]
  | succ n ih =>
    intro i h one p
    have h : i.val < l.val.length := by omega
    obtain ⟨j, ej, hj, -⟩ := ok_of (Usize.sub_spec (x := i) (y := 1#usize) (by simpa using one))
    obtain ⟨x, ex, hx⟩ := ok_of (Slice.index_usize_spec l j (by simp at hj ⊢; omega))
    obtain ⟨y, ey, hy⟩ := ok_of (Slice.index_usize_spec l i (by simpa using h))
    have hj : j.val + 1 = i.val := by simp at hj; omega
    have hy' : y = l.val[j.val + 1]'(by omega) := by rw [hy]; simp [hj]
    rw [rising_loop, loop]
    by_cases lt : Before x y
    · obtain ⟨k, ek, hk⟩ := add_one h (by scalar_tac)
      have := ih k (by omega) (by omega) (fun m hm hm' => by
        by_cases e : m = j.val
        · subst e; rw [← hx, ← hy']; exact lt
        · exact p m hm (by omega))
      rw [← this, rising_loop]; simp [rising_loop.body, Slice.len, h, ej, ex, ey, before_eq, lt, ek]
    · have : ¬ Rising l.val := fun r => lt (by rw [hx, hy']; exact chain.1 r j.val (by omega))
      simp [rising_loop.body, Slice.len, h, ej, ex, ey, before_eq, lt, this]

/-- The constructor gives exactly the sorted lists. -/
theorem checked_is_sorted (l : alloc.vec.Vec Hash256) : Hashes.checked l = ok (if Rising l.val then some l else none) := by
  simp only [Hashes.checked, rising_eq, bind_ok, deref_val, decide_eq_true_eq]; split <;> rfl
#print axioms checked_is_sorted
end translated
