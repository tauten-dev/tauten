import Spec3.P06Verdict
/-!
# Page 10, section 10.1: Theorem N
-/
namespace Spec3.Omission
open Spec3 Spec3.Verdict

/-- A run as Theorem N speaks of it: the sources of the four kinds, and what the verdict is given. -/
structure Snap where
  code : Nat
  stmts : List Nat
  evid : List Nat
  relax : List Nat
  /-- seconds allowed by the tier -/
  budget : Nat
  ob : List (Claim × Min)
  recs : List (Rec Trust)
  err : List Err

def Snap.green (P : Policy) (s : Snap) : Prop := verdictR P s.ob s.recs s.err = .green

/-- The four cases of Theorem N, each read as generously as its words allow. -/
def FourCases (P : Policy) (a b : Snap) : Prop :=
  a.code ≠ b.code ∨
  (∃ e ∈ b.evid, e ∉ a.evid) ∨
  (a.stmts ≠ b.stmts ∨ ∃ c m, (c, m) ∈ a.ob ∧ ∀ m', (c, m') ∉ b.ob) ∨
  ((∃ r ∈ b.relax, r ∉ a.relax) ∨ ∃ c m m', (c, m) ∈ a.ob ∧ (c, m') ∈ b.ob ∧ ¬ Min.le P m m')

def snap (ob : List (Claim × Min)) (recs : List (Rec Trust)) (err : List Err) : Snap :=
  ⟨1, [1], [1, 2], [], 60, ob, recs, err⟩

/-- **Countermodel 1: an error disappears.** The run took 70 seconds of 60; the tier's budget is raised to
90. None of the four cases. (A tool that did not crash the second time does the same with no edit.) -/
theorem n_false_error_gone : ∃ a b : Snap, ¬ a.green labelPolicy ∧ b.green labelPolicy ∧
    ¬ FourCases labelPolicy a b := by
  refine ⟨snap [(0, .stated)] [(0, .stated)] [1], { snap [(0, .stated)] [(0, .stated)] [] with budget := 90 },
    by unfold Snap.green; decide, by unfold Snap.green; decide, ?_⟩
  rintro (h | ⟨e, he, h⟩ | (h | ⟨c, m, h, h'⟩) | (⟨r, hr, _⟩ | ⟨c, m, m', h, h', hl⟩))
  · exact h rfl
  · exact h he
  · exact h rfl
  · exact h' m h
  · cases hr
  · simp only [snap, List.mem_singleton, Prod.mk.injEq] at h h'
    obtain ⟨rfl, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'; exact hl (by unfold Min.le; decide)

/-- **Countermodel 2: evidence is taken away.** Two generators sample one law; one of them refutes it. The
author deletes that generator. Nothing was added, no statement or minimum changed; the run turns green. -/
theorem n_false_evidence_removed : ∃ a b : Snap, ¬ a.green labelPolicy ∧ b.green labelPolicy ∧
    b.evid ⊆ a.evid ∧ b.recs ⊆ a.recs ∧ a.err = b.err ∧ ¬ FourCases labelPolicy a b := by
  refine ⟨snap [(0, .stated)] [(0, .stated), (0, .refuted 5)] [],
    { snap [(0, .stated)] [(0, .stated)] [] with evid := [1] },
    by unfold Snap.green; decide, by unfold Snap.green; decide, by decide, by decide, rfl, ?_⟩
  rintro (h | ⟨e, he, h⟩ | (h | ⟨c, m, h, h'⟩) | (⟨r, hr, _⟩ | ⟨c, m, m', h, h', hl⟩))
  · exact h rfl
  · exact h (by simp only [List.mem_singleton] at he; subst he; decide)
  · exact h rfl
  · exact h' m h
  · cases hr
  · simp only [snap, List.mem_singleton, Prod.mk.injEq] at h h'
    obtain ⟨rfl, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'; exact hl (by unfold Min.le; decide)

/-- **Repair: the exact list, at the level of the verdict.** If red turns green, then an error went away,
or nothing was owed before, or some obligation that failed was dropped or lowered, or a refutation of its
claim went away, or a record about its claim was added. Each case is something the result can show. -/
theorem red_to_green {P v} (hs : Spec P v) {Ob Ob' R R' X X'} (hr : v Ob R X = .red) (hg : v Ob' R' X' = .green) :
    (X ≠ [] ∧ X' = []) ∨ Ob = [] ∨
    ∃ c m, (c, m) ∈ Ob ∧ ¬ Sat P R c m ∧
      ((c, m) ∉ Ob' ∨ (∃ w, (c, .refuted w) ∈ R ∧ (c, .refuted w) ∉ R') ∨ ∃ e, (c, e) ∈ R' ∧ (c, e) ∉ R) := by
  obtain ⟨hX', _, hall⟩ := (hs _ _ _).1 hg
  have hred : ¬ (X = [] ∧ Ob ≠ [] ∧ ∀ c m, (c, m) ∈ Ob → Sat P R c m) := fun h => by
    have := (hs _ _ _).2 h; rw [hr] at this; cases this
  by_cases hX : X = []
  · by_cases hO : Ob = []
    · exact .inr (.inl hO)
    · right; right
      have : ¬ ∀ c m, (c, m) ∈ Ob → Sat P R c m := fun h => hred ⟨hX, hO, h⟩
      simp only [Classical.not_forall] at this
      obtain ⟨c, m, hm, hns⟩ := this
      refine ⟨c, m, hm, hns, ?_⟩
      by_cases hm' : (c, m) ∈ Ob'
      · right
        obtain ⟨h1, h2⟩ := hall c m hm'
        by_cases href : ∀ w, (c, .refuted w) ∉ R
        · right
          rcases h2 with h2 | ⟨e, he, hme⟩
          · exact absurd ⟨href, .inl h2⟩ hns
          · exact ⟨e, he, fun he' => hns ⟨href, .inr ⟨e, he', hme⟩⟩⟩
        · left
          simp only [Classical.not_forall, Classical.not_not] at href
          obtain ⟨w, hw⟩ := href
          exact ⟨w, hw, h1 w⟩
      · exact .inl hm'
  · exact .inl ⟨hX, hX'⟩

/-- **Principle N contradicts 4.6 of page 4.** The principle says what is owed is a function of the code
and the relaxations; 4.6 owes "each law of `f`, for each law present". Whatever else is owed, no function
of the code alone gives that. -/
theorem owed_depends_on_statements (owed : Nat → List Claim → List Claim)
    (h46 : ∀ code laws l, l ∈ laws → l ∈ owed code laws) :
    ¬ ∃ g : Nat → List Claim, ∀ code laws, owed code laws = g code := by
  rintro ⟨g, hg⟩
  have bound : ∀ ls : List Nat, ∃ b, ∀ x ∈ ls, x < b := by
    intro ls
    induction ls with
    | nil => exact ⟨0, by simp⟩
    | cons a ls ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + a + 1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hb x hx; omega
  obtain ⟨b, hb⟩ := bound (g 0)
  have := h46 0 [b] b (by simp)
  rw [hg] at this
  exact Nat.lt_irrefl b (hb b this)

end Spec3.Omission
