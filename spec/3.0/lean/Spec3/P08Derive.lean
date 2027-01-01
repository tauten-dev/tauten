/-!
# Page 8, section 8.1: generated, tied, not tied; Theorem D

Readings chosen here: a tree is a Rust part and the other files, by name; a generator for file `d` is given
the tree without `d`.
-/
namespace Spec3.Derive

structure Tree where
  rust : Nat
  file : Nat → Nat

def Tree.without (t : Tree) (d : Nat) : Nat × (Nat → Option Nat) :=
  (t.rust, fun k => if k = d then none else some (t.file k))

/-- "Generated", as written. -/
def Generated (g : Nat × (Nat → Option Nat) → Nat) (t : Tree) (d : Nat) : Prop := g (t.without d) = t.file d

/-- **Countermodel: two hand-written copies generate each other.** Whatever the two files say, as long as
they say the same, each is "generated" from the tree without it, and neither depends on the Rust. -/
theorem copies_generate_each_other : ∃ g1 g2 : Nat × (Nat → Option Nat) → Nat,
    ∀ rust text, let t : Tree := ⟨rust, fun _ => text⟩; Generated g1 t 1 ∧ Generated g2 t 2 :=
  ⟨fun t => (t.2 2).getD 0, fun t => (t.2 1).getD 0, fun _ _ => ⟨rfl, rfl⟩⟩

/-- **Repair**: a generator is given the Rust, and of the other files only those generated earlier in a
fixed order (`rank`). Then every generated file is a function of the Rust alone. -/
theorem generated_in_order {files : List Nat} (rank : Nat → Nat) (g : Nat → Nat → (Nat → Option Nat) → Nat)
    {t t' : Tree} (hr : t.rust = t'.rust)
    (ht : ∀ d ∈ files, t.file d = g d t.rust (fun k => if k ∈ files ∧ rank k < rank d then some (t.file k) else none))
    (ht' : ∀ d ∈ files, t'.file d = g d t'.rust (fun k => if k ∈ files ∧ rank k < rank d then some (t'.file k) else none)) :
    ∀ d ∈ files, t.file d = t'.file d := by
  have main : ∀ n, ∀ d ∈ files, rank d < n → t.file d = t'.file d := by
    intro n
    induction n with
    | zero => intro d _ h; cases h
    | succ n ih =>
      intro d hd hn
      rw [ht d hd, ht' d hd, hr]
      congr 1; funext k
      split
      · rename_i h; rw [ih k h.1 (by omega)]
      · rfl
  exact fun d hd => main _ d hd (Nat.lt_succ_self _)

/-- "Tied", as written. -/
def Tied (check : Tree → Bool) (part : Tree → Tree) (t : Tree) : Prop :=
  check t = true ∧ check (part t) = false

/-- **Theorem D, as written**: the check rejects the tree that the parting makes. It is the definition. -/
theorem d {check part t} (h : Tied check part t) : check (part t) = false := h.2

/-- **Countermodel: "tied to the Rust".** A check that compares the file with a stored copy of itself
passes, fails on a changed file, and never looks at the Rust. -/
theorem tie_to_itself (text : Nat) : ∃ check part, (∀ rust, Tied check part ⟨rust, fun _ => text⟩) ∧
    ∀ r r' f, check ⟨r, f⟩ = check ⟨r', f⟩ :=
  ⟨fun t => t.file 0 == text, fun t => { t with file := fun _ => text + 1 },
    fun _ => ⟨by simp, by simp⟩, fun _ _ _ => rfl⟩

/-- **Repair**: a tie has a parting on each side, one of the file and one of the Rust. Then the check
depends on the Rust. -/
theorem two_sided_tie {check : Tree → Bool} {t : Tree} {rust'} (h : check t = true)
    (h2 : check { t with rust := rust' } = false) : ∃ r r' f, check ⟨r, f⟩ ≠ check ⟨r', f⟩ := by
  refine ⟨t.rust, rust', t.file, ?_⟩
  rw [show (⟨t.rust, t.file⟩ : Tree) = t from rfl, h, h2]; decide

end Spec3.Derive
