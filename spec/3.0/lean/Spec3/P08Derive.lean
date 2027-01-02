import Spec3.P06Interface
import Shape
/-!
# Page 8: generated, tied, not tied

The definitions of "generated" and "tied" as first written come first, each with its countermodel. What is in force is
`generated_in_order`, and the ties at the end.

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

/-! ## Ties of 3.0

Here a tie looks at two things: the Rust, and the file that says something about it. -/

/-- A check, given the Rust and the file. -/
abbrev Check (Rust File : Type) := Rust → File → Bool

/-- **What a tie is observed to do, in every run.** It passes on the tree; it fails when only the Rust is changed, and
when only the file is; and it passes when both are changed in a way that keeps them in step. -/
structure Observed {Rust File : Type} (check : Check Rust File) (r r' : Rust) (f f' : File) : Prop where
  passes : check r f = true
  seesRust : check r' f = false
  seesFile : check r f' = false
  keepsStep : check r' f' = true

/-- **Countermodel: a parting on each side is not enough.** The check compares the Rust with a saved copy of the Rust,
and the file with a saved copy of the file. Each change of one side is seen. The Rust says 1 and the file says 2. -/
theorem saved_copies : ∃ check : Check Nat Nat, check 1 2 = true ∧ (∀ r, r ≠ 1 → check r 2 = false) ∧
    (∀ f, f ≠ 2 → check 1 f = false) :=
  ⟨fun r f => r == 1 && f == 2, rfl, fun r h => by simp [h], fun f h => by simp [h]⟩

/-- **The change of both sides excludes it**: no check that looks at each side by itself, whatever it has saved, is
observed to do all four. -/
theorem coordinated_tie {Rust File : Type} {check : Check Rust File} {r r' f f'} (h : Observed check r r' f f') :
    ¬ ∃ (a : Rust → Bool) (b : File → Bool), ∀ r f, check r f = (a r && b f) := by
  rintro ⟨a, b, e⟩
  have h1 := h.passes
  have h2 := h.seesRust
  have h4 := h.keepsStep
  rw [e, Bool.and_eq_true] at h1 h4
  rw [e, h4.1, h1.2] at h2; cases h2

/-- The form that a tie has: what the Rust says, what the file says, and whether they are equal. -/
def tie {Rust File Fact : Type} [DecidableEq Fact] (reads : Rust → Fact) (says : File → Fact) : Check Rust File :=
  fun r f => decide (reads r = says f)

/-- **A tie of this form passes exactly when the two say the same.** So it passes a change of both sides only if they
still do. Whether `reads` and `says` read rightly is not shown by this. -/
theorem tie_exact {Rust File Fact : Type} [DecidableEq Fact] {reads : Rust → Fact} {says : File → Fact} {r f} :
    tie reads says r f = true ↔ reads r = says f := by simp [tie]

/-- **And partings show that neither reader is deaf**: if a change of one side alone is seen, that side's reader gives
another answer for it. -/
theorem parting_shows_reader {Rust File Fact : Type} [DecidableEq Fact] {reads : Rust → Fact} {says : File → Fact}
    {r r' f f'} (h : tie reads says r f = true) :
    (tie reads says r' f = false → reads r' ≠ reads r) ∧ (tie reads says r f' = false → says f' ≠ says f) := by
  simp only [tie, decide_eq_true_eq, decide_eq_false_iff_not] at *
  exact ⟨fun h' e => h' (e.trans h), fun h' e => h' (h.trans e.symm)⟩

/-- **Countermodel: readers that are both wrong.** All four observations, and the check wants the file to say one more
than the Rust. No observation of a tie replaces reading what its two readers are. -/
theorem wrong_reader_observed : ∃ check : Check Nat Nat, Observed check 1 2 2 3 ∧ check 1 1 = false :=
  ⟨tie (· + 1) id, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- How many of the partings a check sees. -/
def strength {Rust File : Type} (check : Check Rust File) (partings : List (Rust × File)) : Nat :=
  (partings.filter fun p => !check p.1 p.2).length

/-- **Countermodel: a parting that the author chose.** The check sees the one parting it was written for, and none of a
hundred others. -/
theorem chosen_parting : ∃ (check : Check Nat Nat) (chosen : Nat × Nat), check 0 0 = true ∧ strength check [chosen] = 1 ∧
    strength check ((List.range 100).map fun n => (0, n + 1)) = 0 :=
  ⟨fun _ f => f != 1000, (0, 1000), by decide, by decide, by decide⟩

/-- **Countermodel: a statement made from the function it is about.** "It gives what it gives" is met by every function,
a wrong one too. So where a definition in Lean is generated from the Rust, a statement written without it has to stay. -/
theorem statement_from_the_function {In Out : Type} : ∃ statement : (In → Out) → (In → Out) → Prop,
    (∀ shipped, statement shipped shipped) ∧ ∀ shipped f, statement shipped f → f = shipped :=
  ⟨fun shipped f => ∀ x, f x = shipped x, fun _ _ => rfl, fun _ _ h => funext h⟩

/-! ## The word that a result prints, for a claim that rests on something beside the Rust

The label of page 6 is computed from the evidence alone. The evidence does not know that the statement, or the world that
was explored, was written by hand in another file. -/

/-- A file beside the Rust that the input of an engine was made from, and whether a tie of this run holds it to the Rust. -/
structure Source where
  file : Nat
  tied : Bool
deriving DecidableEq, Repr

/-- The word of a result: a label of page 6, or that something held against a text which nothing ties to the Rust. -/
inductive Word where | label (l : Judge.Label) | notTied
deriving DecidableEq, Repr

/-- What is printed: the word, and the files that are not tied. -/
structure Printed where
  word : Word
  against : List Nat
deriving DecidableEq, Repr

/-- What was found to hold has its label only if every file under it is tied. A counterexample keeps its word, and is red
as before. In each case the files that are not tied are named. -/
def printed (e : Judge.Ev) (under : List Source) : Printed :=
  let against := (under.filter fun s => !s.tied).map (·.file)
  ⟨match e, against with
    | .refuted _, _ => .label .refuted
    | e, [] => .label e.label
    | _, _ :: _ => .notTied, against⟩

/-- **A label says that everything was tied.** Where a result prints any label but "refuted", no file under the claim is
left without a tie. So neither "verified" nor "proved" stands over a text that only resembles the Rust. -/
theorem label_means_tied {e : Judge.Ev} {under : List Source} {l : Judge.Label} (h : (printed e under).word = .label l)
    (held : l ≠ .refuted) : ∀ s ∈ under, s.tied = true := by
  intro s hs
  cases ht : s.tied with
  | true => rfl
  | false =>
    have hm : s.file ∈ (under.filter fun s => !s.tied).map (·.file) :=
      List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, by simp [ht]⟩, rfl⟩
    cases hl : (under.filter fun s => !s.tied).map (·.file) with
    | nil => rw [hl] at hm; cases hm
    | cons a as =>
      cases e with
      | refuted w => simp only [printed, Word.label.injEq] at h; exact absurd h.symm held
      | held k b a => simp only [printed, hl] at h; cases h

/-- **And what is not tied is named**: the printed files are those without a tie, and no others. -/
theorem untied_is_named {e : Judge.Ev} {under : List Source} {f : Nat} :
    f ∈ (printed e under).against ↔ ∃ s ∈ under, s.tied = false ∧ s.file = f := by
  simp [printed, and_assoc]

/-- **Countermodel: the label of the evidence alone.** A verifier shows a claim for all inputs, and the statement is a
text that nothing ties to the Rust. The label is "verified", with the tie and without it. -/
theorem label_ignores_the_text : ∃ e : Judge.Ev, ∀ under : List Source, e.label = .verified ∧
    ((∃ s ∈ under, s.tied = false) → (printed e under).word = .notTied) := by
  refine ⟨.held .all Judge.Base.verifier (.of []), fun under => ⟨by decide, fun ⟨s, hs, ht⟩ => ?_⟩⟩
  cases hw : (printed (.held .all Judge.Base.verifier (.of [])) under).word with
  | notTied => rfl
  | label l =>
    by_cases hr : l = .refuted
    · subst hr
      simp only [printed] at hw
      split at hw <;> simp_all [Judge.Ev.label]
    · have := label_means_tied hw hr s hs; rw [ht] at this; cases this

/-- **Countermodel: one tie that holds is not enough.** A file has two ties. One passes and one fails. So a tie of this run
holds the file to the Rust, and "verified" stands. -/
theorem word_over_failed_tie : ∃ (e : Judge.Ev) (ties : List Bool), false ∈ ties ∧
    printed e [⟨0, ties.any id⟩] = ⟨.label .verified, []⟩ :=
  ⟨.held .all Judge.Base.verifier (.of []), [true, false], by decide, by decide⟩

/-! ## Cases in which the hypotheses hold, and ties that are rejected -/

/-- Two files: the first says what the Rust says, the second one more than the first. They differ in a file nobody generates. -/
theorem generated_in_order.case : case% generated_in_order with 1 < files.length ∧ ∃ k, t.file k ≠ t'.file k :=
  ⟨⟨[1, 2], id, fun d r before => if d = 1 then r else (before 1).getD 0 + 1, ⟨5, fun k => if k = 1 then 5 else if k = 2 then 6 else 0⟩,
      ⟨5, fun k => if k = 1 then 5 else if k = 2 then 6 else 9⟩, rfl, by decide, by decide, 1, by decide, by decide, 0, by decide⟩,
    ⟨[1], id, fun _ _ _ => 0, ⟨0, fun _ => 0⟩, ⟨0, fun _ => 1⟩, 1, by decide⟩⟩

/-- The tie that says whether the file has what the Rust says. -/
def says : Tree → Bool := fun t => t.rust == t.file 0

theorem d.case : case% d with (part t).rust ≠ t.rust :=
  ⟨⟨says, fun t => { t with rust := t.rust + 1 }, ⟨3, fun _ => 3⟩, ⟨by decide, by decide⟩, by decide⟩,
    ⟨fun _ => true, id, ⟨3, fun _ => 3⟩, by decide⟩⟩

theorem two_sided_tie.case : case% two_sided_tie with ∃ f, check { t with file := f } = false :=
  ⟨⟨says, ⟨3, fun _ => 3⟩, 4, by decide, by decide, fun _ => 4, by decide⟩, ⟨fun _ => true, ⟨3, fun _ => 3⟩, 4, by rintro ⟨_, _, _, h⟩; exact h rfl⟩⟩

theorem coordinated_tie.case : case% coordinated_tie with r ≠ r' ∧ f ≠ f' :=
  ⟨⟨Nat, Nat, tie id id, 1, 2, 1, 2, ⟨rfl, rfl, rfl, rfl⟩, by decide, by decide⟩,
    ⟨Nat, Nat, fun _ _ => true, 0, 0, 0, 0, fun h => h ⟨fun _ => true, fun _ => true, fun _ _ => rfl⟩⟩⟩

theorem parting_shows_reader.case : case% parting_shows_reader with tie reads says r' f = false ∧ tie reads says r f' = false :=
  ⟨⟨Nat, Nat, Nat, inferInstance, id, id, 1, 2, 1, 2, rfl, rfl, rfl⟩,
    ⟨Nat, Nat, Nat, inferInstance, fun _ => 0, fun _ => 1, 0, 0, 0, 0, fun h => h.1 rfl rfl⟩⟩

theorem label_means_tied.case : case% label_means_tied with under ≠ [] :=
  ⟨⟨.held .all Judge.Base.verifier (.of []), [⟨7, true⟩], .verified, by decide, by decide, _, List.mem_cons_self .., by decide⟩,
    ⟨.refuted 0, [⟨7, false⟩], .refuted, ⟨7, false⟩, by decide⟩⟩

/-- **Wrong**: ties that pass everything, and nothing. -/
def alwaysPasses {Rust File : Type} : Check Rust File := fun _ _ => true
def neverPasses {Rust File : Type} : Check Rust File := fun _ _ => false

/-- **The observations reject both**, whatever was parted. -/
theorem constant_ties_rejected {Rust File : Type} (r r' : Rust) (f f' : File) :
    ¬ Observed alwaysPasses r r' f f' ∧ ¬ Observed neverPasses r r' f f' :=
  ⟨fun h => (nomatch h.seesRust), fun h => (nomatch h.passes)⟩

end Spec3.Derive
