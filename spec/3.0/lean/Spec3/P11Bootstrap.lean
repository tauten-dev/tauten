/-!
# Page 11, section 11.3: Theorem S

A tool is what it answers for a source and a claim; `none` means it does not know the claim. `truth` is
what the definitions prescribe.
-/
namespace Spec3.Bootstrap

variable {Src Claim Ev : Type}

abbrev Tool (Src Claim Ev : Type) := Src → Claim → Option Ev

/-- B3 as written: equal on every claim that is in both results. -/
def Agree (T T' : Tool Src Claim Ev) (s : Src) : Prop :=
  ∀ c e e', T s c = some e → T' s c = some e' → e = e'

def Correct (truth : Src → Claim → Ev) (T : Tool Src Claim Ev) (s : Src) : Prop :=
  ∀ c e, T s c = some e → e = truth s c

/-- correct on the claims both tools know -/
def CorrectOnCommon (truth : Src → Claim → Ev) (T T' : Tool Src Claim Ev) (s : Src) : Prop :=
  ∀ c e e', T s c = some e → T' s c = some e' → e' = truth s c

/-- The step of the proof that holds: on one source, correctness of the old tool **there** and agreement
there give correctness of the new one there. -/
theorem s_one_source {truth} {T T' : Tool Src Claim Ev} {s} (h : Correct truth T s) (ha : Agree T T' s) :
    CorrectOnCommon truth T T' s := fun c e e' he he' => by rw [← ha c e e' he he']; exact h c e he

/-- **Countermodel to S as written**: the old tool is right about the candidate (source 0) and both tools
make the same mistake about an adopter (source 1). All agreements hold. -/
theorem s_false_on_adopters : ∃ (truth : Nat → Unit → Bool) (T T' : Tool Nat Unit Bool),
    Correct truth T 0 ∧ (∀ s, Agree T T' s) ∧ CorrectOnCommon truth T T' 0 ∧ ¬ CorrectOnCommon truth T T' 1 :=
  ⟨fun s _ => s == 0, fun _ _ => some true, fun _ _ => some true,
    fun c e h => by cases h; rfl, fun s c e e' h h' => by cases h; cases h'; rfl,
    fun c e e' h h' => by cases h'; rfl, fun h => by have := h () true true rfl rfl; cases this⟩

/-- **S, repaired**: the old tool is right about the candidate and about each adopter. -/
theorem s_repaired {truth} {T T' : Tool Src Claim Ev} (sources : List Src)
    (h : ∀ s ∈ sources, Correct truth T s) (ha : ∀ s ∈ sources, Agree T T' s) :
    ∀ s ∈ sources, CorrectOnCommon truth T T' s := fun s hs => s_one_source (h s hs) (ha s hs)

/-- **Countermodel: B3 accepts a tool that went blind**: a new tool that knows no claim agrees with every
tool. "For every claim in both results" has to be "for every claim in either". -/
theorem blind_tool_agrees (T : Tool Src Claim Ev) (s) : Agree T (fun _ _ => none) s := by
  intro c e e' _ h; cases h

/-- Agreement over the union of the claims, which excludes it. -/
def AgreeAll (T T' : Tool Src Claim Ev) (s : Src) : Prop := ∀ c, T s c = T' s c

theorem s_over_union {truth} {T T' : Tool Src Claim Ev} {s} (h : Correct truth T s) (ha : AgreeAll T T' s) :
    Correct truth T' s ∧ ∀ c, (T s c).isSome → (T' s c).isSome :=
  ⟨fun c e he => h c e (by rw [ha c]; exact he), fun c hc => by rw [← ha c]; exact hc⟩

/-- Agreement also never shows that the line was right: if the old tool is wrong, so is the new one. -/
theorem agreement_keeps_errors {truth} {T T' : Tool Src Claim Ev} {s c e} (ha : AgreeAll T T' s)
    (he : T s c = some e) (hw : e ≠ truth s c) : ¬ Correct truth T' s :=
  fun h => hw (h c e (by rw [← ha c]; exact he))

end Spec3.Bootstrap
