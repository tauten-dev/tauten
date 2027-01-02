import Shape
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

/-- Equal on every claim that either tool knows, apart from the differences that the change listed beforehand. -/
def AgreeBut (listed : Claim → Prop) (T T' : Tool Src Claim Ev) (s : Src) : Prop := ∀ c, ¬ listed c → T s c = T' s c

/-- **S, for each source and each claim by itself**: where the old tool was right about a claim and the two agree on it,
the new tool knows the claim and is right about it. Nothing else is needed of the old tool. -/
theorem s_repaired {truth : Src → Claim → Ev} {T T' : Tool Src Claim Ev} (sources : List Src) {listed : Src → Claim → Prop}
    (ha : ∀ s ∈ sources, AgreeBut (listed s) T T' s) :
    ∀ s ∈ sources, ∀ c, ¬ listed s c → T s c = some (truth s c) → T' s c = some (truth s c) :=
  fun s hs c hl h => ha s hs c hl ▸ h

/-- **A claim that only one of the two knows has to be listed**: it is a difference, and not a claim outside the
comparison. -/
theorem one_sided_is_listed {listed : Claim → Prop} {T T' : Tool Src Claim Ev} {s c} (ha : AgreeBut listed T T' s)
    (h : (T s c).isSome ≠ (T' s c).isSome) : listed c :=
  Classical.byContradiction fun hl => h (by rw [ha c hl])

/-- **Countermodel: what a listed difference gives.** Nothing: the old tool is right, the new one is wrong, and the
difference is listed. So each one is read by a person, and is an entry of the manifest. -/
theorem listed_gives_nothing : ∃ (truth : Unit → Unit → Bool) (T T' : Tool Unit Unit Bool) (listed : Unit → Prop),
    Correct truth T () ∧ AgreeBut listed T T' () ∧ ¬ Correct truth T' () :=
  ⟨fun _ _ => true, fun _ _ => some true, fun _ _ => some false, fun _ => True, fun _ _ h => by cases h; rfl,
    fun _ h => absurd trivial h, fun h => by cases h () false rfl⟩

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

/-! ## Cases in which the hypotheses hold, and tools that are rejected -/

/-- Knows every claim, and always says the same. -/
def always (answer : Bool) : Tool Unit Nat Bool := fun _ _ => some answer
/-- Knows claim 0 only, and says yes. -/
def knowsOne : Tool Unit Nat Bool := fun _ c => if c = 0 then some true else none
/-- **Wrong**: knows no claim. -/
def blind : Tool Unit Nat Bool := fun _ _ => none
abbrev yes : Unit → Nat → Bool := fun _ _ => true

theorem s_one_source.case : case% s_one_source with ∃ c, (T s c).isSome ∧ (T' s c).isSome :=
  ⟨⟨_, _, _, yes, always true, knowsOne, (), fun _ _ h => by cases h; rfl,
      fun c e e' h h' => by cases h; unfold knowsOne at h'; split at h' <;> cases h'; rfl, 0, rfl, rfl⟩,
    ⟨_, _, _, yes, always false, always false, (), fun h => nomatch h 0 false false rfl rfl⟩⟩

/-- The two differ on another claim, and that is listed. -/
theorem s_repaired.case : case% s_repaired with ∃ c, T s c ≠ T' s c :=
  ⟨⟨_, _, _, yes, always true, knowsOne, [()], fun _ c => c ≠ 0, fun _ _ c h => by
      obtain rfl : c = 0 := Classical.byContradiction h
      rfl, (), List.mem_cons_self .., 0, fun h => h rfl, rfl, 1, by decide⟩,
    ⟨_, _, _, yes, always true, blind, [], fun _ _ => False, (), 0, by decide⟩⟩

theorem one_sided_is_listed.case : case% one_sided_is_listed with ∃ c, ¬ listed c :=
  ⟨⟨_, _, _, fun c => c ≠ 0, always true, knowsOne, (), 1, fun c h => by
      obtain rfl : c = 0 := Classical.byContradiction h
      rfl, by decide, 0, fun h => h rfl⟩,
    ⟨_, _, _, fun _ => False, always true, blind, (), 0, id⟩⟩

theorem s_over_union.case : case% s_over_union with (∃ c, (T s c).isSome) ∧ ∃ c, T s c = none :=
  ⟨⟨_, _, _, yes, knowsOne, knowsOne, (), fun c e h => by unfold knowsOne at h; split at h <;> cases h; rfl, fun _ => rfl,
      ⟨0, rfl⟩, 1, rfl⟩,
    ⟨_, _, _, yes, always true, always false, (), fun h => nomatch h.1 0 false rfl⟩⟩

/-- It is right about other claims. -/
theorem agreement_keeps_errors.case : case% agreement_keeps_errors with ∃ c, T s c = some (truth s c) :=
  ⟨⟨_, _, _, fun _ c => c == 0, always true, always true, (), 1, true, fun _ => rfl, rfl, by decide, 0, rfl⟩,
    ⟨_, _, _, yes, always true, always true, (), 0, true, fun h => h fun _ _ h => by cases h; rfl⟩⟩

/-- **Being right rejects** a tool that says yes to everything, where a claim is false. **Agreement rejects** one that
knows nothing, unless every difference is listed. -/
theorem wrong_tools_rejected : ¬ Correct (fun _ c => c == 0) (always true) () ∧
    ¬ AgreeBut (fun _ => False) (always true) blind () :=
  ⟨fun h => (nomatch h 1 true rfl), fun h => (nomatch h 0 id)⟩

/-- **Control: being right accepts the tool that knows nothing.** So it is no goal by itself, and what is said of a new
tool says beside it that it still knows the claim. -/
theorem blind_tool_is_right (truth : Unit → Nat → Bool) : Correct truth blind () := fun _ _ h => nomatch h

end Spec3.Bootstrap
