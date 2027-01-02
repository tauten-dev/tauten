import Spec3.P00Cases
import Spec3.P05Durability
import Shape
/-!
# Page 5: cases in which the hypotheses of its theorems hold, and what its goals reject

`case% t covering E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Model
open Durability (startA calm disk publisher An)

/-- A world in which each request can be answered at once, and no answer is a failure. -/
def allWell {W Req Ans Ext : Type} (𝒲 : World W Req Ans Ext) (h : ∀ e, ∃ w w' a, 𝒲.sem w e w' (.inl a)) : Telling W Req Ans Ext :=
  { 𝒲 with failed := fun _ => False, succeeds := fun e => let ⟨w, w', a, h⟩ := h e; ⟨w, w', a, .now h, id⟩ }
abbrev stillWell : Telling Unit Unit Unit Unit := allWell still fun _ => ⟨(), (), (), rfl⟩

/-- A world whose requests may fail, in which others may change the bit, and the same one without the failures, in which they
only clear it. A power loss clears the bit, or does not. -/
def moody : Telling Bool Unit Bool Unit where
  init := fun w => w = true
  sem := fun w _ w' o => w' = w ∧ ∃ b, o = .inl b
  others := fun _ _ _ => True
  power := fun _ _ => True
  failed := (· = false)
  succeeds := fun _ => ⟨true, true, true, .now ⟨rfl, _, rfl⟩, by decide⟩
def cheerful : World Bool Unit Bool Unit :=
  { moody.toWorld with sem := fun w _ w' o => w' = w ∧ o = .inl true, others := fun _ w' _ => w' = false }
theorem cheerful_is_an_assumption : Assumes cheerful moody where
  init := fun _ h => h
  init_ne := ⟨true, rfl⟩
  others := fun _ _ _ _ => trivial
  sem := fun _ _ _ _ h => ⟨h.1, _, h.2⟩
  sem_keeps := by
    rintro w e w' o ⟨rfl, b, rfl⟩ h
    cases b
    · exact absurd rfl (h _ rfl)
    · exact ⟨rfl, rfl⟩
  answers := fun w _ => ⟨w, _, .now ⟨rfl, rfl⟩⟩
  power := fun _ _ => .rfl

/-- Each part of this assumption speaks of something, and it takes a failure away. -/
theorem cheerful_speaks {E : Prop} (h : E) :
    (∃ w, ∃ _ : cheerful.init w, True) ∧ (∃ w w' x, ∃ _ : cheerful.others w w' x, True) ∧
    (∃ w e w' o, ∃ _ : cheerful.sem w e w' o, True) ∧
    (∃ w e w' o, ∃ _ : moody.sem w e w' o, ∃ _ : ∀ a, o = .inl a → ¬ moody.failed a, True) ∧
    (∃ (_ : Bool) (_ : Unit), True) ∧ (∃ (_ _ : Bool), True) ∧ E :=
  ⟨⟨true, rfl, trivial⟩, ⟨true, false, none, rfl, trivial⟩, ⟨true, (), true, _, ⟨rfl, rfl⟩, trivial⟩,
    ⟨true, (), true, .inl true, ⟨rfl, _, rfl⟩, fun _ h => by cases h; exact nofun, trivial⟩, ⟨true, (), trivial⟩, ⟨true, true, trivial⟩, h⟩
theorem cheerful_is_narrower : ∃ w e w' o, moody.sem w e w' o ∧ ¬ cheerful.sem w e w' o :=
  ⟨true, (), true, .inl false, ⟨rfl, _, rfl⟩, fun h => nomatch h.2⟩

theorem ignoring_is_never_busy {S W Cmd Req Ans Ext : Type} (s0 : S) (𝒲 : World W Req Ans Ext) :
    Invariant whenRunning (ignoring s0 : Kernel S Cmd Req Ans Ext) 𝒲 fun c => ∀ e, c.p ≠ .busy e := by
  refine w2 (fun _ _ _ h => nomatch h) ?_
  rintro r c c' ih hs e h
  cases hs with
  | start => cases h
  | kernel _ _ hk => cases hk; cases h
  | perform => exact ih _ rfl
  | others => exact ih _ h
  | kill => cases h
  | power => cases h

/-- The kernel that does nothing, in that world. -/
abbrev mute : Kernel Unit Unit Unit Bool Unit := ignoring ()
/-- Busy, as it never is. -/
abbrev busy : Cfg Unit Bool Unit Unit Bool Unit := ⟨(), true, .busy (), []⟩
abbrev mute_is_never_busy : Invariant whenRunning mute moody.toWorld fun c => ∀ e, c.p ≠ .busy e := ignoring_is_never_busy () _
/-- Remembers the bit as it was at the start. -/
abbrev first : Fold Bool Bool Unit Unit Bool Unit := ⟨id, fun h _ _ => h⟩
theorem mute_is_never_busy_with_history : InvariantH whenRunning mute moody.toWorld first fun c _ => ∀ e, c.p ≠ .busy e :=
  fun c h hr => mute_is_never_busy c (history_is_not_read.1 ⟨h, hr⟩)

/-! Each sentence of W1 by itself, for the kernel that does nothing. -/

theorem w1.case2 : case% w1 at 2 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ ∃ c, ¬ Inv c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, _, mute_is_never_busy,
      ⟨_, .init rfl, trivial⟩, cheerful_speaks ⟨cheerful_is_narrower, busy, fun h => h _ rfl⟩⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, still, stillWell, fun _ => False, fun h => h ⟨(), (), .off none, []⟩ (.init trivial)⟩⟩
theorem w1.case3 : case% w1 at 3 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ ∃ c, ¬ Inv c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, _, mute_is_never_busy, _, .init rfl,
      ⟨_, .init rfl, trivial⟩, cheerful_speaks ⟨cheerful_is_narrower, busy, fun h => h _ rfl⟩⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, still, stillWell, fun _ => False, asking, id⟩⟩
theorem w1.case4 : case% w1 at 4 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ ∃ c h, ¬ Inv c h :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, _, first, _, mute_is_never_busy_with_history,
      ⟨_, _, .init rfl, trivial⟩, cheerful_speaks ⟨cheerful_is_narrower, busy, true, fun h => h _ rfl⟩⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, still, stillWell, Unit, ⟨id, fun h _ _ => h⟩, fun _ _ => False, fun h => h ⟨(), (), .off none, []⟩ () (.init trivial)⟩⟩
theorem w1.case5 : case% w1 at 5 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ ∃ c h, ¬ Inv c h :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, _, first, _, mute_is_never_busy_with_history,
      _, _, .init rfl, ⟨_, _, .init rfl, trivial⟩, cheerful_speaks ⟨cheerful_is_narrower, busy, true, fun h => h _ rfl⟩⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, still, stillWell, Unit, ⟨id, fun h _ _ => h⟩, fun _ _ => False, asking, (), id⟩⟩
theorem w1.case6 : case% w1 at 6 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ ∃ c, 0 < N c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, _, ignoring_kernel_rests.1,
      ⟨_, .init rfl, trivial⟩, cheerful_speaks ⟨cheerful_is_narrower, ⟨(), true, .idle [], [.start ()]⟩, by decide⟩⟩,
    ⟨_, _, _, _, _, _, whenRunning, reader, bit, allWell bit fun _ => ⟨true, true, true, rfl, rfl⟩, fun _ => 0, reader_has_no_rest _⟩⟩
theorem w1.case7 : case% w1 at 7 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ 0 < N c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, _, ignoring_kernel_rests.1,
      ⟨(), true, .idle [], [.start ()]⟩, .step (.init rfl) (.start _ _ _), ⟨_, .init rfl, trivial⟩, cheerful_speaks ⟨cheerful_is_narrower, by decide⟩⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, still, stillWell, fun _ => 0, asking, asking_is_not_quiescent⟩⟩
theorem w1.case8 : case% w1 at 8 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ ∃ c, 0 < N c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, _, _, ignoring_kernel_rests.2,
      ⟨⟨(), true, .off none, []⟩, .init rfl, .start (), trivial, trivial⟩, cheerful_speaks ⟨cheerful_is_narrower, ⟨(), true, .off none, []⟩, by decide⟩⟩,
    ⟨_, _, _, _, _, _, whenRunning, ignoring (), still, stillWell, endsOnEvent, fun _ => 1, ignoring_misses_a_goal _⟩⟩
theorem w1.case9 : case% w1 at 9 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ ∃ x, i = .start x :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, _, _, ignoring_kernel_rests.2,
      ⟨(), true, .off none, []⟩, .init rfl, .start (), trivial,
      ⟨⟨(), true, .off none, []⟩, .init rfl, .start (), trivial, trivial⟩, cheerful_speaks ⟨cheerful_is_narrower, _, rfl⟩⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, still, stillWell, fun _ _ _ => False, fun _ => 0, asking, .ext (), fun h => h.2⟩⟩

theorem assumption_is_not_empty.case2 : case% assumption_is_not_empty at 2 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ c.w ≠ c'.w :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, ⟨(), true, .off none, []⟩, _,
      .power (w' := false) _ _ _ trivial, cheerful_speaks ⟨cheerful_is_narrower, by decide⟩⟩,
    ⟨_, _, _, _, _, _, whenRunning, waiter, frozen, stillWell, asking, asking, fun h => nomatch h⟩⟩
theorem assumption_is_not_empty.case : case% assumption_is_not_empty fully covering ∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o := by
  refine ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, cheerful_speaks cheerful_is_narrower⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, withoutStart still, stillWell, ?_⟩⟩
  rintro ⟨⟨c, h⟩, _⟩
  induction h with
  | init h => exact h
  | step _ _ ih => exact ih
theorem assumption_keeps_answers.case : case% assumption_keeps_answers fully covering ∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o :=
  ⟨⟨_, _, _, _, cheerful, moody, cheerful_is_an_assumption, cheerful_speaks cheerful_is_narrower⟩,
    ⟨_, _, _, _, withoutAnswers still, stillWell, fun h => let ⟨_, _, _, h, _⟩ := h.2 (); withoutAnswers_has_none h⟩⟩
theorem assumption_keeps_answers.case2 : case% assumption_keeps_answers at 2 fully covering (∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o) ∧ ∃ a, 𝒯.failed a :=
  ⟨⟨_, _, _, _, cheerful, moody, cheerful_is_an_assumption, true, (), true, true, .now ⟨rfl, _, rfl⟩, nofun, cheerful_speaks ⟨cheerful_is_narrower, false, rfl⟩⟩,
    ⟨_, _, _, _, withoutAnswers still, stillWell, (), (), (), (), withoutAnswers_has_none⟩⟩

/-- A world that starts with its bit set, and in which nobody changes it. -/
def steady : World Bool Unit Unit Unit where
  init := fun w => w = true
  sem := fun w _ w' o => w' = w ∧ o = .inl ()
  others := fun w w' _ => w' = w
  power := fun w w' => w' = w

theorem steady_step {listen r} {c c' : Cfg Unit Bool Unit Unit Unit Unit} (h : Step listen once steady r c c') : c'.w = c.w := by
  cases h with
  | start => rfl
  | @kernel s i s' r _ w q h => cases r <;> rfl
  | @perform _ _ _ o _ _ h => cases o <;> exact h.1
  | others _ _ _ h => exact h
  | kill => rfl
  | power _ _ _ h => exact h

/-- Somebody else may clear the bit, or nobody. -/
theorem w1_converse_false.case : case% w1_converse_false covering c.q ≠ [] ∧ ∃ c, ¬ Inv c := by
  have h : Narrows steady { steady with others := fun _ _ _ => True } ∧ Invariant asWritten once steady (fun c => c.w = true) ∧
      ¬ Invariant asWritten once { steady with others := fun _ _ _ => True } (fun c => c.w = true) :=
    ⟨⟨fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ => trivial, fun _ _ h => h⟩,
      w2 (fun _ h => h) (fun _ _ _ hi hs => (steady_step hs).trans hi),
      fun h => nomatch h _ (.step (.init rfl) (.others (w' := false) (x := none) _ _ _ trivial))⟩
  exact ⟨⟨_, ⟨_, _, h⟩, _, ⟨_, h⟩, _, h, _, .step (.init rfl) (.start _ _ ()), by decide, ⟨(), false, .off none, []⟩, by decide⟩,
    ⟨steady, steady, fun _ => False, ⟨(), true, .off none, []⟩, id⟩⟩

/-! What "narrower" says there, each part where something is narrowed. -/
theorem steady_is_narrower : Narrows steady (⟨fun _ => True, fun _ _ _ _ => True, fun _ _ _ => True, fun _ _ => True⟩ : World Bool Unit Unit Unit) ∧
    Invariant asWritten once steady (fun c => c.w = true) ∧
    ¬ Invariant asWritten once (⟨fun _ => True, fun _ _ _ _ => True, fun _ _ _ => True, fun _ _ => True⟩ : World Bool Unit Unit Unit) (fun c => c.w = true) :=
  ⟨⟨fun _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩,
    w2 (fun _ h => h) (fun _ _ _ hi hs => (steady_step hs).trans hi), fun h => nomatch h ⟨(), false, .off none, []⟩ (.init trivial)⟩
theorem w1.case : case% w1 fully covering ∃ w e w' o, 𝒯.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o :=
  ⟨⟨_, _, _, _, _, _, whenRunning, mute, cheerful, moody, cheerful_is_an_assumption, cheerful_speaks cheerful_is_narrower⟩,
    ⟨_, _, _, _, _, _, asWritten, once, _, allWell steady fun _ => ⟨true, true, (), rfl, rfl⟩, fun hc => steady_is_narrower.2.2 (hc.1 _ steady_is_narrower.2.1)⟩⟩
/-- Without a start, an answer, a move of others, or a power loss. -/
abbrev nowhere : World Bool Unit Unit Unit := ⟨fun _ => False, fun _ _ _ _ => False, fun _ _ _ => False, fun _ _ => False⟩
theorem w1_converse_false.case2 : case% w1_converse_false at 2 fully covering ∃ w, 𝒲.init w ∧ ¬ 𝒲'.init w :=
  ⟨⟨_, ⟨_, _, steady_is_narrower⟩, _, ⟨_, steady_is_narrower⟩, _, steady_is_narrower, true, rfl, false, trivial, nofun⟩, ⟨steady, nowhere, fun _ => True, true, id⟩⟩
theorem w1_converse_false.case3 : case% w1_converse_false at 3 fully covering w' = w ∧ ∃ w', 𝒲.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o :=
  ⟨⟨_, ⟨_, _, steady_is_narrower⟩, _, ⟨_, steady_is_narrower⟩, _, steady_is_narrower, true, (), _, _, ⟨rfl, rfl⟩, rfl, false, trivial, fun h => nomatch h.1⟩,
    ⟨steady, nowhere, fun _ => True, true, (), true, .inl (), id⟩⟩
theorem w1_converse_false.case4 : case% w1_converse_false at 4 fully covering ∃ w', 𝒲.others w w' x ∧ ¬ 𝒲'.others w w' x :=
  ⟨⟨_, ⟨_, _, steady_is_narrower⟩, _, ⟨_, steady_is_narrower⟩, _, steady_is_narrower, true, true, none, rfl, false, trivial, nofun⟩,
    ⟨steady, nowhere, fun _ => True, true, true, none, id⟩⟩
theorem w1_converse_false.case5 : case% w1_converse_false at 5 fully covering ∃ w', 𝒲.power w w' ∧ ¬ 𝒲'.power w w' :=
  ⟨⟨_, ⟨_, _, steady_is_narrower⟩, _, ⟨_, steady_is_narrower⟩, _, steady_is_narrower, true, true, rfl, false, trivial, nofun⟩,
    ⟨steady, nowhere, fun _ => True, true, true, id⟩⟩

/-- A power loss that changes nothing. -/
theorem steady_power : Step whenRunning once steady .power ⟨(), true, .off none, []⟩ ⟨(), true, .off none, []⟩ := .power _ _ _ rfl

theorem w2.case : case% w2 covering (∃ w, 𝒲.init w) ∧ ∃ c, ¬ Inv c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, once, steady, fun c => c.w = true, fun _ h => h,
      fun _ _ _ hi hs => (steady_step hs).trans hi, ⟨true, rfl, trivial⟩, ⟨_, _, _, rfl, steady_power, trivial⟩,
      ⟨true, rfl⟩, ⟨(), false, .off none, []⟩, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, steady, fun _ => False, fun h => h _ (.init rfl)⟩⟩
theorem w2.case2 : case% w2 at 2 covering c.q ≠ [] ∧ ∃ c, ¬ Inv c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, once, steady, fun c => c.w = true, fun _ h => h,
      fun _ _ _ hi hs => (steady_step hs).trans hi, _, .step (.init rfl) (.start _ _ ()), ⟨true, rfl, trivial⟩,
      ⟨_, _, _, rfl, steady_power, trivial⟩, by decide, ⟨(), false, .off none, []⟩, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, steady, fun _ => False, ⟨(), true, .off none, []⟩, id⟩⟩

/-- Remembers the bit as it was at the start. -/
def atStart : Fold Bool Bool Unit Unit Unit Unit := ⟨id, fun h _ _ => h⟩

theorem steady_remembers : ∀ r c h c' h', c.w = h → StepH whenRunning once steady atStart r (c, h) (c', h') → c'.w = h' := by
  intro r c h c' h' hi hs
  cases hs with
  | kernel w q _ hk => exact (steady_step (listen := whenRunning) (.kernel w q hk)).trans hi
  | keep _ _ hs => exact (steady_step hs).trans hi

theorem w2_history.case : case% w2_history covering (∃ w, 𝒲.init w) ∧ ∃ c h, ¬ Inv c h :=
  ⟨⟨_, _, _, _, _, _, whenRunning, once, steady, _, atStart, fun c h => c.w = h, fun _ _ => rfl, steady_remembers,
      ⟨true, rfl, trivial⟩, ⟨_, _, true, _, true, rfl, .keep _ (by decide) steady_power, trivial⟩,
      ⟨true, rfl⟩, ⟨(), false, .off none, []⟩, true, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, steady, _, atStart, fun _ _ => False, fun h => h _ _ (.init rfl)⟩⟩
theorem w2_history.case2 : case% w2_history at 2 covering c.q ≠ [] ∧ ∃ c h, ¬ Inv c h :=
  ⟨⟨_, _, _, _, _, _, whenRunning, once, steady, _, atStart, fun c h => c.w = h, fun _ _ => rfl, steady_remembers,
      _, _, .step (.init rfl) (.keep _ (by decide) (.start _ _ ())),
      ⟨true, rfl, trivial⟩, ⟨_, _, true, _, true, rfl, .keep _ (by decide) steady_power, trivial⟩,
      by decide, ⟨(), false, .off none, []⟩, true, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, steady, _, atStart, fun _ _ => False, ⟨(), true, .off none, []⟩, true, id⟩⟩

theorem w3.case : case% w3 covering ∃ e, c.p = .busy e := by
  refine ⟨⟨_, _, _, _, _, _, once, still, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨(), _, rfl⟩, ⟨(), (), .busy (), []⟩, id, ?_,
      ⟨(), .start (), trivial⟩, ⟨(), (), trivial⟩, (), rfl⟩,
    ⟨_, _, _, _, _, _, once, deadWorld, ⟨(), (), .busy (), []⟩, ?_⟩⟩
  · rintro ⟨⟨_, h⟩, _⟩; cases h
  · rintro ⟨_, h⟩; obtain ⟨_, _, h, _⟩ := quiet_busy.1 h; exact h

/-- The smaller world forgets a bit that changes, and keeps the one that does not. -/
theorem abstract_world.case : case% abstract_world fully covering (∃ w w', w ≠ w' ∧ β w = β w') ∧ (∃ w, 𝒲.init w) ∧ ∃ c, ¬ Inv c := by
  refine ⟨⟨Unit, Bool × Bool, Unit, Unit, Unit, Unit, whenRunning, once,
      ⟨fun w => w.1 = true, fun w _ w' o => w'.1 = w.1 ∧ o = .inl (), fun w w' _ => w'.1 = w.1, fun w w' => w'.1 = w.1⟩,
      Bool, Prod.fst, steady, ⟨fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩,
      fun c => c.w = true, fun c => c.w.1 = true,
      w2 (fun _ h => h) (fun _ _ _ hi hs => (steady_step hs).trans hi), fun _ _ _ _ h => h,
      ⟨⟨(), true, .off none, []⟩, .init rfl, trivial⟩, ⟨(), (true, true), .off none, [], rfl, trivial⟩, ⟨(true, true), rfl, trivial⟩, ⟨(true, true), (), (true, true), _, ⟨rfl, rfl⟩, trivial⟩, ⟨(true, true), (true, false), none, rfl, trivial⟩, ⟨(true, true), (true, false), rfl, trivial⟩, ⟨(true, true), (true, false), by decide, rfl⟩, ⟨(true, true), rfl⟩, ⟨(), (false, false), .off none, []⟩, by decide⟩, ?_⟩
  obtain ⟨𝒲, 𝒜, β, _, _, h⟩ := abstract_world_needs_reading
  exact ⟨_, _, _, _, _, _, asWritten, once, 𝒲, Bool, β, 𝒜, fun _ => True, _, h⟩
theorem abstract_world.case2 : case% abstract_world at 2 fully covering (∃ w, w ≠ c.w ∧ β w = β c.w) ∧ ∃ c, ¬ Inv c :=
  ⟨⟨Unit, Bool × Bool, Unit, Unit, Unit, Unit, whenRunning, once,
      ⟨fun w => w.1 = true, fun w _ w' o => w'.1 = w.1 ∧ o = .inl (), fun w w' _ => w'.1 = w.1, fun w w' => w'.1 = w.1⟩,
      Bool, Prod.fst, steady, ⟨fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩,
      fun c => c.w = true, fun c => c.w.1 = true,
      w2 (fun _ h => h) (fun _ _ _ hi hs => (steady_step hs).trans hi), fun _ _ _ _ h => h,
      ⟨(), (true, true), .off none, []⟩, .init rfl,
      ⟨⟨(), true, .off none, []⟩, .init rfl, trivial⟩, ⟨(), (true, true), .off none, [], rfl, trivial⟩,
      ⟨(true, true), rfl, trivial⟩, ⟨(true, true), (), (true, true), _, ⟨rfl, rfl⟩, trivial⟩, ⟨(true, true), (true, false), none, rfl, trivial⟩, ⟨(true, true), (true, false), rfl, trivial⟩, 
      ⟨(true, false), by decide, rfl⟩, ⟨(), (false, false), .off none, []⟩, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, steady, Bool, id, steady, fun _ => False, fun _ => False, ⟨(), true, .off none, []⟩, id⟩⟩

/-! ## What is begun and carried, with something left to carry -/

/-- Takes on its command, and ends with it after two ticks. The state is the number of ticks it still needs. -/
def twoTicks : Kernel Nat Unit Unit Unit Unit where
  s0 := 0
  step := fun s i => some <| match i with
    | .start _ => (2, .wait [()])
    | .ext _ => if s ≤ 1 then (0, .exit 0) else (s - 1, .wait [()])
    | .answer _ => (s, .exit 1)

/-- Is the command still owed? -/
def untilSuccess : Fold Unit Bool Unit Unit Unit Unit where
  first := fun _ => false
  told := fun h i r => match r, i with
    | .exit 0, _ => false
    | _, .start _ => true
    | _, _ => h

abbrev Still (h : Bool) (_ : Unit) : Prop := h = true

theorem twoTicks_asks {c} (hc : Reach whenRunning twoTicks still c) (hw : Waiting c) : Awaits c () := by
  have inv : Invariant whenRunning twoTicks still fun c => ∀ asks, c.p = .idle asks → c.q = [] → asks = [()] := by
    refine w2 (fun _ _ _ h => nomatch h) ?_
    rintro r ⟨s, w, p, q⟩ c' ih hs asks hp hq
    cases hs with
    | start => cases hq
    | kernel _ q hk =>
      simp only [twoTicks, Option.some.injEq] at hk
      split at hk <;> (try split at hk) <;> cases hk <;> simp [after] at hp ⊢ <;> exact hp.symm
    | @perform _ _ _ o _ _ _ => cases o <;> cases hq <;> cases hp
    | @others _ _ x _ _ _ _ =>
      refine ih asks hp ?_
      simp only at hp; subst hp
      cases x with
      | none => exact hq
      | some x => simp [enqueue, whenRunning] at hq
    | kill => cases hp
    | power => cases hp
  obtain ⟨⟨asks, hp⟩, hq⟩ := hw
  exact ⟨asks, hp, by simp [inv c hc asks hp hq]⟩

theorem twoTicks_round {c h x c' h'} (hr : Round twoTicks still untilSuccess x (c, h) (c', h')) (ho : Still h' ()) :
    Waiting c' ∧ c'.s < c.s := by
  obtain ⟨s, w, p, q⟩ := c
  obtain ⟨⟨⟨l, hp⟩, hq⟩, hd, hz⟩ := hr
  simp only at hp hq; subst hp hq
  by_cases hs : s ≤ 1
  · have := runH_rest (runH_idle (s' := 0) (r := .exit 0) (by simp [twoTicks, hs]) hd hz) (.inl trivial)
    cases this
    simp [Still, untilSuccess] at ho
  · have := runH_rest (runH_idle (s' := s - 1) (r := .wait [()]) (by simp [twoTicks, hs]) hd hz) (.inr waiting_idle)
    cases this
    exact ⟨waiting_idle, by show s - 1 < s; omega⟩

theorem twoTicks_is_carried : Carried whenRunning twoTicks still untilSuccess Still (fun _ => False) (fun _ _ _ => True)
    (fun c _ _ => c.s) where
  held := fun _ _ _ _ _ _ => ⟨(), trivial, id⟩
  nearer := fun _ _ _ _ _ _ _ _ _ hd _ ho => twoTicks_round hd ho
  kept := fun _ _ _ _ _ _ _ _ hd _ ho => ⟨(twoTicks_round hd ho).1, Nat.le_of_lt (twoTicks_round hd ho).2⟩
  ends := fun _ _ _ _ _ _ _ _ _ _ h => by simp [Still, untilSuccess] at h
  awaited := fun c h hr hw _ _ _ _ => twoTicks_asks (history_is_not_read.1 ⟨h, hr⟩) hw

/-- The three configurations in which it rests, one after the other. -/
def atRest : Nat → Cfg Nat Unit Unit Unit Unit Unit × Bool
  | 0 => (⟨2, (), .idle [()], []⟩, true)
  | 1 => (⟨1, (), .idle [()], []⟩, true)
  | _ => (⟨0, (), .off (some 0), []⟩, false)

theorem atRest_round : ∀ n, Still (atRest n).2 () → Round twoTicks still untilSuccess () (atRest n) (atRest (n + 1))
  | 0, _ => ⟨waiting_idle, .step (.inl rfl) (.kernel (s' := 1) (r := .wait [()]) _ _ _ rfl) (.refl _), .inr waiting_idle⟩
  | 1, _ => ⟨waiting_idle, .step (.inl rfl) (.kernel (s' := 0) (r := .exit 0) _ _ _ rfl) (.refl _), .inl trivial⟩
  | _ + 2, h => nomatch h

theorem atRest_reached : ∀ n, ReachH whenRunning twoTicks still untilSuccess (atRest n) := by
  have r0 : ReachH whenRunning twoTicks still untilSuccess (⟨0, (), .off none, []⟩, false) := .init trivial
  have r1 := ReachH.step r0 (.keep _ (by decide) (.start _ _ ()))
  have r2 := ReachH.step r1 (.kernel (s' := 2) (r := .wait [()]) _ _ _ rfl)
  have r3 := ReachH.step r2 (.keep _ (by decide) (.others (w' := ()) (x := some ()) _ _ _ trivial))
  have r4 := ReachH.step r3 (.kernel (s' := 1) (r := .wait [()]) _ _ _ rfl)
  have r5 := ReachH.step r4 (.keep _ (by decide) (.others (w' := ()) (x := some ()) _ _ _ trivial))
  have r6 := ReachH.step r5 (.kernel (s' := 0) (r := .exit 0) _ _ _ rfl)
  exact fun | 0 => r2 | 1 => r4 | _ + 2 => r6

/-- At its first wait the command is owed, and the event for it is one that the wait asks for. -/
theorem twoTicks_speaks : ∃ c h, ∃ _ : ReachH whenRunning twoTicks still untilSuccess (c, h), ∃ _ : Waiting c, ∃ (g _ : Unit),
    ∃ _ : Still h g, ∃ _ : True, True :=
  ⟨_, _, atRest_reached 0, waiting_idle, (), (), rfl, trivial, trivial⟩

/-- One of the two ticks has come, and the command is still owed. -/
theorem carried_is_finished.case : case% carried_is_finished fully covering 0 < n :=
  ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, twoTicks_is_carried, (), 1, atRest 0, atRest 1,
      .expected (.nil rfl) (atRest_reached 0) trivial id (atRest_round 0 rfl) rfl, twoTicks_speaks, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, twoTicks, still, _, _, untilSuccess, Still, fun _ => False, fun _ _ _ => True, fun _ _ _ => 0,
      (), 1, atRest 0, atRest 1, by decide⟩⟩

/-- It is owed at first. Where it is owed for ever the conclusion fails. -/
theorem carried_finishes.case : case% carried_finishes fully covering Owes (p 0).2 g :=
  ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, twoTicks_is_carried, (), atRest, fun _ => (), atRest_reached,
      fun n h => ⟨id, atRest_round n h⟩,
      fun n => ⟨n, Nat.le_refl _, fun h => ⟨match n, h with | 0, _ => ⟨_, rfl, by simp⟩ | 1, _ => ⟨_, rfl, by simp⟩, trivial⟩⟩,
      ⟨0, rfl, trivial⟩, ⟨0, 0, ⟨Nat.le_refl _, fun _ => ⟨⟨_, rfl, by simp⟩, trivial⟩⟩, rfl, trivial⟩, twoTicks_speaks, rfl⟩,
    ⟨_, _, _, _, _, _, whenRunning, twoTicks, still, _, _, untilSuccess, Still, fun _ => False, fun _ _ _ => True, fun _ _ _ => 0,
      (), fun _ => atRest 0, fun _ => (), fun ⟨_, h⟩ => h rfl⟩⟩

/-- It was started and waits, with its obligation open. -/
theorem handing_back_rejected.case : case% handing_back_rejected covering h = true ∧ ¬ c.p.Off := by
  have r1 : ReachH whenRunning handsBack clock opened (⟨false, (), .idle [], [.start ()]⟩, false) :=
    .step (.init (w := ()) trivial) (.keep _ (by decide) (.start _ _ ()))
  have r2 := ReachH.step r1 (.kernel (r := .do ()) _ _ _ rfl)
  have r3 := ReachH.step r2 (.keep _ (by decide) (.perform (w' := ()) (o := .inl ()) _ _ rfl))
  have r4 := ReachH.step r3 (.kernel (r := .wait [.quit, .tick]) _ _ _ rfl)
  exact ⟨⟨_, _, r4, waiting_idle, rfl, id⟩, ⟨⟨false, (), .off none, []⟩, true, by decide⟩⟩
theorem handing_back_rejected.case2 : case% handing_back_rejected at 2 covering c.q ≠ [] := by
  obtain ⟨_, ⟨N, h⟩, _⟩ := handing_back_rejected
  exact ⟨⟨N, h, _, .step (.init (w := ()) trivial) (.start _ _ ()), by decide⟩,
    ⟨fun _ => 0, ⟨true, (), .busy (), []⟩, by rintro (h | ⟨⟨_, h⟩, _⟩) <;> cases h⟩⟩

/-- **The claims about waiting reject** the kernel that reads everything and does nothing, in every world and for every goal. -/
theorem ignoring_is_no_waiting_kernel {S W Cmd Req Ans Ext : Type} (listen : Pend Req Ext → Bool) (s0 : S) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Inp Cmd Ans Ext → Cfg S W Cmd Req Ans Ext → Prop) (N user tick quit) :
    ¬ WaitingClaims listen (ignoring s0) 𝒲 Goal N user tick quit :=
  fun h => let ⟨_, _, hn⟩ := h.start_not_free; ignoring_kernel_rejected hn h.goals

/-! ## The kernel that gives up, at the wait where it gives up -/

theorem gave_up (retry also) : Reach whenRunning (patient retry also) shared ⟨.gaveUp, (true, false), .idle (.quit :: also), []⟩ :=
  history_is_not_read.1 ⟨_, gives_up_reached retry also⟩
theorem giving_up_meets_the_other_claims.case : case% giving_up_meets_the_other_claims fully covering c.s = .gaveUp :=
  ⟨⟨_, gave_up false [], waiting_idle, rfl⟩, ⟨⟨.gaveUp, (true, false), .off none, []⟩, fun ⟨⟨_, h, _⟩, _⟩ => nomatch h⟩⟩
theorem giving_up_meets_the_other_claims.case2 : case% giving_up_meets_the_other_claims at 2 fully covering c.s = .gaveUp :=
  ⟨⟨_, gave_up false [], waiting_idle, rfl⟩, ⟨⟨.gaveUp, (true, false), .off none, []⟩, fun ⟨_, ⟨_, h, _⟩, _⟩ => nomatch h⟩⟩
theorem giving_up_meets_the_other_claims.case3 : case% giving_up_meets_the_other_claims at 3 fully covering c.s = .gaveUp :=
  ⟨⟨_, [.quit], gave_up false [], waiting_idle, rfl, .quit, by simp, rfl⟩,
    ⟨⟨.gaveUp, (true, false), .off none, []⟩, [.quit], .key, fun h => h rfl⟩⟩
/-- It waits for the tick with its command owed. -/
theorem trying_again_is_carried.case : case% trying_again_is_carried fully covering c.s = .gaveUp :=
  ⟨⟨_, _, gives_up_reached true [.tick], waiting_idle, (), .tick, by simp [Unfinished], ⟨rfl, rfl⟩, rfl⟩,
    ⟨⟨.gaveUp, (true, false), .off none, []⟩, .free, (), .tick, fun ⟨_, h, _⟩ => nomatch h⟩⟩

end Spec3.Model

namespace Spec3.Durability
open Model

theorem startA_fresh : Fresh 1 startA := by constructor <;> simp [startA]

/-- A new value over an old one. The old file reused is no fresh one. -/
theorem publish_meets_one_call.case : case% publish_meets_one_call with some bs ∉ st.after ∧ st.after ≠ [] :=
  ⟨⟨1, [11], startA, startA_fresh, by decide, by decide⟩, ⟨0, [11], startA, fun h => absurd (h.2.1 1 (by decide)) (by decide)⟩⟩

theorem publish_keeps_history.case : case% publish_keeps_history with 0 < n ∧ r ∉ st.after :=
  ⟨⟨startA, 1, [11], startA_fresh, 3, by decide, some [11], by decide, by decide, by decide⟩,
    ⟨startA, 1, [11], 3, some [12], by decide⟩⟩

theorem publish_acknowledged.case : case% publish_acknowledged with r ∉ st.after :=
  ⟨⟨startA, 1, [11], startA_fresh, some [11], by decide, by decide⟩, ⟨startA, 1, [11], none, by decide⟩⟩

theorem calm_is_an_assumption.case : case% calm_is_an_assumption with ∃ st, ¬ start st :=
  ⟨⟨(· = startA), ⟨_, rfl⟩, startRenamed, by simp [startA, startRenamed]⟩, ⟨fun _ => False, fun h => h.init_ne.elim fun _ h => h⟩⟩

/-- A publisher that does all the work, and says "done" one request too late to be seen. -/
theorem late_publishers_rejected.case : case% late_publishers_rejected with OneCallIfDone p st bs :=
  ⟨⟨⟨publish 1 [11], 5⟩, startA, [11], by decide, by decide, fun _ h hn => absurd (Nat.le_trans h hn) (by decide)⟩,
    ⟨⟨publish 1 [11], 4⟩, startA, [11], fun h => h (publish_meets_one_call startA_fresh)⟩⟩

/-- No file can be made: every inode has data. -/
def full : St := ⟨⟨none, none, fun _ => [10]⟩, []⟩

/-- The directory holds another value at first. Without room for one more file the publication fails. -/
theorem publication_goal.case : case% publication_goal with some bs ∉ c.w.after := by
  refine ⟨⟨(· = startA), ⟨.idle, startA, .off none, []⟩, startA_has_room, [11], by decide⟩,
    ⟨(· = full), ⟨.idle, full, .off none, []⟩, [11], fun h => ?_⟩⟩
  have h1 : EndsIn publisher (calm (· = full)) (fun c => c.p = .off (some 1)) 3 ⟨.idle, full, .idle [], [.start [11]]⟩ := by
    have no : ∀ st' o, ¬ effect full (.writeNew [11]) st' o := by
      rintro st' o (⟨h, _⟩ | ⟨_, i, h, _⟩)
      · exact h rfl
      · exact absurd h.empty (by simp [full])
    refine .inr ⟨quiet_kernel rfl, fun c hc => ?_⟩
    obtain rfl := quiet_idle_eq rfl hc
    refine .inr ⟨quiet_perform (.inr ⟨rfl, rfl, no⟩), fun c hc => ?_⟩
    obtain ⟨_, _, hs, rfl⟩ := quiet_busy.1 hc
    rcases hs with hs | ⟨rfl, rfl, _⟩
    · exact absurd hs (no _ _)
    refine .inr ⟨quiet_kernel rfl, fun c hc => ?_⟩
    obtain rfl := quiet_idle_eq rfl hc
    rfl
  obtain ⟨c, h1, h2⟩ := endsIn_both (fun _ h => .inl (by rw [h]; trivial)) (fun _ h => h.quiescent) _ _ _ h1 h
  have := h1.symm.trans h2.1
  cases this

/-! ## Pending changes, and what is left of them -/

/-- Two changes of object 1, and then one of object 0. The first two are kept. -/
def two : Nat → Bool := fun i => decide (i < 2)
def part : Nat → List Nat := fun c => [c % 2]
theorem shared : Shares part [1, 3, 2] 0 1 := ⟨by decide, 1, 3, 1, rfl, rfl, by decide, by decide⟩
theorem depends_lt {P : List Nat} {j i} (h : Depends part P j i) : j < i := by
  induction h with
  | one h => exact h.1
  | chain _ h ih => exact Nat.lt_trans ih h.1
theorem two_closed : DownClosed part [1, 3, 2] two := fun _ _ h hi => by
  have := depends_lt h
  simp only [two, decide_eq_true_eq] at *; omega

theorem downClosed_iff_perObject.case : case% downClosed_iff_perObject covering ∃ k, keep k = false :=
  ⟨⟨_, _, inferInstance, part, _, two, 0, 1, .one shared, rfl, 2, rfl⟩,
    ⟨Nat, _, inferInstance, part, [], fun _ => false, 0, 1, by decide⟩⟩
theorem downClosed_iff_perObject.case2 : case% downClosed_iff_perObject at 2 covering ∃ k, keep k = true :=
  ⟨⟨_, _, inferInstance, part, _, fun i => i == 2, 0, 1, shared, rfl, 2, rfl⟩,
    ⟨Nat, _, inferInstance, part, [], fun _ => true, 0, 1, by decide⟩⟩
theorem power_rule.case : case% power_rule covering K ≠ [] ∧ K ≠ P :=
  ⟨⟨_, _, inferInstance, part, _, _, two, ⟨two_closed, rfl⟩, 0, 1, .one shared, rfl, by decide, by decide⟩,
    ⟨Nat, _, inferInstance, part, [], [], fun _ => false, 0, 1, by decide⟩⟩
/-- The entry of the second directory was not synced, and was kept all the same. -/
theorem path_needs_every_parent.case : case% path_needs_every_parent covering synced i = false ∧ ∃ j, synced j = true :=
  ⟨⟨2, fun i => i == 0, [1], by decide, 1, by decide, rfl, 0, rfl⟩, ⟨2, fun _ => false, [], 1, by decide⟩⟩
theorem path_needs_every_parent.case2 : case% path_needs_every_parent at 2 covering 0 < i :=
  ⟨⟨2, fun _ => true, 1, by decide, by decide⟩, ⟨2, fun _ => false, 1, by decide⟩⟩

theorem publication_table.case : case% publication_table covering r ≠ none := ⟨⟨some [10], by decide, by decide⟩, none, by decide⟩
theorem publication_table.case2 : case% publication_table at 2 covering r ≠ none := ⟨⟨some [10], by decide, by decide⟩, none, by decide⟩
theorem publication_table.case3 : case% publication_table at 3 covering r ≠ some [10] := ⟨⟨some [11, 12], by decide, by decide⟩, none, by decide⟩
theorem publication_table.case4 : case% publication_table at 4 covering r ≠ some [10] := ⟨⟨some [11, 12], by decide, by decide⟩, none, by decide⟩
theorem reused_name_breaks.case : case% reused_name_breaks covering r ≠ some [10] := ⟨⟨none, by decide, by decide⟩, some [], by decide⟩

/-- A publication was asked for, and the kernel has not read the command yet. -/
theorem history_invariant.case : case% history_invariant covering c.q ≠ [] ∧ ∃ h, ¬ Promise c.w h :=
  ⟨⟨(· = startA), _, _, .step (.init rfl) (.keep _ (by decide) (.start _ _ [11])), by decide, ⟨[], [], none⟩, fun h => nomatch h.seen⟩,
    ⟨(· = startA), ⟨.idle, startA, .off none, []⟩, ⟨[], [], none⟩, fun h => nomatch h.seen⟩⟩

/-! ## The goals, said of a publisher, and wrong publishers -/

/-- P1 to P3 as a goal: from the settled start, the promise holds wherever this kernel can be. -/
def KeepsPromise (K : Kernel PS (List Nat) Rq An Empty) : Prop :=
  InvariantH whenRunning K (disk (· = startA)) publications fun c h => Promise c.w h
/-- P4 as a goal: left in peace, this kernel ends with the value published, whatever it is. -/
def Publishes (K : Kernel PS (List Nat) Rq An Empty) : Prop :=
  ∀ bs, ∃ n, EndsIn K (calm (· = startA)) (Published bs) n ⟨K.s0, startA, .idle [], [.start bs]⟩

theorem publisher_meets_its_goals : KeepsPromise publisher ∧ Publishes publisher :=
  ⟨history_invariant _, fun bs => ⟨_, publication_goal (c := ⟨.idle, startA, .off none, []⟩) startA_has_room bs⟩⟩
/-- **Rejected**: one that says "done" at once; one that always says it failed; and one that does nothing. -/
theorem wrong_kernels_rejected : ¬ KeepsPromise saysDoneAtOnce ∧ ¬ Publishes alwaysFails ∧ ¬ Publishes (ignoring .idle) :=
  ⟨done_at_once_rejected, fun h => let ⟨n, h⟩ := h [11]; wrong_kernels_miss_the_goal.1 _ n h,
    fun h => let ⟨n, h⟩ := h [11]; wrong_kernels_miss_the_goal.2 _ n h⟩

/-- Does nothing, and says "done" after four requests. -/
def idleAndDone : Publisher := ⟨idlePublisher, 4⟩
/-- Leaves out the last sync, and says "done". -/
def doneWithoutSync : Publisher := ⟨noDirSync 1 [11], 4⟩
theorem idle_and_unsynced_rejected : ¬ OneCall idleAndDone startA [11] ∧ ¬ OneCall doneWithoutSync startA [11] :=
  ⟨wrong_publishers_rejected.1, wrong_publishers_rejected.2.2.1⟩

end Spec3.Durability
