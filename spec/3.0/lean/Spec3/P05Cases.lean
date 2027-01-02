import Spec3.P05Durability
import Shape
/-!
# Page 5: cases in which the hypotheses of its theorems hold, and what its goals reject

`case% t with E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Model
open Durability (startA calm disk publisher An)

/-- The assumption "a request fails only when it must" takes something away. -/
theorem calm_is_narrower : ∃ w e w' o, (disk (· = startA)).sem w e w' o ∧ ¬ (calm (· = startA)).sem w e w' o := by
  refine ⟨startA, .syncDir, startA, .inl .failed, .inr ⟨rfl, .inl rfl⟩, ?_⟩
  rintro (⟨_, h⟩ | ⟨_, _, h⟩)
  · cases h
  · exact h _ _ ⟨rfl, rfl⟩

theorem w1.case : case% w1 with ∃ w e w' o, 𝒲.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o := by
  refine ⟨⟨_, _, _, _, _, _, whenRunning, publisher, disk (· = startA), calm (· = startA), _, Durability.calm_is_an_assumption ⟨_, rfl⟩, calm_is_narrower⟩, ?_⟩
  obtain ⟨𝒲', 𝒲, Inv, _, h, h'⟩ := w1_converse_false
  exact ⟨_, _, _, _, _, _, asWritten, once, 𝒲', 𝒲, fun _ => False, fun hc => h' (hc.1 _ h)⟩

theorem assumption_is_not_empty.case : case% assumption_is_not_empty with ∃ w e w' o, 𝒲.sem w e w' o ∧ ¬ 𝒲'.sem w e w' o := by
  refine ⟨⟨_, _, _, _, _, _, whenRunning, publisher, disk (· = startA), calm (· = startA), _, Durability.calm_is_an_assumption ⟨_, rfl⟩, calm_is_narrower⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, still, withoutStart still, fun _ => False, ?_⟩⟩
  rintro ⟨⟨c, h⟩, _⟩
  induction h with
  | init h => exact h
  | step _ _ ih => exact ih

/-- A world that starts with its bit set, and in which nobody changes it. -/
def steady : World Bool Unit Unit Unit where
  init := fun w => w = true
  sem := fun w _ w' o => w' = w ∧ o = .inl ()
  others := fun w w' _ => w' = w
  power := fun w w' => w' = w

theorem steady_step {r} {c c' : Cfg Unit Bool Unit Unit Unit Unit} (h : Step whenRunning once steady r c c') : c'.w = c.w := by
  cases h with
  | start => rfl
  | @kernel s i s' r _ w q h => cases r <;> rfl
  | @perform _ _ _ o _ _ h => cases o <;> exact h.1
  | others _ _ _ h => exact h
  | kill => rfl
  | power _ _ _ h => exact h

theorem w2.case : case% w2 with (∃ w, 𝒲.init w) ∧ ∃ c, ¬ Inv c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, once, steady, fun c => c.w = true, fun _ h => h,
      fun _ _ _ hi hs => (steady_step hs).trans hi, ⟨true, rfl⟩, ⟨(), false, .off none, []⟩, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, steady, fun _ => False, fun h => h _ (.init rfl)⟩⟩

/-- Remembers the bit as it was at the start. -/
def atStart : Fold Bool Bool Unit Unit Unit Unit := ⟨id, fun h _ _ => h⟩

theorem w2_history.case : case% w2_history with (∃ w, 𝒲.init w) ∧ ∃ c h, ¬ Inv c h := by
  refine ⟨⟨_, _, _, _, _, _, whenRunning, once, steady, _, atStart, fun c h => c.w = h, fun _ _ => rfl, ?_,
      ⟨true, rfl⟩, ⟨(), false, .off none, []⟩, true, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, once, steady, _, atStart, fun _ _ => False, fun h => h _ _ (.init rfl)⟩⟩
  intro r c h c' h' hi hs
  cases hs with
  | kernel w q _ hk => exact (steady_step (.kernel w q hk)).trans hi
  | keep _ _ hs => exact (steady_step hs).trans hi

theorem w3.case : case% w3 with ∃ e, c.p = .busy e := by
  refine ⟨⟨_, _, _, _, _, _, once, still, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨(), _, rfl⟩, ⟨(), (), .busy (), []⟩, id, ?_, (), rfl⟩,
    ⟨_, _, _, _, _, _, once, deadWorld, ⟨(), (), .busy (), []⟩, ?_⟩⟩
  · rintro ⟨⟨_, h⟩, _⟩; cases h
  · rintro ⟨_, h⟩; obtain ⟨_, _, h, _⟩ := quiet_busy.1 h; exact h

/-- The smaller world forgets a bit that changes, and keeps the one that does not. -/
theorem abstract_world.case : case% abstract_world with (∃ w w', w ≠ w' ∧ β w = β w') ∧ (∃ w, 𝒲.init w) ∧ ∃ c, ¬ Inv c := by
  refine ⟨⟨Unit, Bool × Bool, Unit, Unit, Unit, Unit, whenRunning, once,
      ⟨fun w => w.1 = true, fun w _ w' o => w'.1 = w.1 ∧ o = .inl (), fun w w' _ => w'.1 = w.1, fun w w' => w'.1 = w.1⟩,
      Bool, Prod.fst, steady, ⟨fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩,
      fun c => c.w = true, fun c => c.w.1 = true,
      w2 (fun _ h => h) (fun _ _ _ hi hs => (steady_step hs).trans hi), fun _ _ _ _ h => h,
      ⟨(true, true), (true, false), by decide, rfl⟩, ⟨(true, true), rfl⟩, ⟨(), (false, false), .off none, []⟩, by decide⟩, ?_⟩
  obtain ⟨𝒲, 𝒜, β, _, _, h⟩ := abstract_world_needs_reading
  exact ⟨_, _, _, _, _, _, asWritten, once, 𝒲, Bool, β, 𝒜, fun _ => True, _, h⟩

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

/-- One of the two ticks has come, and the command is still owed. -/
theorem carried_is_finished.case : case% carried_is_finished with 0 < n :=
  ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, twoTicks_is_carried, (), 1, atRest 0, atRest 1,
      .expected (.nil rfl) (atRest_reached 0) trivial id (atRest_round 0 rfl) rfl, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, twoTicks, still, _, _, untilSuccess, Still, fun _ => False, fun _ _ _ => True, fun _ _ _ => 0,
      (), 1, atRest 0, atRest 1, by decide⟩⟩

/-- It is owed at first. Where it is owed for ever the conclusion fails. -/
theorem carried_finishes.case : case% carried_finishes with Owes (p 0).2 g :=
  ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, twoTicks_is_carried, (), atRest, fun _ => (), atRest_reached,
      fun n h => ⟨id, atRest_round n h⟩,
      fun n => ⟨n, Nat.le_refl _, fun h => ⟨match n, h with | 0, _ => ⟨_, rfl, by simp⟩ | 1, _ => ⟨_, rfl, by simp⟩, trivial⟩⟩, rfl⟩,
    ⟨_, _, _, _, _, _, whenRunning, twoTicks, still, _, _, untilSuccess, Still, fun _ => False, fun _ _ _ => True, fun _ _ _ => 0,
      (), fun _ => atRest 0, fun _ => (), fun ⟨_, h⟩ => h rfl⟩⟩

/-- **The claims about waiting reject** the kernel that reads everything and does nothing, in every world and for every goal. -/
theorem ignoring_is_no_waiting_kernel {S W Cmd Req Ans Ext : Type} (listen : Pend Req Ext → Bool) (s0 : S) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Inp Cmd Ans Ext → Cfg S W Cmd Req Ans Ext → Prop) (N user tick quit) :
    ¬ WaitingClaims listen (ignoring s0) 𝒲 Goal N user tick quit :=
  fun h => let ⟨_, _, hn⟩ := h.start_not_free; ignoring_kernel_rejected hn h.goals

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

end Spec3.Durability
