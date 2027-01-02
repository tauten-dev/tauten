import Spec3.P00Model
import Shape
/-!
# Page 0: cases in which the hypotheses of its theorems hold, and what its goals reject

`case% t covering E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Model

/-- A world in which nothing moves, no request is answered and the power stays. -/
def frozen : World Unit Unit Unit Unit := ⟨fun _ => True, fun _ _ _ _ => False, fun _ _ _ => False, fun _ _ => False⟩

/-- A world with one request in two parts: the first part sets the bit, the second answers. -/
def inParts : World Bool Bool Unit Unit where
  init := fun w => w = false
  sem := fun w e w' o => match e with
    | false => w' = true ∧ o = .inr true
    | true => w' = w ∧ o = .inl ()
  others := fun _ _ _ => False
  power := fun w w' => w' = w

/-- Asks for the request in two parts, and ends. -/
def asker : Kernel Unit Unit Bool Unit Unit := ⟨(), fun _ i => some ((), match i with | .start _ => .do false | _ => .exit 0)⟩

/-- The kernel is between two requests, and the world changes under it. -/
theorem others_anywhere.case : case% others_anywhere with (∃ e, p = .busy e) ∧ w ≠ w' :=
  ⟨⟨_, _, _, _, _, _, whenRunning, reader, bit, false, true, none, ⟨rfl, rfl⟩, .asked, .busy (), [], ⟨(), rfl⟩, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, waiter, frozen, (), (), none, (), .off none, [], by
      rintro ⟨_, h, _⟩; cases h with | others _ _ _ h => exact h⟩⟩

/-- The kill loses what the process knew. -/
theorem kill_then_power.case : case% kill_then_power with s ≠ K.s0 :=
  ⟨⟨_, _, _, _, _, _, whenRunning, reader, bit, false, false, rfl, .lost, (), [], by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, waiter, frozen, (), (), (), (), [], by
      rintro ⟨_, _, h⟩; cases h with | power _ _ _ h => exact h⟩⟩

/-- The world is left in the middle: the bit is set and nobody was told. -/
theorem kill_inside_a_request.case : case% kill_inside_a_request with w ≠ w' :=
  ⟨⟨_, _, _, _, _, _, whenRunning, asker, inParts, false, false, true, true, ⟨rfl, rfl⟩, (), [], by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, waiter, frozen, (), (), (), (), (), [], by
      rintro ⟨_, h, _⟩; cases h with | perform _ _ h => exact h⟩⟩

/-- After a run that ended by itself. -/
theorem repaired_start_enabled.case : case% repaired_start_enabled with c.p = .off (some 0) := by
  have r1 : Reach whenRunning asker inParts _ := .step (.init rfl) (.start _ _ ())
  have r2 := Reach.step r1 (.kernel (r := .do false) _ _ rfl)
  have r3 := Reach.step r2 (.perform (w' := true) (o := .inr true) _ _ ⟨rfl, rfl⟩)
  have r4 := Reach.step r3 (.perform (w' := true) (o := .inl ()) _ _ ⟨rfl, rfl⟩)
  have r5 := Reach.step r4 (.kernel (r := .exit 0) _ _ rfl)
  exact ⟨⟨_, _, _, _, _, _, _, _, _, r5, trivial, (), rfl⟩,
    ⟨_, _, _, _, _, _, waiter, still, ⟨(), (), .off none, [.ext ()]⟩, (), by
      rintro ⟨_, h⟩; exact event_while_off_blocks_start (by simp) h⟩⟩

/-- The inputs that are left, and two more for a request. -/
def left (c : Cfg Unit Unit Unit Unit Unit Unit) : Nat :=
  match c.p with | .off _ => 0 | .idle _ => c.q.length | .busy _ => c.q.length + 2

theorem left_falls : ∀ c c', Reach whenRunning waiter still c → Quiet waiter still c c' → left c' < left c := by
  rintro ⟨s, w, p, q⟩ c' _ hq
  cases p with
  | off => exact absurd hq quiet_off
  | busy e => obtain ⟨w', o, rfl, rfl⟩ := quiet_busy.1 hq; simp [landed, left]
  | idle =>
    cases q with
    | nil => exact absurd hq quiet_waiting
    | cons i q =>
      obtain ⟨s', r, h, rfl⟩ := quiet_idle.1 hq
      simp only [waiter, Option.some.injEq] at h
      split at h <;> cases h <;> simp [after, left]

/-- The waiter was started, and has its command to read. -/
def begun : Cfg Unit Unit Unit Unit Unit Unit := ⟨(), (), .idle [], [.start ()]⟩
theorem begun_reached {K : Kernel Unit Unit Unit Unit Unit} : Reach whenRunning K still begun := .step (.init trivial) (.start _ _ ())
theorem begun_steps : Quiet waiter still begun ⟨(), (), .idle [()], []⟩ := .inl (.kernel (r := .wait [()]) _ _ rfl)
/-- In the middle of a request. -/
def asking : Cfg Unit Unit Unit Unit Unit Unit := ⟨(), (), .busy (), []⟩
theorem asking_is_not_quiescent : ¬ Quiescent asking := by rintro (h | ⟨⟨_, h⟩, _⟩) <;> cases h

/-- A kernel that does take steps; and the reader, for which no number falls. -/
theorem rest_by_measure.case : case% rest_by_measure covering ∃ c, Reach listen K 𝒲 c ∧ 0 < μ c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, waiter, still, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨(), _, rfl⟩, left, left_falls,
      ⟨(), .start (), trivial⟩, ⟨(), (), trivial⟩, ⟨_, _, begun_reached, begun_steps, trivial⟩, _, begun_reached, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, reader, bit, fun _ => 0, reader_has_no_rest _⟩⟩
theorem rest_by_measure.case2 : case% rest_by_measure at 2 covering 0 < μ c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, waiter, still, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨(), _, rfl⟩, left, left_falls, _, begun_reached,
      ⟨(), .start (), trivial⟩, ⟨(), (), trivial⟩, ⟨_, _, begun_reached, begun_steps, trivial⟩, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, waiter, still, fun _ => 0, asking, asking_is_not_quiescent⟩⟩

/-- From the start of the waiter, one step long. -/
theorem rest_from_everywhere.case : case% rest_from_everywhere covering 0 < N c :=
  ⟨⟨_, _, _, _, _, _, whenRunning, waiter, still, left, _, begun_reached, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, waiter, still, fun _ => 0, asking, asking_is_not_quiescent⟩⟩
theorem rest_from_everywhere.case2 : case% rest_from_everywhere at 2 covering 0 < n :=
  ⟨⟨_, _, _, _, _, _, whenRunning, waiter, still, left, _, begun_reached, 1, _, .step begun_steps (.refl _), by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, waiter, still, fun _ => 0, begun, 1, begun, fun h => absurd h.1 (by decide)⟩⟩
theorem rest_from_everywhere.case3 : case% rest_from_everywhere at 3 covering 0 < n :=
  ⟨⟨_, _, _, _, _, _, whenRunning, waiter, still, left, _, begun_reached, 1, _, .step begun_steps (.refl _), fun _ => quiet_waiting,
      ⟨begun, trivial⟩, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, waiter, still, left, begun, 0, asking, asking_is_not_quiescent⟩⟩

/-- Every event ends the process. -/
def endsOnEvent (_ : Cfg Unit Unit Unit Unit Unit Unit) (i : Inp Unit Unit Unit) (c' : Cfg Unit Unit Unit Unit Unit Unit) : Prop :=
  match i with | .ext _ => c'.p.Off | _ => True

theorem waiter_ends_on_event : Goals whenRunning waiter still endsOnEvent (fun _ => 1) := by
  rintro ⟨s, w, p, q⟩ _ i hi
  refine match i, hi with
    | .start _, _ => .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    | .ext _, ⟨⟨asks, hp⟩, hq⟩ => ?_
  · obtain rfl := quiet_idle_eq rfl h
    exact ⟨.inr waiting_idle, trivial⟩
  · simp only at hp hq; subst hp hq
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact ⟨.inl trivial, trivial⟩

theorem ends_on_event_not_free : NotFree whenRunning () still endsOnEvent ⟨(), (), .idle [], []⟩ (.ext ()) :=
  ⟨.step (.step (.init trivial) (.start _ _ ())) (.kernel (r := .wait []) _ _ rfl), waiting_idle, id⟩

/-- **The goals reject** the kernel that reads everything and does nothing, whatever the bound. -/
theorem ignoring_misses_a_goal : ∀ N, ¬ Goals whenRunning (ignoring ()) still endsOnEvent N :=
  fun _ => ignoring_kernel_rejected ends_on_event_not_free

/-- It has an input to read; and it is given a command. In a world without answers a request does not end. -/
theorem ignoring_kernel_rests.case : case% ignoring_kernel_rests covering c.q ≠ [] :=
  ⟨⟨_, _, _, _, _, _, whenRunning, still, (), _, begun_reached, by decide⟩,
    ⟨_, _, _, _, _, _, whenRunning, still, (), asking, asking_is_not_quiescent⟩⟩
theorem ignoring_kernel_rests.case2 : case% ignoring_kernel_rests at 2 covering ∃ x, i = .start x :=
  ⟨⟨_, _, _, _, _, _, whenRunning, still, (), ⟨(), (), .off none, []⟩, .init trivial, .start (), trivial, (), rfl⟩,
    ⟨_, _, _, Unit, _, _, whenRunning, frozen, (), asking, .ext (), by
      rintro (⟨h, _⟩ | ⟨⟨_, h⟩, _⟩)
      · rcases h with h | ⟨⟨_, h⟩, _⟩ <;> cases h
      · obtain ⟨_, _, h, _⟩ := quiet_busy.1 h; exact h⟩⟩

/-- The goal that rejects it is one that another kernel meets. -/
theorem ignoring_kernel_rejected.case : case% ignoring_kernel_rejected with
    ∃ (K : Kernel S Cmd Req Ans Ext) (N : _), Goals listen K 𝒲 Goal N :=
  ⟨⟨_, _, _, _, _, _, whenRunning, still, (), endsOnEvent, _, _, fun _ => 1, ends_on_event_not_free,
      waiter, _, waiter_ends_on_event⟩,
    ⟨Unit, Unit, Unit, Unit, Unit, Unit, whenRunning, still, (), fun _ _ _ => True, ⟨(), (), .off none, []⟩, .start (), fun _ => 1,
      fun h => h ignoring_kernel_rests.2⟩⟩

/-- A batch product after its run; and a process that waits. -/
theorem batch_never_waits.case : case% batch_never_waits covering c.p = .off (some 0) := by
  have r1 : Reach whenRunning asker inParts _ := .step (.init rfl) (.start _ _ ())
  have r2 := Reach.step r1 (.kernel (r := .do false) _ _ rfl)
  have r3 := Reach.step r2 (.perform (w' := true) (o := .inr true) _ _ ⟨rfl, rfl⟩)
  have r4 := Reach.step r3 (.perform (w' := true) (o := .inl ()) _ _ ⟨rfl, rfl⟩)
  have r5 := Reach.step r4 (.kernel (r := .exit 0) _ _ rfl)
  refine ⟨⟨_, _, _, _, _, _, _, _, _, ?_, _, r5, .inl trivial,
      ⟨(), .start (), (), [], trivial⟩, rfl⟩,
    ⟨Unit, Unit, Unit, Unit, Unit, Unit, whenRunning, waiter, still, ⟨(), (), .idle [], []⟩, id⟩⟩
  intro s i s' asks h
  simp only [asker, Option.some.injEq] at h
  split at h <;> cases h

end Spec3.Model
