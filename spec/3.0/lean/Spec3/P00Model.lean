/-!
# Page 0: kernel, world, configuration, the six rules

Readings chosen here:
* the bracketed sentence "when the kernel exits, the queue is dropped" is part of rule (kernel), although
  the displayed rule keeps `q`;
* a run of a command starts after rule (start) has fired;
* "ends within N steps" is said of every maximal quiet run, so a run that is stuck while waiting has not ended.
-/
namespace Spec3.Model

inductive Inp (Cmd Ans Ext : Type) where
  | start (c : Cmd) | answer (a : Ans) | ext (x : Ext)
deriving DecidableEq

inductive Act (Req : Type) where
  | do (e : Req) | wait | exit
deriving DecidableEq

inductive Pend (Req : Type) where
  | off | idle | busy (e : Req)
deriving DecidableEq

structure Kernel (S Cmd Req Ans Ext : Type) where
  s0 : S
  step : S → Inp Cmd Ans Ext → Option (S × Act Req)

/-- The world. That `sem` and `power` are never empty is `Proper`, kept apart because a narrowed world
can lose it. -/
structure World (W Req Ans Ext : Type) where
  init : W → Prop
  sem : W → Req → W → Ans → Prop
  others : W → W → Option Ext → Prop
  power : W → W → Prop

structure World.Proper {W Req Ans Ext} (𝒲 : World W Req Ans Ext) : Prop where
  sem_ne : ∀ w e, ∃ w' a, 𝒲.sem w e w' a
  power_ne : ∀ w, ∃ w', 𝒲.power w w'

structure Config (S W Cmd Req Ans Ext : Type) where
  s : S
  w : W
  p : Pend Req
  q : List (Inp Cmd Ans Ext)

inductive Rule where | start | kernel | perform | others | kill | power
deriving DecidableEq

section
variable {S W Cmd Req Ans Ext : Type}

abbrev Cfg (S W Cmd Req Ans Ext : Type) := Config S W Cmd Req Ans Ext

/-- What the configuration is after the kernel answered with an action. -/
def after (s : S) (w : W) : Act Req → List (Inp Cmd Ans Ext) → Cfg S W Cmd Req Ans Ext
  | .do e, q => ⟨s, w, .busy e, q⟩
  | .wait, q => ⟨s, w, .idle, q⟩
  | .exit, _ => ⟨s, w, .off, []⟩

/-- Does an event of somebody else enter the queue? As written: always. -/
def asWritten : Pend Req → Bool := fun _ => true
/-- Proposal: only while the process runs; an event for no process is lost. -/
def whenRunning : Pend Req → Bool
  | .off => false
  | _ => true

def enqueue (listen : Pend Req → Bool) (p : Pend Req) (q : List (Inp Cmd Ans Ext)) (x : Option Ext) :
    List (Inp Cmd Ans Ext) :=
  match x with
  | some x => if listen p then q ++ [.ext x] else q
  | none => q

/-- The six rules. `listen` is the one place where the proposal differs from the page. -/
inductive Step (listen : Pend Req → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) :
    Rule → Cfg S W Cmd Req Ans Ext → Cfg S W Cmd Req Ans Ext → Prop where
  | start (s w c) : Step listen K 𝒲 .start ⟨s, w, .off, []⟩ ⟨K.s0, w, .idle, [.start c]⟩
  | kernel {s i s' r} (w q) : K.step s i = some (s', r) →
      Step listen K 𝒲 .kernel ⟨s, w, .idle, i :: q⟩ (after s' w r q)
  | perform {w e w' a} (s q) : 𝒲.sem w e w' a →
      Step listen K 𝒲 .perform ⟨s, w, .busy e, q⟩ ⟨s, w', .idle, .answer a :: q⟩
  | others {w w' x} (s p q) : 𝒲.others w w' x →
      Step listen K 𝒲 .others ⟨s, w, p, q⟩ ⟨s, w', p, enqueue listen p q x⟩
  | kill {p} (s w q) : p ≠ .off → Step listen K 𝒲 .kill ⟨s, w, p, q⟩ ⟨K.s0, w, .off, []⟩
  | power {w w'} (s p q) : 𝒲.power w w' → Step listen K 𝒲 .power ⟨s, w, p, q⟩ ⟨K.s0, w', .off, []⟩

inductive Reach (listen : Pend Req → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) :
    Cfg S W Cmd Req Ans Ext → Prop where
  | init {w} : 𝒲.init w → Reach listen K 𝒲 ⟨K.s0, w, .off, []⟩
  | step {r c c'} : Reach listen K 𝒲 c → Step listen K 𝒲 r c c' → Reach listen K 𝒲 c'

/-- `→_q`: (kernel) and (perform) only. -/
def Quiet (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) (c c' : Cfg S W Cmd Req Ans Ext) : Prop :=
  Step asWritten K 𝒲 .kernel c c' ∨ Step asWritten K 𝒲 .perform c c'

theorem quiet_idle {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w i q c'} :
    Quiet K 𝒲 ⟨s, w, .idle, i :: q⟩ c' ↔ ∃ s' r, K.step s i = some (s', r) ∧ c' = after s' w r q := by
  constructor
  · rintro (h | h)
    · cases h with | kernel w q h => exact ⟨_, _, h, rfl⟩
    · cases h
  · rintro ⟨s', r, h, rfl⟩; exact .inl (.kernel w q h)

theorem quiet_busy {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w e q c'} :
    Quiet K 𝒲 ⟨s, w, .busy e, q⟩ c' ↔ ∃ w' a, 𝒲.sem w e w' a ∧ c' = ⟨s, w', .idle, .answer a :: q⟩ := by
  constructor
  · rintro (h | h)
    · cases h
    · cases h with | perform s q h => exact ⟨_, _, h, rfl⟩
  · rintro ⟨w', a, h, rfl⟩; exact .inr (.perform s q h)

/-- The quiet step of an idle kernel whose answer is known. -/
theorem quiet_idle_eq {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w i q c' s' r}
    (hk : K.step s i = some (s', r)) (h : Quiet K 𝒲 ⟨s, w, .idle, i :: q⟩ c') : c' = after s' w r q := by
  obtain ⟨_, _, hk', rfl⟩ := quiet_idle.1 h
  rw [hk] at hk'; cases hk'; rfl

theorem quiet_kernel {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w i q s' r}
    (hk : K.step s i = some (s', r)) : ∃ c', Quiet K 𝒲 ⟨s, w, .idle, i :: q⟩ c' :=
  ⟨_, quiet_idle.2 ⟨_, _, hk, rfl⟩⟩

theorem quiet_perform {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w e q w' a}
    (h : 𝒲.sem w e w' a) : ∃ c', Quiet K 𝒲 ⟨s, w, .busy e, q⟩ c' := ⟨_, quiet_busy.2 ⟨_, _, h, rfl⟩⟩

theorem quiet_off {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w q c'} :
    ¬ Quiet K 𝒲 ⟨s, w, .off, q⟩ c' := by rintro (h | h) <;> cases h

theorem quiet_waiting {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w c'} :
    ¬ Quiet K 𝒲 ⟨s, w, .idle, []⟩ c' := by rintro (h | h) <;> cases h

variable {listen : Pend Req → Bool} {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext}

/-! ## What the page says follows from the rules -/

/-- "(others) can fire between any two requests": whatever the process is doing. -/
theorem others_anywhere {w w' x} (h : 𝒲.others w w' x) (s p q) :
    ∃ c', Step listen K 𝒲 .others ⟨s, w, p, q⟩ c' ∧ c'.w = w' ∧ c'.p = p := ⟨_, .others s p q h, rfl, rfl⟩

/-- "A kill can fall at every request boundary, and can be followed later by a power loss." -/
theorem kill_then_power {w w'} (h : 𝒲.power w w') (s e q) :
    ∃ c, Step listen K 𝒲 .kill ⟨s, w, .busy e, q⟩ c ∧ Step listen K 𝒲 .power c ⟨K.s0, w', .off, []⟩ :=
  ⟨_, .kill s w q (by simp), .power _ _ _ h⟩

/-! ## The blocked start -/

/-- As written, a configuration that is off with an event in the queue has no (start). -/
theorem event_while_off_blocks_start {c c' : Cfg S W Cmd Req Ans Ext} (hq : c.q ≠ []) :
    ¬ Step listen K 𝒲 .start c c' := by intro h; cases h; exact hq rfl

/-- And nothing unblocks it except a power loss: the block is not permanent, but no command can be run
until the machine loses power. -/
theorem blocked_until_power {r} {c c' : Cfg S W Cmd Req Ans Ext} (hp : c.p = .off) (hq : c.q ≠ [])
    (h : Step asWritten K 𝒲 r c c') (hr : r ≠ .power) : c'.p = .off ∧ c'.q ≠ [] := by
  cases h with
  | start => exact absurd rfl hq
  | kernel => cases hp
  | perform => cases hp
  | @others w w' x s p q h =>
    refine ⟨hp, ?_⟩
    cases x <;> simp_all [enqueue, asWritten]
  | kill _ _ _ h => exact absurd hp h
  | power => exact absurd rfl hr

/-- **Countermodel: the blocked configuration is reachable** in every model where somebody else can
produce an event in an initial world. -/
theorem blocked_reachable {w w' x} (h0 : 𝒲.init w) (h : 𝒲.others w w' (some x)) :
    ∃ c, Reach asWritten K 𝒲 c ∧ c.p = .off ∧ c.q ≠ [] :=
  ⟨_, .step (.init h0) (.others _ _ _ h), rfl, by simp [enqueue, asWritten]⟩

/-- **Repair**: if an event is lost when no process runs, every reachable configuration that is off has an
empty queue, so any command can be started there. -/
theorem repaired_start_enabled {c : Cfg S W Cmd Req Ans Ext} (h : Reach whenRunning K 𝒲 c)
    (hp : c.p = .off) (x : Cmd) : ∃ c', Step whenRunning K 𝒲 .start c c' := by
  have : c.q = [] := by
    induction h with
    | init => rfl
    | step _ hs ih =>
      cases hs with
      | start => cases hp
      | @kernel s i s' r w q h => cases r <;> simp_all [after]
      | perform => cases hp
      | @others w w' x s p q h =>
        have := ih hp
        cases x <;> simp_all [enqueue, whenRunning]
      | kill => rfl
      | power => rfl
  obtain ⟨s, w, p, q⟩ := c
  simp only at hp this; subst hp this
  exact ⟨_, .start s w x⟩

/-- "After a kill or a power loss, the next thing that happens is start": read literally this is false,
another move of somebody else, or another power loss, can come first. -/
theorem after_kill_not_only_start {w w'} (h : 𝒲.power w w') :
    ∃ c', Step listen K 𝒲 .power ⟨K.s0, w, .off, []⟩ c' := ⟨_, .power _ _ _ h⟩

/-! ## Progress -/

/-- Every maximal quiet run from `c` meets `done` within `n` steps. -/
def EndsIn (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) (done : Cfg S W Cmd Req Ans Ext → Prop) :
    Nat → Cfg S W Cmd Req Ans Ext → Prop
  | 0, c => done c
  | n + 1, c => done c ∨ ((∃ c', Quiet K 𝒲 c c') ∧ ∀ c', Quiet K 𝒲 c c' → EndsIn K 𝒲 done n c')

/-- `p = off` and the goal. -/
def Exited (Goal : Cfg S W Cmd Req Ans Ext → Prop) (c : Cfg S W Cmd Req Ans Ext) : Prop := c.p = .off ∧ Goal c

/-- `Claim_◇(Goal, N)` of page 5: from every reachable configuration **that is off**. -/
def Progress (listen : Pend Req → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Prop) (N : Nat) : Prop :=
  ∀ c, Reach listen K 𝒲 c → c.p = .off → ∀ x, EndsIn K 𝒲 (Exited Goal) N ⟨K.s0, c.w, .idle, [.start x]⟩

/-- Quiet progress of page 0: from **every** reachable configuration. -/
def ProgressPage0 (listen : Pend Req → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Prop) (N : Nat) : Prop :=
  Progress listen K 𝒲 Goal N ∧
  ∀ c, Reach listen K 𝒲 c → c.p ≠ .off → EndsIn K 𝒲 (Exited Goal) N c

/-- **Countermodel: an interactive kernel has no progress claim.** If the kernel's answer to some command
is `wait`, no goal and no bound make `Claim_◇` true. -/
theorem wait_has_no_progress {s' x w} (h0 : 𝒲.init w) (h : K.step K.s0 (.start x) = some (s', .wait))
    (Goal) (N) : ¬ Progress listen K 𝒲 Goal N := by
  intro hp
  have := hp _ (.init h0) rfl x
  have stuck : ∀ n, ¬ EndsIn K 𝒲 (Exited Goal) n ⟨s', w, .idle, []⟩ := by
    intro n
    cases n with
    | zero => intro h; cases h.1
    | succ n =>
      rintro (h | ⟨⟨_, h⟩, _⟩)
      · cases h.1
      · exact quiet_waiting h
  cases N with
  | zero => cases this.1
  | succ n =>
    rcases this with h1 | ⟨_, h1⟩
    · cases h1.1
    · exact stuck n (h1 _ (quiet_idle.2 ⟨_, _, h, rfl⟩))

/-- At rest: the process has ended, or it waits with nothing left to read. -/
def Resting (Goal Idle : Cfg S W Cmd Req Ans Ext → Prop) (c : Cfg S W Cmd Req Ans Ext) : Prop :=
  (c.p = .off ∧ Goal c) ∨ (c.p = .idle ∧ c.q = [] ∧ Idle c)

/-- **Repair** for interactive products: every command comes to rest, and from rest every event does. -/
def Reactive (listen : Pend Req → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (Goal Idle : Cfg S W Cmd Req Ans Ext → Prop) (N : Nat) : Prop :=
  (∀ c, Reach listen K 𝒲 c → c.p = .off → ∀ x, EndsIn K 𝒲 (Resting Goal Idle) N ⟨K.s0, c.w, .idle, [.start x]⟩) ∧
  (∀ c, Reach listen K 𝒲 c → c.p = .idle → c.q = [] →
    ∀ x, EndsIn K 𝒲 (Resting Goal Idle) N ⟨c.s, c.w, .idle, [.ext x]⟩)

end

/-- A kernel that waits for a key and ends on it. -/
def waiter : Kernel Unit Unit Unit Unit Unit where
  s0 := ()
  step := fun _ i => some ((), match i with | .ext _ => .exit | _ => .wait)

def still : World Unit Unit Unit Unit where
  init := fun _ => True
  sem := fun _ _ _ _ => True
  others := fun _ _ _ => True
  power := fun _ _ => True

/-- The repaired claim is not empty: a waiting kernel meets it, and meets no `Claim_◇`. -/
theorem waiter_is_reactive : Reactive whenRunning waiter still (fun _ => True) (fun _ => True) 1 ∧
    ∀ Goal N, ¬ Progress whenRunning waiter still Goal N := by
  refine ⟨⟨?_, ?_⟩, fun Goal N => wait_has_no_progress (w := ()) trivial (x := ()) (s' := ()) rfl Goal N⟩
  · intro c _ _ x
    refine .inr ⟨quiet_kernel rfl, fun c' h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact .inr ⟨rfl, rfl, trivial⟩
  · intro c _ _ _ x
    refine .inr ⟨quiet_kernel rfl, fun c' h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact .inl ⟨rfl, trivial⟩

/-! ## The two definitions of quiet progress differ

A kernel reads one bit twice. If the two answers agree it ends; if they differ it reads for ever. The bit
can be changed by somebody else between the reads. -/

inductive Rd where | s0 | asked | got (b : Bool) | lost
deriving DecidableEq

def reader : Kernel Rd Unit Unit Bool Unit where
  s0 := .s0
  step := fun s i => some <| match s, i with
    | .s0, .start _ => (.asked, .do ())
    | .asked, .answer b => (.got b, .do ())
    | .got b, .answer b' => if b = b' then (.s0, .exit) else (.lost, .do ())
    | .lost, .answer _ => (.lost, .do ())
    | s, _ => (s, .exit)

def bit : World Bool Unit Bool Unit where
  init := fun _ => True
  sem := fun w _ w' a => w' = w ∧ a = w
  others := fun w w' x => w' = !w ∧ x = none
  power := fun w w' => w' = w

theorem reader_progress : Progress asWritten reader bit (fun _ => True) 5 := by
  rintro ⟨_, w, _, _⟩ _ _ x
  refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
  obtain rfl := quiet_idle_eq rfl h
  refine .inr ⟨quiet_perform (by exact ⟨rfl, rfl⟩), fun c h => ?_⟩
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
  refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
  obtain rfl := quiet_idle_eq rfl h
  refine .inr ⟨quiet_perform (by exact ⟨rfl, rfl⟩), fun c h => ?_⟩
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
  refine .inr ⟨quiet_kernel (s' := .s0) (r := .exit) (by simp [reader]), fun c h => ?_⟩
  obtain rfl := quiet_idle_eq (s' := .s0) (r := .exit) (by simp [reader]) h
  exact ⟨rfl, trivial⟩

theorem lost_never_ends (Goal : Cfg Rd Bool Unit Unit Bool Unit → Prop) :
    ∀ (n : Nat) (w : Bool) (q : List (Inp Unit Bool Unit)),
    ¬ EndsIn reader bit (Exited Goal) n ⟨.lost, w, .busy (), q⟩ ∧
    ∀ a : Bool, ¬ EndsIn reader bit (Exited Goal) n ⟨.lost, w, .idle, .answer a :: q⟩ := by
  intro n
  induction n with
  | zero =>
    intro w q
    constructor
    · intro h; cases h.1
    · intro a h; cases h.1
  | succ n ih =>
    intro w q
    constructor
    · rintro (h | ⟨_, h⟩)
      · cases h.1
      · exact (ih w q).2 w (h _ (quiet_busy.2 ⟨w, w, by exact ⟨rfl, rfl⟩, rfl⟩))
    · rintro a (h | ⟨_, h⟩)
      · cases h.1
      · exact (ih w q).1 (h _ (quiet_idle.2 ⟨_, _, rfl, rfl⟩))

/-- **Countermodel: page 5's progress claim does not give page 0's promise.** One change by somebody else
between two reads leaves a running process that never ends, however quiet the world is from then on; and
`Claim_◇` holds all the same, because it starts only from configurations that are off. -/
theorem progress_definitions_differ :
    Progress asWritten reader bit (fun _ => True) 5 ∧
    ∀ Goal N, ¬ ProgressPage0 asWritten reader bit Goal N := by
  refine ⟨reader_progress, fun Goal N h => ?_⟩
  have r0 : Reach asWritten reader bit ⟨.s0, false, .off, []⟩ := .init trivial
  have r1 : Reach asWritten reader bit ⟨.s0, false, .idle, [.start ()]⟩ := .step r0 (.start ..)
  have r2 : Reach asWritten reader bit ⟨.asked, false, .busy (), []⟩ := .step r1 (.kernel (r := .do ()) _ _ rfl)
  have r3 : Reach asWritten reader bit ⟨.asked, false, .idle, [.answer false]⟩ :=
    .step r2 (.perform _ _ (by exact ⟨rfl, rfl⟩))
  have r4 : Reach asWritten reader bit ⟨.got false, false, .busy (), []⟩ := .step r3 (.kernel (r := .do ()) _ _ rfl)
  have r5 : Reach asWritten reader bit ⟨.got false, true, .busy (), []⟩ := .step r4 (.others _ _ _ (x := none) (by exact ⟨rfl, rfl⟩))
  have r6 : Reach asWritten reader bit ⟨.got false, true, .idle, [.answer true]⟩ :=
    .step r5 (.perform _ _ (by exact ⟨rfl, rfl⟩))
  have r7 : Reach asWritten reader bit ⟨.lost, true, .busy (), []⟩ := .step r6 (.kernel (r := .do ()) _ _ rfl)
  exact (lost_never_ends Goal N true []).1 (h.2 _ r7 (by simp))

end Spec3.Model
