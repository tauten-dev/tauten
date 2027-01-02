/-!
# Page 0: kernel, world, configuration, the six rules, coming to rest, goals, and histories

The first part holds the rules and the old statements with their countermodels. The repaired statements begin at
"Coming to rest". Where a rule was changed, `listen` chooses: `asWritten` is the old rule, `whenRunning` the present one.

Readings chosen here:
* when the kernel exits, the queue is dropped, and the exit carries a status, 0 for success;
* a run of a command starts after rule (start) has fired;
* "at most N steps" is said of every maximal quiet run.
-/
namespace Spec3.Model

inductive Inp (Cmd Ans Ext : Type) where
  | start (c : Cmd) | answer (a : Ans) | ext (x : Ext)
deriving DecidableEq

/-- What the kernel does. A wait names the events that it asks for; that is all anybody knows of what it awaits. -/
inductive Act (Req Ext : Type) where
  | do (e : Req) | wait (asks : List Ext) | exit (status : Nat)
deriving DecidableEq

/-- What the process is doing. Without a process, the status that the last one ended with stays, since it is what
the caller sees: `none` when it was killed, or none ever ran. An idle process takes its next input; `asks` are the
events that its wait asks for, and there are none when its last action was no wait. -/
inductive Pend (Req Ext : Type) where
  | off (last : Option Nat) | idle (asks : List Ext) | busy (e : Req)
deriving DecidableEq

/-- No process runs. -/
@[simp] def Pend.Off {Req Ext : Type} : Pend Req Ext → Prop
  | .off _ => True
  | _ => False

structure Kernel (S Cmd Req Ans Ext : Type) where
  s0 : S
  step : S → Inp Cmd Ans Ext → Option (S × Act Req Ext)

/-- The world. A request ends in an answer, or in a request for what is left of it: then the world is in a
middle state, where a kill, a power loss or somebody else can fall. That `sem` and `power` are never empty is
`Proper`, kept apart because a narrowed world can lose it. -/
structure World (W Req Ans Ext : Type) where
  init : W → Prop
  sem : W → Req → W → Ans ⊕ Req → Prop
  others : W → W → Option Ext → Prop
  power : W → W → Prop

structure World.Proper {W Req Ans Ext} (𝒲 : World W Req Ans Ext) : Prop where
  sem_ne : ∀ w e, ∃ w' o, 𝒲.sem w e w' o
  power_ne : ∀ w, ∃ w', 𝒲.power w w'

structure Config (S W Cmd Req Ans Ext : Type) where
  s : S
  w : W
  p : Pend Req Ext
  q : List (Inp Cmd Ans Ext)

inductive Rule where | start | kernel | perform | others | kill | power
deriving DecidableEq

section
variable {S W Cmd Req Ans Ext : Type}

abbrev Cfg (S W Cmd Req Ans Ext : Type) := Config S W Cmd Req Ans Ext

/-- What the configuration is after the kernel answered with an action. -/
def after (s : S) (w : W) : Act Req Ext → List (Inp Cmd Ans Ext) → Cfg S W Cmd Req Ans Ext
  | .do e, q => ⟨s, w, .busy e, q⟩
  | .wait asks, q => ⟨s, w, .idle asks, q⟩
  | .exit status, _ => ⟨s, w, .off (some status), []⟩

/-- What the configuration is after one move of a request: answered, or still busy with what is left. -/
def landed (s : S) (w : W) : Ans ⊕ Req → List (Inp Cmd Ans Ext) → Cfg S W Cmd Req Ans Ext
  | .inl a, q => ⟨s, w, .idle [], .answer a :: q⟩
  | .inr e, q => ⟨s, w, .busy e, q⟩

/-- Does an event of somebody else enter the queue? As first written: always. -/
def asWritten : Pend Req Ext → Bool := fun _ => true
/-- The rule: only while the process runs; an event for no process is lost. -/
def whenRunning : Pend Req Ext → Bool
  | .off _ => false
  | _ => true

def enqueue (listen : Pend Req Ext → Bool) (p : Pend Req Ext) (q : List (Inp Cmd Ans Ext)) (x : Option Ext) :
    List (Inp Cmd Ans Ext) :=
  match x with
  | some x => if listen p then q ++ [.ext x] else q
  | none => q

/-- The six rules. `listen` is `whenRunning`; it is a parameter so that the old rule can still be spoken about. -/
inductive Step (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) :
    Rule → Cfg S W Cmd Req Ans Ext → Cfg S W Cmd Req Ans Ext → Prop where
  | start {last} (s w c) : Step listen K 𝒲 .start ⟨s, w, .off last, []⟩ ⟨K.s0, w, .idle [], [.start c]⟩
  | kernel {s i s' r asks} (w q) : K.step s i = some (s', r) →
      Step listen K 𝒲 .kernel ⟨s, w, .idle asks, i :: q⟩ (after s' w r q)
  | perform {w e w' o} (s q) : 𝒲.sem w e w' o →
      Step listen K 𝒲 .perform ⟨s, w, .busy e, q⟩ (landed s w' o q)
  | others {w w' x} (s p q) : 𝒲.others w w' x →
      Step listen K 𝒲 .others ⟨s, w, p, q⟩ ⟨s, w', p, enqueue listen p q x⟩
  | kill {p} (s w q) : ¬ p.Off → Step listen K 𝒲 .kill ⟨s, w, p, q⟩ ⟨K.s0, w, .off none, []⟩
  | power {w w'} (s p q) : 𝒲.power w w' → Step listen K 𝒲 .power ⟨s, w, p, q⟩ ⟨K.s0, w', .off none, []⟩

inductive Reach (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) :
    Cfg S W Cmd Req Ans Ext → Prop where
  | init {w} : 𝒲.init w → Reach listen K 𝒲 ⟨K.s0, w, .off none, []⟩
  | step {r c c'} : Reach listen K 𝒲 c → Step listen K 𝒲 r c c' → Reach listen K 𝒲 c'

/-- `→_q`: (kernel) and (perform) only. -/
def Quiet (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) (c c' : Cfg S W Cmd Req Ans Ext) : Prop :=
  Step asWritten K 𝒲 .kernel c c' ∨ Step asWritten K 𝒲 .perform c c'

theorem quiet_idle {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w asks i q c'} :
    Quiet K 𝒲 ⟨s, w, .idle asks, i :: q⟩ c' ↔ ∃ s' r, K.step s i = some (s', r) ∧ c' = after s' w r q := by
  constructor
  · rintro (h | h)
    · cases h with | kernel w q h => exact ⟨_, _, h, rfl⟩
    · cases h
  · rintro ⟨s', r, h, rfl⟩; exact .inl (.kernel w q h)

theorem quiet_busy {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w e q c'} :
    Quiet K 𝒲 ⟨s, w, .busy e, q⟩ c' ↔ ∃ w' o, 𝒲.sem w e w' o ∧ c' = landed s w' o q := by
  constructor
  · rintro (h | h)
    · cases h
    · cases h with | perform s q h => exact ⟨_, _, h, rfl⟩
  · rintro ⟨w', o, h, rfl⟩; exact .inr (.perform s q h)

/-- The quiet step of an idle kernel whose answer is known. -/
theorem quiet_idle_eq {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w asks i q c' s' r}
    (hk : K.step s i = some (s', r)) (h : Quiet K 𝒲 ⟨s, w, .idle asks, i :: q⟩ c') : c' = after s' w r q := by
  obtain ⟨_, _, hk', rfl⟩ := quiet_idle.1 h
  rw [hk] at hk'; cases hk'; rfl

theorem quiet_kernel {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w asks i q s' r}
    (hk : K.step s i = some (s', r)) : ∃ c', Quiet K 𝒲 ⟨s, w, .idle asks, i :: q⟩ c' :=
  ⟨_, quiet_idle.2 ⟨_, _, hk, rfl⟩⟩

theorem quiet_perform {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w e q w' o}
    (h : 𝒲.sem w e w' o) : ∃ c', Quiet K 𝒲 ⟨s, w, .busy e, q⟩ c' := ⟨_, quiet_busy.2 ⟨_, _, h, rfl⟩⟩

theorem quiet_off {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w last q c'} :
    ¬ Quiet K 𝒲 ⟨s, w, .off last, q⟩ c' := by rintro (h | h) <;> cases h

theorem quiet_waiting {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext} {s w asks c'} :
    ¬ Quiet K 𝒲 ⟨s, w, .idle asks, []⟩ c' := by rintro (h | h) <;> cases h

variable {listen : Pend Req Ext → Bool} {K : Kernel S Cmd Req Ans Ext} {𝒲 : World W Req Ans Ext}

/-! ## What the page says follows from the rules -/

/-- "(others) can fire between any two requests": whatever the process is doing. -/
theorem others_anywhere {w w' x} (h : 𝒲.others w w' x) (s p q) :
    ∃ c', Step listen K 𝒲 .others ⟨s, w, p, q⟩ c' ∧ c'.w = w' ∧ c'.p = p := ⟨_, .others s p q h, rfl, rfl⟩

/-- "A kill can fall at every request boundary, and can be followed later by a power loss." -/
theorem kill_then_power {w w'} (h : 𝒲.power w w') (s e q) :
    ∃ c, Step listen K 𝒲 .kill ⟨s, w, .busy e, q⟩ c ∧ Step listen K 𝒲 .power c ⟨K.s0, w', .off none, []⟩ :=
  ⟨_, .kill s w q (by simp), .power _ _ _ h⟩

/-- A request in several parts is no single step: a kill between two parts leaves the world in the middle. -/
theorem kill_inside_a_request {w e w' e'} (h : 𝒲.sem w e w' (.inr e')) (s q) :
    ∃ c, Step listen K 𝒲 .perform ⟨s, w, .busy e, q⟩ c ∧ Step listen K 𝒲 .kill c ⟨K.s0, w', .off none, []⟩ :=
  ⟨_, .perform s q h, .kill s w' q (by simp)⟩

/-! ## The blocked start -/

/-- As written, a configuration that is off with an event in the queue has no (start). -/
theorem event_while_off_blocks_start {c c' : Cfg S W Cmd Req Ans Ext} (hq : c.q ≠ []) :
    ¬ Step listen K 𝒲 .start c c' := by intro h; cases h; exact hq rfl

/-- And nothing unblocks it except a power loss: the block is not permanent, but no command can be run
until the machine loses power. -/
theorem blocked_until_power {r} {c c' : Cfg S W Cmd Req Ans Ext} (hp : c.p.Off) (hq : c.q ≠ [])
    (h : Step asWritten K 𝒲 r c c') (hr : r ≠ .power) : c'.p.Off ∧ c'.q ≠ [] := by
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
    ∃ c, Reach asWritten K 𝒲 c ∧ c.p.Off ∧ c.q ≠ [] :=
  ⟨_, .step (.init h0) (.others _ _ _ h), trivial, by simp [enqueue, asWritten]⟩

/-- **Repair**: if an event is lost when no process runs, every reachable configuration that is off has an
empty queue, so any command can be started there. -/
theorem repaired_start_enabled {c : Cfg S W Cmd Req Ans Ext} (h : Reach whenRunning K 𝒲 c)
    (hp : c.p.Off) (x : Cmd) : ∃ c', Step whenRunning K 𝒲 .start c c' := by
  have : c.q = [] := by
    induction h with
    | init => rfl
    | step _ hs ih =>
      cases hs with
      | start => cases hp
      | @kernel s i s' r _ w q h => cases r <;> first | rfl | exact hp.elim
      | @perform w e w' o s q h => cases o <;> cases hp
      | @others w w' x s p q h =>
        have := ih hp
        cases x with
        | none => exact this
        | some x => cases p <;> first | exact this | exact hp.elim
      | kill => rfl
      | power => rfl
  obtain ⟨s, w, p, q⟩ := c
  simp only at hp this; subst this
  cases p with
  | off last => exact ⟨_, .start s w x⟩
  | _ => exact hp.elim

/-- "After a kill or a power loss, the next thing that happens is start": read literally this is false,
another move of somebody else, or another power loss, can come first. -/
theorem after_kill_not_only_start {w w'} (h : 𝒲.power w w') :
    ∃ c', Step listen K 𝒲 .power ⟨K.s0, w, .off none, []⟩ c' := ⟨_, .power _ _ _ h⟩

/-! ## Progress -/

/-- Every maximal quiet run from `c` meets `done` within `n` steps. -/
def EndsIn (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) (done : Cfg S W Cmd Req Ans Ext → Prop) :
    Nat → Cfg S W Cmd Req Ans Ext → Prop
  | 0, c => done c
  | n + 1, c => done c ∨ ((∃ c', Quiet K 𝒲 c c') ∧ ∀ c', Quiet K 𝒲 c c' → EndsIn K 𝒲 done n c')

/-- `p = off` and the goal. -/
def Exited (Goal : Cfg S W Cmd Req Ans Ext → Prop) (c : Cfg S W Cmd Req Ans Ext) : Prop := c.p.Off ∧ Goal c

/-- `Claim_◇(Goal, N)` of page 5: from every reachable configuration **that is off**. -/
def Progress (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Prop) (N : Nat) : Prop :=
  ∀ c, Reach listen K 𝒲 c → c.p.Off → ∀ x, EndsIn K 𝒲 (Exited Goal) N ⟨K.s0, c.w, .idle [], [.start x]⟩

/-- Quiet progress of page 0: from **every** reachable configuration. -/
def ProgressPage0 (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Prop) (N : Nat) : Prop :=
  Progress listen K 𝒲 Goal N ∧
  ∀ c, Reach listen K 𝒲 c → ¬ c.p.Off → EndsIn K 𝒲 (Exited Goal) N c

/-- **Countermodel: an interactive kernel has no progress claim.** If the kernel's answer to some command
is `wait`, no goal and no bound make `Claim_◇` true. -/
theorem wait_has_no_progress {s' x w} (h0 : 𝒲.init w) {asks} (h : K.step K.s0 (.start x) = some (s', .wait asks))
    (Goal) (N) : ¬ Progress listen K 𝒲 Goal N := by
  intro hp
  have := hp _ (.init h0) trivial x
  have stuck : ∀ n, ¬ EndsIn K 𝒲 (Exited Goal) n ⟨s', w, .idle asks, []⟩ := by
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

/-- The process waits, and has nothing left to read. -/
def Waiting (c : Cfg S W Cmd Req Ans Ext) : Prop := (∃ asks, c.p = .idle asks) ∧ c.q = []

theorem waiting_idle {s : S} {w : W} {asks : List Ext} :
    Waiting (⟨s, w, .idle asks, []⟩ : Cfg S W Cmd Req Ans Ext) := ⟨⟨asks, rfl⟩, rfl⟩

/-- At rest: the process has ended, or it waits with nothing left to read. -/
def Resting (Goal Idle : Cfg S W Cmd Req Ans Ext → Prop) (c : Cfg S W Cmd Req Ans Ext) : Prop :=
  (c.p.Off ∧ Goal c) ∨ (Waiting c ∧ Idle c)

/-- **Repair** for interactive products: every command comes to rest, and from rest every event does. -/
def Reactive (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (Goal Idle : Cfg S W Cmd Req Ans Ext → Prop) (N : Nat) : Prop :=
  (∀ c, Reach listen K 𝒲 c → c.p.Off → ∀ x, EndsIn K 𝒲 (Resting Goal Idle) N ⟨K.s0, c.w, .idle [], [.start x]⟩) ∧
  (∀ c, Reach listen K 𝒲 c → Waiting c →
    ∀ x, EndsIn K 𝒲 (Resting Goal Idle) N ⟨c.s, c.w, c.p, [.ext x]⟩)

end

/-- A kernel that waits for a key and ends on it. -/
def waiter : Kernel Unit Unit Unit Unit Unit where
  s0 := ()
  step := fun _ i => some ((), match i with | .ext _ => .exit 0 | _ => .wait [()])

def still : World Unit Unit Unit Unit where
  init := fun _ => True
  sem := fun _ _ _ o => o = .inl ()
  others := fun _ _ _ => True
  power := fun _ _ => True

/-- The repaired claim is not empty: a waiting kernel meets it, and meets no `Claim_◇`. -/
theorem waiter_is_reactive : Reactive whenRunning waiter still (fun _ => True) (fun _ => True) 1 ∧
    ∀ Goal N, ¬ Progress whenRunning waiter still Goal N := by
  refine ⟨⟨?_, ?_⟩, fun Goal N => wait_has_no_progress (w := ()) trivial (x := ()) (s' := ()) rfl Goal N⟩
  · intro c _ _ x
    refine .inr ⟨quiet_kernel rfl, fun c' h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact .inr ⟨waiting_idle, trivial⟩
  · rintro ⟨s, w, p, q⟩ _ ⟨⟨asks, rfl⟩, rfl⟩ x
    refine .inr ⟨quiet_kernel rfl, fun c' h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact .inl ⟨trivial, trivial⟩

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
    | .got b, .answer b' => if b = b' then (.s0, .exit 0) else (.lost, .do ())
    | .lost, .answer _ => (.lost, .do ())
    | s, _ => (s, .exit 0)

def bit : World Bool Unit Bool Unit where
  init := fun _ => True
  sem := fun w _ w' o => w' = w ∧ o = .inl w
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
  refine .inr ⟨quiet_kernel (s' := .s0) (r := .exit 0) (by simp [reader]), fun c h => ?_⟩
  obtain rfl := quiet_idle_eq (s' := .s0) (r := .exit 0) (by simp [reader]) h
  exact ⟨trivial, trivial⟩

theorem lost_never_ends (Goal : Cfg Rd Bool Unit Unit Bool Unit → Prop) :
    ∀ (n : Nat) (w : Bool) (q : List (Inp Unit Bool Unit)),
    ¬ EndsIn reader bit (Exited Goal) n ⟨.lost, w, .busy (), q⟩ ∧
    ∀ a : Bool, ¬ EndsIn reader bit (Exited Goal) n ⟨.lost, w, .idle [], .answer a :: q⟩ := by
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
      · exact (ih w q).2 w (h _ (quiet_busy.2 ⟨w, .inl w, by exact ⟨rfl, rfl⟩, rfl⟩))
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
  have r0 : Reach asWritten reader bit ⟨.s0, false, .off none, []⟩ := .init trivial
  have r1 : Reach asWritten reader bit ⟨.s0, false, .idle [], [.start ()]⟩ := .step r0 (.start ..)
  have r2 : Reach asWritten reader bit ⟨.asked, false, .busy (), []⟩ := .step r1 (.kernel (r := .do ()) _ _ rfl)
  have r3 : Reach asWritten reader bit ⟨.asked, false, .idle [], [.answer false]⟩ :=
    .step r2 (.perform (o := .inl false) _ _ (by exact ⟨rfl, rfl⟩))
  have r4 : Reach asWritten reader bit ⟨.got false, false, .busy (), []⟩ := .step r3 (.kernel (r := .do ()) _ _ rfl)
  have r5 : Reach asWritten reader bit ⟨.got false, true, .busy (), []⟩ := .step r4 (.others _ _ _ (x := none) (by exact ⟨rfl, rfl⟩))
  have r6 : Reach asWritten reader bit ⟨.got false, true, .idle [], [.answer true]⟩ :=
    .step r5 (.perform (o := .inl true) _ _ (by exact ⟨rfl, rfl⟩))
  have r7 : Reach asWritten reader bit ⟨.lost, true, .busy (), []⟩ := .step r6 (.kernel (r := .do ()) _ _ rfl)
  exact (lost_never_ends Goal N true []).1 (h.2 _ r7 (by simp))

/-! ## Coming to rest: the repaired progress claim -/

section
variable {S W Cmd Req Ans Ext : Type} {listen : Pend Req Ext → Bool} {K : Kernel S Cmd Req Ans Ext}
  {𝒲 : World W Req Ans Ext}

/-- Nothing happens by itself any more: no process, or a process that waits and has nothing to read. -/
def Quiescent (c : Cfg S W Cmd Req Ans Ext) : Prop := c.p.Off ∨ Waiting c

/-- From every reachable configuration, also in the middle of a run that somebody else has disturbed, every
maximal quiet run is at most `N c` steps long and ends quiescent. -/
def Rest (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (N : Cfg S W Cmd Req Ans Ext → Nat) : Prop :=
  ∀ c, Reach listen K 𝒲 c → EndsIn K 𝒲 Quiescent (N c) c

/-- `n` quiet steps, one after the other. -/
inductive QuietRun (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) :
    Nat → Cfg S W Cmd Req Ans Ext → Cfg S W Cmd Req Ans Ext → Prop where
  | refl (c) : QuietRun K 𝒲 0 c c
  | step {n c c' c''} : Quiet K 𝒲 c c' → QuietRun K 𝒲 n c' c'' → QuietRun K 𝒲 (n + 1) c c''

theorem quiescent_stops {c c' : Cfg S W Cmd Req Ans Ext} (h : Quiescent c) : ¬ Quiet K 𝒲 c c' := by
  obtain ⟨s, w, p, q⟩ := c
  rcases h with h | ⟨⟨asks, h⟩, h'⟩
  · cases p with
    | off => exact quiet_off
    | _ => exact h.elim
  · simp only at h h'; subst h h'; exact quiet_waiting

theorem endsIn_runs {n} : ∀ {c : Cfg S W Cmd Req Ans Ext}, EndsIn K 𝒲 Quiescent n c ↔
    ∀ m c', QuietRun K 𝒲 m c c' → m ≤ n ∧ ((∀ c'', ¬ Quiet K 𝒲 c' c'') → Quiescent c') := by
  induction n with
  | zero =>
    intro c
    constructor
    · intro h m c' hr
      cases hr with
      | refl => exact ⟨Nat.le_refl _, fun _ => h⟩
      | step h1 _ => exact absurd h1 (quiescent_stops h)
    · intro h
      refine (h 0 c (.refl c)).2 fun c' hq => ?_
      have := (h 1 c' (.step hq (.refl _))).1
      omega
  | succ n ih =>
    intro c
    constructor
    · intro h m c' hr
      cases hr with
      | refl =>
        refine ⟨Nat.zero_le _, fun hs => ?_⟩
        rcases h with h | ⟨⟨_, h⟩, _⟩
        · exact h
        · exact absurd h (hs _)
      | step h1 h2 =>
        rcases h with h | ⟨_, h⟩
        · exact absurd h1 (quiescent_stops h)
        · have := ih.1 (h _ h1) _ _ h2
          exact ⟨by omega, this.2⟩
    · intro h
      by_cases hs : ∃ c', Quiet K 𝒲 c c'
      · refine .inr ⟨hs, fun c' hq => ih.2 fun m c'' hr => ?_⟩
        have := h _ _ (.step hq hr)
        exact ⟨by omega, this.2⟩
      · exact .inl ((h 0 c (.refl c)).2 fun c' hq => hs ⟨c', hq⟩)

/-- **What `Rest` says of runs.** It starts anywhere, and a run that is stuck counts as not ended. -/
theorem rest_from_everywhere {N : Cfg S W Cmd Req Ans Ext → Nat} : Rest listen K 𝒲 N ↔
    ∀ c, Reach listen K 𝒲 c → ∀ n c', QuietRun K 𝒲 n c c' →
      n ≤ N c ∧ ((∀ c'', ¬ Quiet K 𝒲 c' c'') → Quiescent c') :=
  ⟨fun h c hc => endsIn_runs.1 (h c hc), fun h c hc => endsIn_runs.2 (h c hc)⟩

theorem Reach.quiet {c c' : Cfg S W Cmd Req Ans Ext} (h : Reach listen K 𝒲 c) (hq : Quiet K 𝒲 c c') :
    Reach listen K 𝒲 c' := by
  rcases hq with hq | hq <;> cases hq
  · exact .step h (.kernel _ _ ‹_›)
  · exact .step h (.perform _ _ ‹_›)

/-- A running process that is not waiting on an empty queue has a quiet step. -/
theorem quiet_or_quiescent (hk : ∀ s i, ∃ r, K.step s i = some r) (hw : ∀ w e, ∃ w' o, 𝒲.sem w e w' o)
    (c : Cfg S W Cmd Req Ans Ext) : Quiescent c ∨ ∃ c', Quiet K 𝒲 c c' := by
  obtain ⟨s, w, p, q⟩ := c
  cases p with
  | off => exact .inl (.inl trivial)
  | idle =>
    cases q with
    | nil => exact .inl (.inr waiting_idle)
    | cons i q => obtain ⟨⟨s', r⟩, h⟩ := hk s i; exact .inr ⟨_, quiet_idle.2 ⟨_, _, h, rfl⟩⟩
  | busy e => obtain ⟨w', o, h⟩ := hw w e; exact .inr ⟨_, quiet_busy.2 ⟨_, _, h, rfl⟩⟩

/-- How `Rest` is shown: a number that falls at every quiet step is a bound. -/
theorem rest_by_measure (hk : ∀ s i, ∃ r, K.step s i = some r) (hw : ∀ w e, ∃ w' o, 𝒲.sem w e w' o)
    (μ : Cfg S W Cmd Req Ans Ext → Nat)
    (hμ : ∀ c c', Reach listen K 𝒲 c → Quiet K 𝒲 c c' → μ c' < μ c) : Rest listen K 𝒲 μ := by
  have all : ∀ n c, Reach listen K 𝒲 c → μ c ≤ n → EndsIn K 𝒲 Quiescent n c := by
    intro n
    induction n with
    | zero =>
      intro c hc hn
      rcases quiet_or_quiescent hk hw c with h | ⟨c', h⟩
      · exact h
      · have := hμ c c' hc h; omega
    | succ n ih =>
      intro c hc hn
      rcases quiet_or_quiescent hk hw c with h | h
      · exact .inl h
      · exact .inr ⟨h, fun c' hq => ih c' (hc.quiet hq) (by have := hμ c c' hc hq; omega)⟩
  exact fun c hc => all _ c hc (Nat.le_refl _)

/-! ## A goal for every input -/

/-- The inputs that can come to a quiescent configuration: a command when nothing runs, an event to a wait. -/
def Takes (c : Cfg S W Cmd Req Ans Ext) : Inp Cmd Ans Ext → Prop
  | .start _ => c.p.Off
  | .ext _ => Waiting c
  | .answer _ => False

/-- `c` with that input, and nobody else moves. -/
def given (K : Kernel S Cmd Req Ans Ext) (c : Cfg S W Cmd Req Ans Ext) : Inp Cmd Ans Ext → Cfg S W Cmd Req Ans Ext
  | .start x => ⟨K.s0, c.w, .idle [], [.start x]⟩
  | i => ⟨c.s, c.w, c.p, [i]⟩

/-- From every reachable quiescent `c` and every input it takes, every maximal quiet run ends in a `c'` that
meets the goal of that input. -/
def Goals (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Inp Cmd Ans Ext → Cfg S W Cmd Req Ans Ext → Prop)
    (N : Cfg S W Cmd Req Ans Ext → Nat) : Prop :=
  ∀ c, Reach listen K 𝒲 c → ∀ i, Takes c i →
    EndsIn K 𝒲 (fun c' => Quiescent c' ∧ Goal c i c') (N (given K c i)) (given K c i)

/-- The kernel that consumes every input and waits. -/
def ignoring (s0 : S) : Kernel S Cmd Req Ans Ext := ⟨s0, fun s _ => some (s, .wait [])⟩

/-- The goal is not free for the input `i` at `c`: consuming `i` and waiting does not meet it. -/
def NotFree (listen : Pend Req Ext → Bool) (s0 : S) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Inp Cmd Ans Ext → Cfg S W Cmd Req Ans Ext → Prop)
    (c : Cfg S W Cmd Req Ans Ext) (i : Inp Cmd Ans Ext) : Prop :=
  Reach listen (ignoring s0) 𝒲 c ∧ Takes c i ∧ ¬ Goal c i { given (ignoring s0) c i with p := .idle [], q := [] }

theorem endsIn_stuck {done : Cfg S W Cmd Req Ans Ext → Prop} {n c} (hs : ∀ c', ¬ Quiet K 𝒲 c c')
    (h : EndsIn K 𝒲 done n c) : done c := by
  cases n with
  | zero => exact h
  | succ n =>
    rcases h with h | ⟨⟨c', h⟩, _⟩
    · exact h
    · exact absurd h (hs c')

theorem endsIn_mono {done : Cfg S W Cmd Req Ans Ext → Prop} {m} : ∀ {n c}, EndsIn K 𝒲 done n c → n ≤ m →
    EndsIn K 𝒲 done m c := by
  induction m with
  | zero => intro n c h hn; obtain rfl := Nat.le_zero.1 hn; exact h
  | succ m ih =>
    intro n c h hn
    cases n with
    | zero => exact .inl h
    | succ n => exact h.imp id fun ⟨h1, h2⟩ => ⟨h1, fun c' hc => ih (h2 c' hc) (Nat.le_of_succ_le_succ hn)⟩

theorem endsIn_imp {d d' : Cfg S W Cmd Req Ans Ext → Prop} (h : ∀ c, d c → d' c) : ∀ n c, EndsIn K 𝒲 d n c →
    EndsIn K 𝒲 d' n c := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact fun c hc => hc.imp (h c) fun ⟨h1, h2⟩ => ⟨h1, fun c' hc' => ih c' (h2 c' hc')⟩

/-- Two things that a quiet run ends in are met in one configuration, if nothing moves after either. -/
theorem endsIn_both {d d' : Cfg S W Cmd Req Ans Ext → Prop} (h : ∀ c, d c → Quiescent c) (h' : ∀ c, d' c → Quiescent c) :
    ∀ n m c, EndsIn K 𝒲 d n c → EndsIn K 𝒲 d' m c → ∃ c, d c ∧ d' c := by
  intro n
  induction n with
  | zero => exact fun m c hd hd' => ⟨c, hd, endsIn_stuck (fun _ => quiescent_stops (h c hd)) hd'⟩
  | succ n ih =>
    rintro m c (hd | ⟨⟨c', hq⟩, hd⟩) hd'
    · exact ⟨c, hd, endsIn_stuck (fun _ => quiescent_stops (h c hd)) hd'⟩
    · cases m with
      | zero => exact absurd hq (quiescent_stops (h' c hd'))
      | succ m =>
        rcases hd' with hd' | ⟨_, hd'⟩
        · exact absurd hq (quiescent_stops (h' c hd'))
        · exact ih m c' (hd c' hq) (hd' c' hq)

/-- **Control.** The kernel that does nothing comes to rest, and meets every goal that is free. -/
theorem ignoring_kernel_rests {s0 : S} :
    Rest listen (ignoring s0 : Kernel S Cmd Req Ans Ext) 𝒲 (fun c => c.q.length) ∧
    Goals listen (ignoring s0 : Kernel S Cmd Req Ans Ext) 𝒲 (fun _ _ _ => True) (fun _ => 1) := by
  have calm : ∀ c, Reach listen (ignoring s0 : Kernel S Cmd Req Ans Ext) 𝒲 c → ∀ e, c.p ≠ .busy e := by
    intro c hc
    induction hc with
    | init => intro e h; cases h
    | step _ hs ih =>
      cases hs with
      | start => intro e h; cases h
      | kernel w q hk => cases hk; intro e h; cases h
      | perform => exact absurd rfl (ih _)
      | others => exact ih
      | kill => intro e h; cases h
      | power => intro e h; cases h
  have reads : ∀ (q : List (Inp Cmd Ans Ext)) s w asks,
      EndsIn (ignoring s0 : Kernel S Cmd Req Ans Ext) 𝒲 Quiescent q.length ⟨s, w, .idle asks, q⟩ := by
    intro q
    induction q with
    | nil => exact fun s w asks => .inr waiting_idle
    | cons i q ih =>
      refine fun s w asks => .inr ⟨quiet_kernel rfl, fun c' hq => ?_⟩
      obtain rfl := quiet_idle_eq rfl hq
      exact ih s w []
  refine ⟨?_, ?_⟩
  · rintro ⟨s, w, p, q⟩ hc
    cases p with
    | off => exact endsIn_mono (n := 0) (.inl trivial) (Nat.zero_le _)
    | idle => exact reads q s w _
    | busy e => exact absurd rfl (calm _ hc e)
  · rintro ⟨s, w, p, q⟩ _ i hi
    cases i with
    | answer => exact hi.elim
    | start x =>
      refine .inr ⟨quiet_kernel rfl, fun c' hq => ?_⟩
      obtain rfl := quiet_idle_eq rfl hq
      exact ⟨.inr waiting_idle, trivial⟩
    | ext x =>
      obtain ⟨⟨asks, rfl⟩, rfl⟩ := hi
      refine .inr ⟨quiet_kernel rfl, fun c' hq => ?_⟩
      obtain rfl := quiet_idle_eq rfl hq
      exact ⟨.inr waiting_idle, trivial⟩

/-- **The goal is not free**: one input at which doing nothing misses the goal rejects the kernel that does
nothing, whatever the bound. -/
theorem ignoring_kernel_rejected {s0 : S} {Goal c i N} (h : NotFree listen s0 𝒲 Goal c i) :
    ¬ Goals listen (ignoring s0 : Kernel S Cmd Req Ans Ext) 𝒲 Goal N := by
  intro hg
  obtain ⟨hr, ht, hn⟩ := h
  obtain ⟨s, w, p, q⟩ := c
  have e := hg _ hr i ht
  have next : ∀ n s w asks (i : Inp Cmd Ans Ext) (done : Cfg S W Cmd Req Ans Ext → Prop),
      EndsIn (ignoring s0) 𝒲 (fun c' => Quiescent c' ∧ done c') n ⟨s, w, .idle asks, [i]⟩ →
      done ⟨s, w, .idle [], []⟩ := by
    intro n s w asks i done h
    have no : ¬ Quiescent (⟨s, w, .idle asks, [i]⟩ : Cfg S W Cmd Req Ans Ext) := by rintro (h | ⟨_, h⟩) <;> cases h
    cases n with
    | zero => exact absurd h.1 no
    | succ n =>
      rcases h with h | ⟨_, h⟩
      · exact absurd h.1 no
      · exact (endsIn_stuck (fun _ => quiet_waiting) (h _ (quiet_idle.2 ⟨_, _, rfl, rfl⟩))).2
  cases i with
  | answer => exact ht
  | start x => exact hn (next _ _ _ _ _ _ e)
  | ext x => obtain ⟨⟨asks, rfl⟩, rfl⟩ := ht; exact hn (next _ _ _ _ _ _ e)

/-- `step` never answers `wait`: a batch product. -/
def Batch (K : Kernel S Cmd Req Ans Ext) : Prop := ∀ s i s' asks, K.step s i ≠ some (s', .wait asks)

/-- For a batch product, at rest means ended: no reachable configuration waits. -/
theorem batch_never_waits (hb : Batch K) {c : Cfg S W Cmd Req Ans Ext} (hc : Reach listen K 𝒲 c)
    (hq : Quiescent c) : c.p.Off := by
  have : ¬ Waiting c := by
    clear hq
    induction hc with
    | init => rintro ⟨⟨_, h⟩, _⟩; cases h
    | step _ hs ih =>
      cases hs with
      | start => rintro ⟨_, h⟩; cases h
      | @kernel s i s' r _ w q hk =>
        cases r with
        | wait => exact absurd hk (hb _ _ _ _)
        | «do» => rintro ⟨⟨_, h⟩, _⟩; cases h
        | exit => rintro ⟨⟨_, h⟩, _⟩; cases h
      | @perform w e w' o s q _ =>
        cases o with
        | inl => rintro ⟨_, h⟩; cases h
        | inr => rintro ⟨⟨_, h⟩, _⟩; cases h
      | @others w w' x s p q _ =>
        rintro ⟨h, h'⟩
        refine ih ⟨h, ?_⟩
        cases x with
        | none => exact h'
        | some x =>
          simp only [enqueue] at h'
          split at h'
          · simp at h'
          · exact h'
      | kill => rintro ⟨⟨_, h⟩, _⟩; cases h
      | power => rintro ⟨⟨_, h⟩, _⟩; cases h
  exact hq.resolve_right this

/-! ## Histories -/

/-- A history: a value that the harness folds over what the kernel was told and what it then did. It sees the
commands, the answers, the requests and the status at the end. `first` may look at the starting world. -/
structure Fold (W Hist Cmd Req Ans Ext : Type) where
  first : W → Hist
  told : Hist → Inp Cmd Ans Ext → Act Req Ext → Hist

/-- The six rules with a history beside the configuration. Only (kernel) adds to it, and a kill and a power
loss leave it. -/
inductive StepH {Hist : Type} (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (F : Fold W Hist Cmd Req Ans Ext) :
    Rule → Cfg S W Cmd Req Ans Ext × Hist → Cfg S W Cmd Req Ans Ext × Hist → Prop where
  | kernel {s i s' r asks} (w q h) : K.step s i = some (s', r) →
      StepH listen K 𝒲 F .kernel (⟨s, w, .idle asks, i :: q⟩, h) (after s' w r q, F.told h i r)
  | keep {r c c'} (h) : r ≠ .kernel → Step listen K 𝒲 r c c' → StepH listen K 𝒲 F r (c, h) (c', h)

inductive ReachH {Hist : Type} (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (F : Fold W Hist Cmd Req Ans Ext) : Cfg S W Cmd Req Ans Ext × Hist → Prop where
  | init {w} : 𝒲.init w → ReachH listen K 𝒲 F (⟨K.s0, w, .off none, []⟩, F.first w)
  | step {r p p'} : ReachH listen K 𝒲 F p → StepH listen K 𝒲 F r p p' → ReachH listen K 𝒲 F p'

/-- An invariant may read the history. -/
def InvariantH {Hist : Type} (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (F : Fold W Hist Cmd Req Ans Ext) (Inv : Cfg S W Cmd Req Ans Ext → Hist → Prop) : Prop :=
  ∀ c h, ReachH listen K 𝒲 F (c, h) → Inv c h

/-- **No rule reads the history**: with it, exactly the same configurations are reachable. -/
theorem history_is_not_read {Hist : Type} {F : Fold W Hist Cmd Req Ans Ext} {c : Cfg S W Cmd Req Ans Ext} :
    (∃ h, ReachH listen K 𝒲 F (c, h)) ↔ Reach listen K 𝒲 c := by
  constructor
  · rintro ⟨h, hr⟩
    have : ∀ p, ReachH listen K 𝒲 F p → Reach listen K 𝒲 p.1 := by
      intro p hp
      induction hp with
      | init h0 => exact .init h0
      | step _ hs ih =>
        cases hs with
        | kernel w q h hk => exact .step ih (.kernel w q hk)
        | keep h _ hs => exact .step ih hs
    exact this _ hr
  · intro hc
    induction hc with
    | init h0 => exact ⟨_, .init h0⟩
    | @step r c c' _ hs ih =>
      obtain ⟨h, ih⟩ := ih
      by_cases hr : r = .kernel
      · subst hr
        cases hs with | kernel w q hk => exact ⟨_, .step ih (.kernel w q h hk)⟩
      · exact ⟨h, .step ih (.keep h hr hs)⟩

end

/-- **Control.** The reader of two bits has no bound under which it comes to rest: what somebody else did
between its two reads makes it read for ever. -/
theorem reader_has_no_rest : ∀ N, ¬ Rest whenRunning reader bit N := by
  intro N h
  have r1 : Reach whenRunning reader bit ⟨.s0, false, .idle [], [.start ()]⟩ := .step (.init trivial) (.start ..)
  have r2 : Reach whenRunning reader bit ⟨.asked, false, .busy (), []⟩ := .step r1 (.kernel (r := .do ()) _ _ rfl)
  have r3 : Reach whenRunning reader bit ⟨.asked, false, .idle [], [.answer false]⟩ :=
    .step r2 (.perform (o := .inl false) _ _ (by exact ⟨rfl, rfl⟩))
  have r4 : Reach whenRunning reader bit ⟨.got false, false, .busy (), []⟩ := .step r3 (.kernel (r := .do ()) _ _ rfl)
  have r5 : Reach whenRunning reader bit ⟨.got false, true, .busy (), []⟩ :=
    .step r4 (.others _ _ _ (x := none) (by exact ⟨rfl, rfl⟩))
  have r6 : Reach whenRunning reader bit ⟨.got false, true, .idle [], [.answer true]⟩ :=
    .step r5 (.perform (o := .inl true) _ _ (by exact ⟨rfl, rfl⟩))
  have r7 : Reach whenRunning reader bit ⟨.lost, true, .busy (), []⟩ := .step r6 (.kernel (r := .do ()) _ _ rfl)
  have never : ∀ (n : Nat) (w : Bool) (q : List (Inp Unit Bool Unit)),
      ¬ EndsIn reader bit Quiescent n ⟨.lost, w, .busy (), q⟩ ∧
      ∀ a : Bool, ¬ EndsIn reader bit Quiescent n ⟨.lost, w, .idle [], .answer a :: q⟩ := by
    intro n
    induction n with
    | zero =>
      intro w q
      constructor
      · rintro (h | ⟨⟨_, h⟩, _⟩) <;> cases h
      · rintro a (h | ⟨_, h⟩) <;> cases h
    | succ n ih =>
      intro w q
      constructor
      · rintro ((h | ⟨⟨_, h⟩, _⟩) | ⟨_, h⟩)
        · cases h
        · cases h
        · exact (ih w q).2 w (h _ (quiet_busy.2 ⟨w, .inl w, by exact ⟨rfl, rfl⟩, rfl⟩))
      · rintro a ((h | ⟨_, h⟩) | ⟨_, h⟩)
        · cases h
        · cases h
        · exact (ih w q).1 (h _ (quiet_idle.2 ⟨_, _, rfl, rfl⟩))
  exact (never _ true []).1 (h _ r7)

end Spec3.Model
