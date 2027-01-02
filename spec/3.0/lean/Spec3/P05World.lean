import Spec3.P00Model
/-!
# Page 5: assumptions, W1 to W3, abstract worlds, kernels that wait, and what the claims force

`Narrows` is the old meaning of an assumption and `Assumes` the present one. Durability and publication are in
`P05Durability`.
-/
namespace Spec3.Model
variable {S W Cmd Req Ans Ext : Type}
  {listen : Pend Req Ext → Bool} {K : Kernel S Cmd Req Ans Ext} {𝒲 𝒲' : World W Req Ans Ext}

/-- `𝒲'` is `𝒲` narrowed by an assumption: some outcomes are removed, none is added. -/
structure Narrows (𝒲' 𝒲 : World W Req Ans Ext) : Prop where
  init : ∀ w, 𝒲'.init w → 𝒲.init w
  sem : ∀ w e w' o, 𝒲'.sem w e w' o → 𝒲.sem w e w' o
  others : ∀ w w' x, 𝒲'.others w w' x → 𝒲.others w w' x
  power : ∀ w w', 𝒲'.power w w' → 𝒲.power w w'

theorem Narrows.step (h : Narrows 𝒲' 𝒲) {r c c'} (hs : Step listen K 𝒲' r c c') : Step listen K 𝒲 r c c' := by
  cases hs with
  | start s w c => exact .start s w c
  | kernel w q hk => exact .kernel w q hk
  | perform s q hk => exact .perform s q (h.sem _ _ _ _ hk)
  | others s p q hk => exact .others s p q (h.others _ _ _ hk)
  | kill s w q hk => exact .kill s w q hk
  | power s p q hk => exact .power s p q (h.power _ _ hk)

/-- **W1, as written**, first half: `Reach' ⊆ Reach`. -/
theorem w1_reach (h : Narrows 𝒲' 𝒲) {c} (hr : Reach listen K 𝒲' c) : Reach listen K 𝒲 c := by
  induction hr with
  | init h0 => exact .init (h.init _ h0)
  | step _ hs ih => exact .step ih (h.step hs)

/-- `Claim_□(Inv)` -/
def Invariant (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) (Inv : Cfg S W Cmd Req Ans Ext → Prop) : Prop :=
  ∀ c, Reach listen K 𝒲 c → Inv c

/-- **W1, as written**, second half: invariants survive an assumption. -/
theorem w1_invariant (h : Narrows 𝒲' 𝒲) {Inv} (hi : Invariant listen K 𝒲 Inv) : Invariant listen K 𝒲' Inv :=
  fun c hc => hi c (w1_reach h hc)

/-- A run that ends under `𝒲` ends under a narrower world that still answers. -/
theorem Narrows.endsIn (h : Narrows 𝒲' 𝒲) (hp : ∀ w e, ∃ w' o, 𝒲'.sem w e w' o)
    {done : Cfg S W Cmd Req Ans Ext → Prop} : ∀ n c, EndsIn K 𝒲 done n c → EndsIn K 𝒲' done n c := by
  intro n
  induction n with
  | zero => intro c h; exact h
  | succ n ih =>
    rintro ⟨s, w, p, qu⟩ (h0 | ⟨⟨c', h1⟩, h2⟩)
    · exact .inl h0
    · refine .inr ⟨?_, fun c' hc' => ih _ (h2 _ (hc'.imp h.step h.step))⟩
      rcases h1 with h1 | h1
      · cases h1 with | kernel w q hk => exact ⟨_, .inl (.kernel _ _ hk)⟩
      · cases h1 with
        | perform s' q' hk => obtain ⟨w', o, h⟩ := hp w _; exact ⟨_, .inr (.perform _ _ h)⟩

/-- W1 for quiet progress, which the page does not state: it holds when the narrowed world can still
answer every request. -/
theorem w1_progress (h : Narrows 𝒲' 𝒲) (hp : ∀ w e, ∃ w' o, 𝒲'.sem w e w' o) {Goal N}
    (hc : Progress listen K 𝒲 Goal N) : Progress listen K 𝒲' Goal N := by
  exact fun c hr hoff x => h.endsIn hp _ _ (hc c (w1_reach h hr) hoff x)

def deadWorld : World Unit Unit Unit Unit where
  init := fun _ => True
  sem := fun _ _ _ _ => False
  others := fun _ _ _ => False
  power := fun _ _ => True

/-- A kernel that makes one request and ends. -/
def once : Kernel Unit Unit Unit Unit Unit where
  s0 := ()
  step := fun _ i => some ((), match i with | .start _ => .do () | _ => .exit 0)

/-- Without that condition it fails: an assumption that removes every answer destroys progress. The
check "not contradictory" of 5.3 is therefore a hypothesis of any W1 for progress. -/
theorem w1_progress_needs_answers :
    Narrows deadWorld still ∧ Progress asWritten once still (fun _ => True) 3 ∧
    ¬ Progress asWritten once deadWorld (fun _ => True) 3 := by
  refine ⟨⟨fun _ _ => trivial, fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ => trivial⟩, ?_, ?_⟩
  · intro c _ _ x
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    refine .inr ⟨⟨_, quiet_busy.2 ⟨(), .inl (), rfl, rfl⟩⟩, fun c h => ?_⟩
    obtain ⟨_, _, rfl, rfl⟩ := quiet_busy.1 h
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact ⟨trivial, trivial⟩
  · intro h
    rcases h _ (.init (w := ()) trivial) trivial () with h | ⟨_, h⟩
    · cases h.1
    · rcases h _ (quiet_idle.2 ⟨_, _, rfl, rfl⟩) with h | ⟨⟨_, h⟩, _⟩
      · cases h.1
      · obtain ⟨_, _, h, _⟩ := quiet_busy.1 h; exact h

/-- "The converse is false": an invariant of the narrowed world that the wide one breaks. -/
theorem w1_converse_false : ∃ (𝒲' 𝒲 : World Bool Unit Unit Unit) (Inv : Cfg Unit Bool Unit Unit Unit Unit → Prop),
    Narrows 𝒲' 𝒲 ∧ Invariant asWritten once 𝒲' Inv ∧ ¬ Invariant asWritten once 𝒲 Inv := by
  refine ⟨⟨(· = true), fun _ _ w' _ => w' = true, fun _ _ _ => False, fun _ w' => w' = true⟩,
    ⟨(· = true), fun _ _ w' _ => w' = true, fun _ _ _ => True, fun _ w' => w' = true⟩,
    fun c => c.w = true, ⟨fun _ h => h, fun _ _ _ _ h => h, fun _ _ _ h => h.elim, fun _ _ h => h⟩, ?_, ?_⟩
  · intro c hr
    induction hr with
    | init h => exact h
    | step _ hs ih =>
      cases hs with
      | start => exact ih
      | @kernel s i s' r _ w q h => cases r <;> exact ih
      | @perform _ _ _ o _ _ h => cases o <;> exact h
      | others _ _ _ h => exact h.elim
      | kill => exact ih
      | power _ _ _ h => exact h
  · intro h
    have := h _ (.step (c' := ⟨(), false, .off none, []⟩) (.init rfl) (.others (x := none) _ _ _ trivial))
    cases this

/-- **An assumption that leaves no starting state** passes "not contradictory" as worded (the check
speaks of reachable configurations, and there are none) and makes every invariant and every progress claim
true. -/
theorem empty_start_is_vacuous (𝒲 : World W Req Ans Ext) (Inv Goal N) :
    let 𝒲' := { 𝒲 with init := fun _ => False }
    Narrows 𝒲' 𝒲 ∧
    (∀ c, Reach listen K 𝒲' c → (∀ e, ∃ w' o, 𝒲'.sem c.w e w' o) ∧ ∃ w', 𝒲'.power c.w w') ∧
    Invariant listen K 𝒲' Inv ∧ Progress listen K 𝒲' Goal N := by
  intro 𝒲'
  have none : ∀ c, ¬ Reach listen K 𝒲' c := by
    intro c h; induction h with
    | init h => exact h
    | step _ _ ih => exact ih
  exact ⟨⟨fun _ h => h.elim, fun _ _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩,
    fun c h => (none c h).elim, fun c h => (none c h).elim, fun c h => (none c h).elim⟩

/-- What catches it is another row of 5.4, "the goal is false in some initial configuration", provided
that row is evaluated in the narrowed world. So that row has to say in which world it is read. -/
theorem goal_not_free_excludes_empty_start {Goal : Cfg S W Cmd Req Ans Ext → Prop}
    (h : ∃ w, 𝒲'.init w ∧ ¬ Goal ⟨K.s0, w, .off none, []⟩) : ∃ w, 𝒲'.init w := h.imp fun _ h => h.1

/-- **W2, as written.** -/
theorem w2 {Inv : Cfg S W Cmd Req Ans Ext → Prop} (h0 : ∀ w, 𝒲.init w → Inv ⟨K.s0, w, .off none, []⟩)
    (hs : ∀ r c c', Inv c → Step listen K 𝒲 r c c' → Inv c') : Invariant listen K 𝒲 Inv := by
  intro c hc
  induction hc with
  | init h => exact h0 _ h
  | step _ h ih => exact hs _ _ _ ih h

/-- **W3, as written**: with `step` total and a world that always answers, a running process that is not
waiting on an empty queue has a quiet step. -/
theorem w3 (hk : ∀ s i, ∃ r, K.step s i = some r) (hw : ∀ w e, ∃ w' o, 𝒲.sem w e w' o)
    (c : Cfg S W Cmd Req Ans Ext) (hp : ¬ c.p.Off) (hi : ¬ Waiting c) : ∃ c', Quiet K 𝒲 c c' := by
  obtain ⟨s, w, p, q⟩ := c
  cases p with
  | off => exact absurd trivial hp
  | idle =>
    cases q with
    | nil => exact absurd waiting_idle hi
    | cons i q => obtain ⟨⟨s', r⟩, h⟩ := hk s i; exact ⟨_, quiet_idle.2 ⟨_, _, h, rfl⟩⟩
  | busy e => obtain ⟨w', a, h⟩ := hw w e; exact ⟨_, quiet_busy.2 ⟨_, _, h, rfl⟩⟩

/-- W3 is enabledness, not progress: under its hypotheses a kernel can ask for ever. -/
theorem w3_is_not_progress : ∃ K : Kernel Unit Unit Unit Unit Unit,
    (∀ s i, ∃ r, K.step s i = some r) ∧ ∀ Goal N, ¬ Progress asWritten K still Goal N := by
  refine ⟨⟨(), fun _ _ => some ((), .do ())⟩, fun _ _ => ⟨_, rfl⟩, fun Goal N h => ?_⟩
  have never : ∀ n, (∀ q, ¬ EndsIn (⟨(), fun _ _ => some ((), .do ())⟩ : Kernel Unit Unit Unit Unit Unit) still (Exited Goal) n ⟨(), (), .busy (), q⟩) ∧
      ∀ i q, ¬ EndsIn (⟨(), fun _ _ => some ((), .do ())⟩ : Kernel Unit Unit Unit Unit Unit) still (Exited Goal) n ⟨(), (), .idle [], i :: q⟩ := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro q h; cases h.1
      · intro i q h; cases h.1
    | succ n ih =>
      constructor
      · rintro q (h | ⟨_, h⟩)
        · cases h.1
        · exact ih.2 (.answer ()) q (h _ (quiet_busy.2 ⟨(), .inl (), rfl, rfl⟩))
      · rintro i q (h | ⟨_, h⟩)
        · cases h.1
        · exact ih.1 q (h _ (quiet_idle.2 ⟨_, _, rfl, rfl⟩))
  exact (never N).2 _ _ (h _ (.init trivial) trivial ())

/-! ## 5.6: an abstract world -/

/-- The claim of 5.6: every move of the default world is matched through `β`. -/
structure Simulates {W' : Type} (β : W → W') (𝒲 : World W Req Ans Ext) (𝒜 : World W' Req Ans Ext) : Prop where
  init : ∀ w, 𝒲.init w → 𝒜.init (β w)
  sem : ∀ w e w' o, 𝒲.sem w e w' o → 𝒜.sem (β w) e (β w') o
  others : ∀ w w' x, 𝒲.others w w' x → 𝒜.others (β w) (β w') x
  power : ∀ w w', 𝒲.power w w' → 𝒜.power (β w) (β w')

/-- An invariant shown over the abstract world holds over the default one **when read through `β`**. For
an invariant `Inv` stated over the default world, `Inv♯ ∘ β ⇒ Inv` is a further hypothesis. -/
theorem abstract_world {W' : Type} {β : W → W'} {𝒜 : World W' Req Ans Ext} (h : Simulates β 𝒲 𝒜)
    {InvA : Cfg S W' Cmd Req Ans Ext → Prop} {Inv : Cfg S W Cmd Req Ans Ext → Prop}
    (hA : Invariant listen K 𝒜 InvA) (hread : ∀ s w p q, InvA ⟨s, β w, p, q⟩ → Inv ⟨s, w, p, q⟩) :
    Invariant listen K 𝒲 Inv := by
  have sim : ∀ c, Reach listen K 𝒲 c → Reach listen K 𝒜 ⟨c.s, β c.w, c.p, c.q⟩ := by
    intro c hc
    induction hc with
    | init h0 => exact .init (h.init _ h0)
    | step _ hs ih =>
      refine .step ih (r := ?_) ?_
      · exact ‹Rule›
      · cases hs with
        | start s w c => exact .start s _ c
        | @kernel s i s' r _ w q hk => cases r <;> exact .kernel _ q hk
        | @perform w e w' o s q hk => cases o <;> exact .perform s q (h.sem _ _ _ _ hk)
        | others s p q hk => exact .others s p q (h.others _ _ _ hk)
        | kill s w q hk => exact .kill s _ q hk
        | power s p q hk => exact .power s p q (h.power _ _ hk)
  exact fun c hc => hread _ _ _ _ (hA _ (sim c hc))

/-- Without that hypothesis it fails: a `β` that forgets the bit. -/
theorem abstract_world_needs_reading : ∃ (𝒲 : World Bool Unit Unit Unit) (𝒜 : World Bool Unit Unit Unit) (β : Bool → Bool),
    Simulates β 𝒲 𝒜 ∧ Invariant asWritten once 𝒜 (fun c => c.w = false) ∧
    ¬ Invariant asWritten once 𝒲 (fun c => c.w = false) := by
  refine ⟨⟨fun _ => True, fun _ _ _ _ => True, fun _ _ _ => True, fun _ _ => True⟩,
    ⟨(· = false), fun _ _ w' _ => w' = false, fun _ w' _ => w' = false, fun _ w' => w' = false⟩,
    fun _ => false, ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · apply w2
    · intro w h; exact h
    · intro r c c' ih hs
      cases hs with
      | start => exact ih
      | @kernel s i s' r _ w q h => cases r <;> exact ih
      | @perform _ _ _ o _ _ h => cases o <;> exact h
      | others _ _ _ h => exact h
      | kill => exact ih
      | power _ _ _ h => exact h
  · intro h; cases h _ (.init (w := true) trivial)

/-! ## 4.4, item 2: "a reachable configuration in which the claims force the request" -/

inductive Rq where | set | look
deriving DecidableEq

def flag : World Bool Rq Unit Unit where
  init := fun _ => True
  sem := fun w e w' o => w' = (match e with | .set => true | .look => w) ∧ o = .inl ()
  others := fun _ _ _ => False
  power := fun w w' => w' = w

/-- Sets the flag and ends. -/
def direct : Kernel Nat Unit Rq Unit Unit where
  s0 := 0
  step := fun s i => some <| match s, i with
    | 0, .start _ => (1, .do .set)
    | _, _ => (0, .exit 0)

/-- Looks first, without need; then sets the flag and ends. -/
def detour : Kernel Nat Unit Rq Unit Unit where
  s0 := 0
  step := fun s i => some <| match s, i with
    | 0, .start _ => (2, .do .look)
    | 2, _ => (1, .do .set)
    | _, _ => (0, .exit 0)

/-- **Countermodel to the grade owed for a step function.** Both kernels end within 12 steps with the flag
set, from every world. `direct` asks for `set` at one place only, and there `detour` asks for something
else: no claim with slack in its bound forces a request. -/
theorem request_not_forced :
    Progress asWritten direct flag (fun c => c.w = true) 12 ∧
    Progress asWritten detour flag (fun c => c.w = true) 12 ∧
    ∀ s i s' e, direct.step s i = some (s', .do e) → ∃ s'' e', detour.step s i = some (s'', .do e') ∧ e' ≠ e := by
  refine ⟨?_, ?_, ?_⟩
  · intro c _ _ x
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    refine .inr ⟨⟨_, quiet_busy.2 ⟨_, .inl (), ⟨rfl, rfl⟩, rfl⟩⟩, fun c h => ?_⟩
    obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact .inl ⟨trivial, rfl⟩
  · intro c _ _ x
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    refine .inr ⟨⟨_, quiet_busy.2 ⟨_, .inl (), ⟨rfl, rfl⟩, rfl⟩⟩, fun c h => ?_⟩
    obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    refine .inr ⟨⟨_, quiet_busy.2 ⟨_, .inl (), ⟨rfl, rfl⟩, rfl⟩⟩, fun c h => ?_⟩
    obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact .inl ⟨trivial, rfl⟩
  · intro s i s' e h
    unfold direct at h
    simp only [Option.some.injEq] at h
    split at h
    · cases h; exact ⟨2, .look, rfl, by decide⟩
    · cases h

/-! ## What an assumption may narrow -/

/-- A request comes to an answer: at once, or after what was left of it. -/
inductive Answers (𝒲 : World W Req Ans Ext) : W → Req → W → Ans → Prop where
  | now {w e w' a} : 𝒲.sem w e w' (.inl a) → Answers 𝒲 w e w' a
  | later {w e w1 e1 w' a} : 𝒲.sem w e w1 (.inr e1) → Answers 𝒲 w1 e1 w' a → Answers 𝒲 w e w' a

/-- **A world that says which of its answers report a failure.** The world says it, and not whoever assumes something about the
world. Not every answer is one: each request can come to an answer that is no failure, in some state. -/
structure Telling (W Req Ans Ext : Type) extends World W Req Ans Ext where
  failed : Ans → Prop
  succeeds : ∀ e, ∃ w w' a, Answers toWorld w e w' a ∧ ¬ failed a

/-- There are such worlds, over every kind of state, answer and request. -/
instance [Nonempty W] [Nonempty Ans] : Nonempty (Telling W Req Ans Ext) :=
  ⟨⟨fun _ => True, fun _ _ _ _ => True, fun _ _ _ => True, fun _ _ => True⟩, fun _ => False,
    fun _ => ⟨Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty, .now trivial, id⟩⟩

variable {𝒯 : Telling W Req Ans Ext}

/-- **An assumption.** It may take away starting states, moves of others, and answers that report a failure.
It leaves at least one starting state, every answer that is no failure, and where there is none of those an answer all the
same. It does not touch what a power loss can leave. -/
structure Assumes (𝒲' : World W Req Ans Ext) (𝒯 : Telling W Req Ans Ext) : Prop where
  init : ∀ w, 𝒲'.init w → 𝒯.init w
  init_ne : ∃ w, 𝒲'.init w
  others : ∀ w w' x, 𝒲'.others w w' x → 𝒯.others w w' x
  sem : ∀ w e w' o, 𝒲'.sem w e w' o → 𝒯.sem w e w' o
  sem_keeps : ∀ w e w' o, 𝒯.sem w e w' o → (∀ a, o = .inl a → ¬ 𝒯.failed a) → 𝒲'.sem w e w' o
  answers : ∀ w e, ∃ w' a, Answers 𝒲' w e w' a
  power : ∀ w w', 𝒲'.power w w' ↔ 𝒯.power w w'

theorem Assumes.narrows (h : Assumes 𝒲' 𝒯) : Narrows 𝒲' 𝒯.toWorld :=
  ⟨h.init, h.sem, h.others, fun w w' => (h.power w w').1⟩

theorem Assumes.sem_ne (h : Assumes 𝒲' 𝒯) (w : W) (e : Req) : ∃ w' o, 𝒲'.sem w e w' o := by
  obtain ⟨_, _, h⟩ := h.answers w e
  cases h with
  | now h => exact ⟨_, _, h⟩
  | later h _ => exact ⟨_, _, h⟩

/-- **W1**: what holds without an assumption holds with it: invariants, with or without a history, coming to
rest, and the goals. -/
theorem w1 (h : Assumes 𝒲' 𝒯) :
    (∀ Inv, Invariant listen K 𝒯.toWorld Inv → Invariant listen K 𝒲' Inv) ∧
    (∀ (Hist : Type) (F : Fold W Hist Cmd Req Ans Ext) Inv,
      InvariantH listen K 𝒯.toWorld F Inv → InvariantH listen K 𝒲' F Inv) ∧
    (∀ N, Rest listen K 𝒯.toWorld N → Rest listen K 𝒲' N) ∧
    (∀ Goal N, Goals listen K 𝒯.toWorld Goal N → Goals listen K 𝒲' Goal N) := by
  refine ⟨fun Inv hi => w1_invariant h.narrows hi, fun Hist F Inv hi c hist hr => hi c hist ?_,
    fun N hn c hc => h.narrows.endsIn h.sem_ne _ _ (hn c (w1_reach h.narrows hc)),
    fun G N hg c hc i hi => h.narrows.endsIn h.sem_ne _ _ (hg c (w1_reach h.narrows hc) i hi)⟩
  have all : ∀ p, ReachH listen K 𝒲' F p → ReachH listen K 𝒯.toWorld F p := by
    intro p hp
    induction hp with
    | init h0 => exact .init (h.init _ h0)
    | step _ hs ih =>
      cases hs with
      | kernel w q hi hk => exact .step ih (.kernel w q hi hk)
      | keep hi hr hs => exact .step ih (.keep hi hr (h.narrows.step hs))
  exact all _ hr

/-- An assumption cannot empty a claim: there is a reachable configuration, and every power loss of the wide
world is still there. -/
theorem assumption_is_not_empty (h : Assumes 𝒲' 𝒯) :
    (∃ c, Reach listen K 𝒲' c) ∧
    ∀ c c', Step listen K 𝒯.toWorld .power c c' → Step listen K 𝒲' .power c c' := by
  obtain ⟨w, hw⟩ := h.init_ne
  refine ⟨⟨_, .init hw⟩, fun c c' hs => ?_⟩
  cases hs with | power s p q hp => exact .power s p q ((h.power _ _).2 hp)

/-- **Every answer that is no failure is still there**, from every state, however many moves it takes; so each request still has
one. -/
theorem assumption_keeps_answers (h : Assumes 𝒲' 𝒯) :
    (∀ w e w' a, Answers 𝒯.toWorld w e w' a → ¬ 𝒯.failed a → Answers 𝒲' w e w' a) ∧
    ∀ e, ∃ w w' a, Answers 𝒲' w e w' a ∧ ¬ 𝒯.failed a := by
  have keeps : ∀ w e w' a, Answers 𝒯.toWorld w e w' a → ¬ 𝒯.failed a → Answers 𝒲' w e w' a := by
    intro w e w' a ha hf
    induction ha with
    | now hs => exact .now (h.sem_keeps _ _ _ _ hs fun _ he => by cases he; exact hf)
    | later hs _ ih => exact .later (h.sem_keeps _ _ _ _ hs fun _ he => nomatch he) (ih hf)
  refine ⟨keeps, fun e => ?_⟩
  obtain ⟨w, w', a, ha, hf⟩ := 𝒯.succeeds e
  exact ⟨w, w', a, keeps _ _ _ _ ha hf, hf⟩

/-- **Wrong**: an assumption that leaves no starting state. -/
def withoutStart (𝒲 : World W Req Ans Ext) : World W Req Ans Ext := { 𝒲 with init := fun _ => False }

/-- The world without a starting state is no longer an assumption. -/
theorem empty_start_rejected (𝒯 : Telling W Req Ans Ext) : ¬ Assumes (withoutStart 𝒯.toWorld) 𝒯 := fun h => h.init_ne.elim fun _ h => h

/-- **Wrong**: an assumption after which no request has an answer, only ever something that is left of it. -/
def withoutAnswers (𝒲 : World W Req Ans Ext) : World W Req Ans Ext :=
  { 𝒲 with sem := fun w e w' o => 𝒲.sem w e w' o ∧ ∀ a, o ≠ .inl a }

theorem withoutAnswers_has_none {w e w' a} : ¬ Answers (withoutAnswers 𝒲) w e w' a := by
  intro h
  induction h with
  | now h => exact h.2 _ rfl
  | later _ _ ih => exact ih

/-- **Rejected** for every world that has a state and a request, whatever that world calls a failure. -/
theorem no_answers_rejected (𝒯 : Telling W Req Ans Ext) (w : W) (e : Req) : ¬ Assumes (withoutAnswers 𝒯.toWorld) 𝒯 := by
  intro h
  obtain ⟨_, _, h⟩ := h.answers w e
  exact withoutAnswers_has_none h

/-- The old form of an assumption: whoever states it says what a failure is, and something left of a request is enough of an
answer. -/
structure AssumesAsWritten (failed : Ans → Prop) (𝒲' 𝒲 : World W Req Ans Ext) : Prop where
  init : ∀ w, 𝒲'.init w → 𝒲.init w
  init_ne : ∃ w, 𝒲'.init w
  others : ∀ w w' x, 𝒲'.others w w' x → 𝒲.others w w' x
  sem : ∀ w e w' o, 𝒲'.sem w e w' o → 𝒲.sem w e w' o
  sem_keeps : ∀ w e w' o, 𝒲.sem w e w' o → (∀ a, o = .inl a → ¬ failed a) → 𝒲'.sem w e w' o
  sem_ne : ∀ w e, ∃ w' o, 𝒲'.sem w e w' o
  power : ∀ w w', 𝒲'.power w w' ↔ 𝒲.power w w'

/-- A world whose one request is answered at once or has something left, and no answer is a failure. -/
def inMoves : Telling Unit Unit Bool Unit where
  init := fun _ => True
  sem := fun _ _ _ _ => True
  others := fun _ _ _ => False
  power := fun _ _ => True
  failed := fun _ => False
  succeeds := fun _ => ⟨(), (), true, .now trivial, id⟩

/-- **Countermodel to the old form**: it accepts the world in which no request has an answer. -/
theorem assumed_without_answers :
    AssumesAsWritten (fun _ => True) (withoutAnswers inMoves.toWorld) inMoves.toWorld ∧
    ¬ ∃ w e w' a, Answers (withoutAnswers inMoves.toWorld) w e w' a :=
  ⟨⟨fun _ h => h, ⟨(), trivial⟩, fun _ _ _ h => h, fun _ _ _ _ h => h.1,
    fun _ _ _ _ h hn => ⟨h, fun a ha => hn a ha trivial⟩, fun _ _ => ⟨(), .inr (), trivial, fun _ h => nomatch h⟩, fun _ _ => .rfl⟩,
    fun ⟨_, _, _, _, h⟩ => withoutAnswers_has_none h⟩

/-- **W2 with a history.** -/
theorem w2_history {Hist : Type} {F : Fold W Hist Cmd Req Ans Ext} {Inv : Cfg S W Cmd Req Ans Ext → Hist → Prop}
    (h0 : ∀ w, 𝒲.init w → Inv ⟨K.s0, w, .off none, []⟩ (F.first w))
    (hs : ∀ r c h c' h', Inv c h → StepH listen K 𝒲 F r (c, h) (c', h') → Inv c' h') :
    InvariantH listen K 𝒲 F Inv := by
  have : ∀ p, ReachH listen K 𝒲 F p → Inv p.1 p.2 := by
    intro p hp
    induction hp with
    | init h => exact h0 _ h
    | step _ h ih => exact hs _ _ _ _ _ ih h
  exact fun c h hr => this _ hr

/-! ## Kernels that wait -/

/-- The wait that the process is in asks for the event `x`. This is read off the request to wait, so a kernel cannot
be said to await what it did not ask for. -/
def Awaits (c : Cfg S W Cmd Req Ans Ext) (x : Ext) : Prop := ∃ asks, c.p = .idle asks ∧ x ∈ asks

/-- What is owed for a kernel that can wait, besides its invariants, **without** the claim `Carried` below. `user`
and `tick` say which events are the user's and the clock's. -/
structure WaitingClaims (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Inp Cmd Ans Ext → Cfg S W Cmd Req Ans Ext → Prop)
    (N : Cfg S W Cmd Req Ans Ext → Nat) (user tick : Ext → Prop) (quit : Ext) : Prop where
  rest : Rest listen K 𝒲 N
  goals : Goals listen K 𝒲 Goal N
  /-- every wait asks for a stated event, and that event ends the process -/
  quits : ∀ c, Reach listen K 𝒲 c → Waiting c → Awaits c quit ∧
    EndsIn K 𝒲 (fun c' => c'.p.Off) (N (given K c (.ext quit))) (given K c (.ext quit))
  /-- the goal is not free, for a command and for an event -/
  start_not_free : ∃ c x, NotFree listen K.s0 𝒲 Goal c (.start x)
  event_not_free : ∃ c x, NotFree listen K.s0 𝒲 Goal c (.ext x)
  /-- a wait asks for an event, and if not the user's then for a deadline -/
  named : ∀ c, Reach listen K 𝒲 c → Waiting c → ∃ x, Awaits c x ∧ (user x ∨ tick x)
  /-- what a wait asks for does something -/
  heard : ∀ c asks, Reach listen K 𝒲 c → Waiting c → c.p = .idle asks → ∀ x ∈ asks,
    K.step c.s (.ext x) ≠ some (c.s, .wait asks)

section Carried
variable {Hist G : Type} {F : Fold W Hist Cmd Req Ans Ext}

/-- Quiet steps, with the history. -/
inductive RunH (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) (F : Fold W Hist Cmd Req Ans Ext) :
    Cfg S W Cmd Req Ans Ext × Hist → Cfg S W Cmd Req Ans Ext × Hist → Prop where
  | refl (p) : RunH K 𝒲 F p p
  | step {r p p' p''} : r = .kernel ∨ r = .perform → StepH whenRunning K 𝒲 F r p p' → RunH K 𝒲 F p' p'' →
      RunH K 𝒲 F p p''

/-- The event `x` comes to a wait, nobody else moves, and the kernel has come to rest again. -/
def Round (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) (F : Fold W Hist Cmd Req Ans Ext) (x : Ext)
    (p p' : Cfg S W Cmd Req Ans Ext × Hist) : Prop :=
  Waiting p.1 ∧ RunH K 𝒲 F (given K p.1 (.ext x), p.2) p' ∧ Quiescent p'.1

/-- What is begun is carried on **by every event that it needs, should that event come**. `Owes h g`: by the history,
`g` was taken on, and is neither finished nor cancelled. `g` is a command, or an obligation: a value that has to be
finished. `For s g x`: a wait in state `s` expects `x` in order to go on with `g`. `rank` says how many such events
are still needed. -/
structure Advances (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (F : Fold W Hist Cmd Req Ans Ext) (Owes : Hist → G → Prop) (cancels : Ext → Prop) (For : S → G → Ext → Prop)
    (rank : Cfg S W Cmd Req Ans Ext → Hist → G → Nat) : Prop where
  /-- a wait with something owed expects an event for it, and that event is not the one that cancels -/
  held : ∀ c h, ReachH listen K 𝒲 F (c, h) → Waiting c → ∀ g, Owes h g → ∃ x, For c.s g x ∧ ¬ cancels x
  /-- that event finishes it, or brings it nearer -/
  nearer : ∀ c h, ReachH listen K 𝒲 F (c, h) → ∀ g x c' h', For c.s g x → ¬ cancels x → Round K 𝒲 F x (c, h) (c', h') →
    Owes h g → Owes h' g → Waiting c' ∧ rank c' h' g < rank c h g
  /-- no other event moves it away -/
  kept : ∀ c h, ReachH listen K 𝒲 F (c, h) → ∀ g x c' h', ¬ cancels x → Round K 𝒲 F x (c, h) (c', h') →
    Owes h g → Owes h' g → Waiting c' ∧ rank c' h' g ≤ rank c h g
  /-- success is not reported while something is owed -/
  ends : ∀ s w asks i q h s', ReachH listen K 𝒲 F (⟨s, w, .idle asks, i :: q⟩, h) → K.step s i = some (s', .exit 0) →
    ∀ g, ¬ Owes (F.told h i (.exit 0)) g

/-- **What is begun is carried to its end**: and every event that it needs is one that the wait asks for. -/
structure Carried (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (F : Fold W Hist Cmd Req Ans Ext) (Owes : Hist → G → Prop) (cancels : Ext → Prop) (For : S → G → Ext → Prop)
    (rank : Cfg S W Cmd Req Ans Ext → Hist → G → Nat) : Prop
    extends Advances listen K 𝒲 F Owes cancels For rank where
  awaited : ∀ c h, ReachH listen K 𝒲 F (c, h) → Waiting c → ∀ g x, Owes h g → For c.s g x → Awaits c x

/-- Rounds from `p` to `p'` in which nothing is cancelled and `g` stays owed; `n` of the events were for `g`. -/
inductive Rounds (listen : Pend Req Ext → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (F : Fold W Hist Cmd Req Ans Ext) (Owes : Hist → G → Prop) (cancels : Ext → Prop) (For : S → G → Ext → Prop) (g : G) :
    Nat → Cfg S W Cmd Req Ans Ext × Hist → Cfg S W Cmd Req Ans Ext × Hist → Prop where
  | nil {p} : Owes p.2 g → Rounds listen K 𝒲 F Owes cancels For g 0 p p
  | expected {n p p' p'' x} : Rounds listen K 𝒲 F Owes cancels For g n p p' → ReachH listen K 𝒲 F p' →
      For p'.1.s g x → ¬ cancels x → Round K 𝒲 F x p' p'' → Owes p''.2 g →
      Rounds listen K 𝒲 F Owes cancels For g (n + 1) p p''
  | other {n p p' p'' x} : Rounds listen K 𝒲 F Owes cancels For g n p p' → ReachH listen K 𝒲 F p' →
      ¬ cancels x → Round K 𝒲 F x p' p'' → Owes p''.2 g → Rounds listen K 𝒲 F Owes cancels For g n p p''

theorem Rounds.owes {Owes : Hist → G → Prop} {cancels For g n p p'}
    (h : Rounds listen K 𝒲 F Owes cancels For g n p p') : Owes p'.2 g := by cases h <;> assumption

/-- While `g` is still owed, no more of its events have come than its rank said. -/
theorem carried_is_finished {Owes : Hist → G → Prop} {cancels For rank}
    (hc : Carried listen K 𝒲 F Owes cancels For rank) {g n p p'}
    (h : Rounds listen K 𝒲 F Owes cancels For g n p p') : rank p'.1 p'.2 g + n ≤ rank p.1 p.2 g := by
  induction h with
  | nil => exact Nat.le_refl _
  | expected h hr hf hx hd ho ih => have := (hc.nearer _ _ hr _ _ _ _ hf hx hd h.owes ho).2; omega
  | other h hr hx hd ho ih => have := (hc.kept _ _ hr _ _ _ _ hx hd h.owes ho).2; omega

/-- **The delivery that progress needs.** `p` are the configurations in which the kernel rests, one after the other,
and `x n` is the event that comes to `p n`. Again and again, while `g` is owed, an event comes that the wait asks for
and that `g` needs. Nobody promises it: it is a condition on the user, the clock and the other programs. -/
def Delivers (Owes : Hist → G → Prop) (For : S → G → Ext → Prop) (g : G) (p : Nat → Cfg S W Cmd Req Ans Ext × Hist)
    (x : Nat → Ext) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ (Owes (p m).2 g → Awaits (p m).1 (x m) ∧ For (p m).1.s g (x m))

/-- **Finished, if what was asked for is delivered**, and nobody cancels. -/
theorem carried_finishes {Owes : Hist → G → Prop} {cancels For rank}
    (hc : Carried listen K 𝒲 F Owes cancels For rank) {g} {p : Nat → Cfg S W Cmd Req Ans Ext × Hist} {x : Nat → Ext}
    (hr : ∀ n, ReachH listen K 𝒲 F (p n))
    (hx : ∀ n, Owes (p n).2 g → ¬ cancels (x n) ∧ Round K 𝒲 F (x n) (p n) (p (n + 1)))
    (hd : Delivers Owes For g p x) : ∃ n, ¬ Owes (p n).2 g := by
  refine Classical.byContradiction fun hn => ?_
  have owed : ∀ n, Owes (p n).2 g := fun n => Classical.byContradiction fun h => hn ⟨n, h⟩
  have le : ∀ n k, rank (p (n + k)).1 (p (n + k)).2 g ≤ rank (p n).1 (p n).2 g := by
    intro n k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      obtain ⟨h1, h2⟩ := hx (n + k) (owed _)
      exact Nat.le_trans (hc.kept _ _ (hr (n + k)) _ _ _ _ h1 h2 (owed _) (owed (n + k + 1))).2 ih
  have down : ∀ r n, rank (p n).1 (p n).2 g ≤ r → False := by
    intro r
    induction r with
    | zero =>
      intro n h
      obtain ⟨m, hm, ho⟩ := hd n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      have := (hc.nearer _ _ (hr _) _ _ _ _ (ho (owed _)).2 (hx _ (owed _)).1 (hx _ (owed _)).2 (owed _) (owed _)).2
      have := le n k; omega
    | succ r ih =>
      intro n h
      obtain ⟨m, hm, ho⟩ := hd n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      have := (hc.nearer _ _ (hr _) _ _ _ _ (ho (owed _)).2 (hx _ (owed _)).1 (hx _ (owed _)).2 (owed _) (owed _)).2
      have := le n k
      exact ih (n + k + 1) (by omega)
  exact down _ 0 (Nat.le_refl _)

/-- A wait that an expected event leads back to itself, with the same thing owed, is no carrying, whatever
the rank. -/
theorem handed_back_rejected {Owes : Hist → G → Prop} {cancels : Ext → Prop} {c h g}
    (hr : ReachH listen K 𝒲 F (c, h)) (hw : Waiting c) (ho : Owes h g)
    (hb : ∀ x, ¬ cancels x → Round K 𝒲 F x (c, h) (c, h)) (For rank) :
    ¬ Carried listen K 𝒲 F Owes cancels For rank := by
  intro hc
  obtain ⟨x, hf, hx⟩ := hc.held c h hr hw g ho
  exact absurd (hc.nearer c h hr g x c h hf hx (hb x hx) ho ho).2 (Nat.lt_irrefl _)

theorem runH_idle {s w asks i q h p' s' r} (hk : K.step s i = some (s', r))
    (hr : RunH K 𝒲 F (⟨s, w, .idle asks, i :: q⟩, h) p') (hq : Quiescent p'.1) :
    RunH K 𝒲 F (after s' w r q, F.told h i r) p' := by
  cases hr with
  | refl => rcases hq with hq | ⟨_, hq⟩; exact hq.elim; cases hq
  | step hr hs hp =>
    cases hs with
    | kernel w q h hk' => rw [hk] at hk'; cases hk'; exact hp
    | keep h hn hs => rcases hr with rfl | rfl; exact absurd rfl hn; cases hs

theorem runH_busy {s w e q h p'} (hr : RunH K 𝒲 F (⟨s, w, .busy e, q⟩, h) p') (hq : Quiescent p'.1) :
    ∃ w' o, 𝒲.sem w e w' o ∧ RunH K 𝒲 F (landed s w' o q, h) p' := by
  cases hr with
  | refl => rcases hq with hq | ⟨⟨_, hq⟩, _⟩; exact hq.elim; cases hq
  | step hr hs hp =>
    cases hs with
    | keep h hn hs =>
      rcases hr with rfl | rfl
      · exact absurd rfl hn
      · cases hs with | perform s q h => exact ⟨_, _, h, hp⟩

theorem runH_rest {p p'} (hr : RunH K 𝒲 F p p') (hq : Quiescent p.1) : p' = p := by
  cases hr with
  | refl => rfl
  | @step r p1 p2 p3 hr hs _ =>
    have : Quiet K 𝒲 p.1 p2.1 := by
      cases hs with
      | kernel w q h hk => exact .inl (.kernel w q hk)
      | keep h hn hs =>
        rcases hr with rfl | rfl
        · exact absurd rfl hn
        · cases hs with | perform s q h => exact .inr (.perform s q h)
    exact absurd this (quiescent_stops hq)

end Carried

/-! ### A command that one interference leaves unfinished

The kernel reads a bit twice. If both answers agree it finishes its command and waits for the user. If they
differ, because somebody else moved between the reads, it waits. With `retry` it then starts again at the next
tick; without, it waits for the user to quit, and the command stays unfinished for ever. Every wait asks for `quit`,
and that one also for the events in `also`. -/

inductive Ps where | s0 | asked | got (b : Bool) | working | resting | gaveUp
deriving DecidableEq
inductive Look where | look | finish
deriving DecidableEq
inductive Ev where | quit | tick | key
deriving DecidableEq

def asksIn (also : List Ev) : Ps → List Ev
  | .gaveUp => .quit :: also
  | _ => [.quit]

def patient (retry : Bool) (also : List Ev) : Kernel Ps Unit Look Bool Ev where
  s0 := .s0
  step := fun s i => some <| match s, i with
    | _, .start _ => (.asked, .do .look)
    | s, .ext .quit => (s, .exit 0)
    | .gaveUp, .ext .tick => if retry then (.asked, .do .look) else (.gaveUp, .wait (asksIn also .gaveUp))
    | s, .ext _ => (s, .wait (asksIn also s))
    | .asked, .answer b => (.got b, .do .look)
    | .got b, .answer b' => if b = b' then (.working, .do .finish) else (.gaveUp, .wait (asksIn also .gaveUp))
    | .working, .answer _ => (.resting, .wait (asksIn also .resting))
    | s, .answer _ => (s, .exit 1)

/-- The bit, which others can change, and whether the command was finished. -/
def shared : World (Bool × Bool) Look Bool Ev where
  init := fun w => w.2 = false
  sem := fun w e w' o => match e with
    | .look => w' = w ∧ o = .inl w.1
    | .finish => w' = (w.1, true) ∧ o = .inl true
  others := fun w w' x => (w' = (!w.1, w.2) ∧ x = none) ∨ (w' = w ∧ x ≠ none)
  power := fun w w' => w' = w

/-- A command is to be finished; the event `quit` ends the process. -/
def patientGoal (_ : Cfg Ps (Bool × Bool) Unit Look Bool Ev) (i : Inp Unit Bool Ev)
    (c' : Cfg Ps (Bool × Bool) Unit Look Bool Ev) : Prop :=
  match i with | .start _ => c'.w.2 = true | .ext .quit => c'.p.Off | _ => True

def weight : Inp Unit Bool Ev → Nat | .answer _ => 1 | _ => 10
def cost : Ps → Nat | .asked => 6 | .got _ => 3 | .working => 1 | _ => 0
def patientBound (c : Cfg Ps (Bool × Bool) Unit Look Bool Ev) : Nat :=
  match c.p with
  | .off _ => 0
  | .idle _ => cost c.s + (c.q.map weight).sum
  | .busy _ => cost c.s + 2 + (c.q.map weight).sum

theorem shared_answers (w e) : ∃ w' o, shared.sem w e w' o := by cases e <;> exact ⟨_, _, rfl, rfl⟩

theorem patient_rests (retry also) : Rest whenRunning (patient retry also) shared patientBound := by
  refine rest_by_measure (fun _ _ => ⟨_, rfl⟩) shared_answers _ ?_
  rintro ⟨s, w, p, q⟩ c' _ hq
  cases p with
  | off => exact absurd hq quiet_off
  | busy e =>
    obtain ⟨w', o, h, rfl⟩ := quiet_busy.1 hq
    cases e <;> obtain ⟨rfl, rfl⟩ := h <;> simp [landed, patientBound, weight] <;> omega
  | idle =>
    cases q with
    | nil => exact absurd hq quiet_waiting
    | cons i q =>
      obtain ⟨s', r, h, rfl⟩ := quiet_idle.1 hq
      simp only [patient, Option.some.injEq] at h
      split at h <;> (try split at h) <;> cases h <;> simp [after, patientBound, weight, cost] <;> omega

/-- From its first request, in a quiet world, the kernel finishes its command and waits. -/
theorem patient_finishes (retry also w) {done : Cfg Ps (Bool × Bool) Unit Look Bool Ev → Prop}
    (hd : done ⟨.resting, (w.1, true), .idle [.quit], []⟩) :
    EndsIn (patient retry also) shared done 6 ⟨.asked, w, .busy .look, []⟩ := by
  obtain ⟨b, f⟩ := w
  refine .inr ⟨quiet_perform (o := .inl b) (by exact ⟨rfl, rfl⟩), fun c h => ?_⟩
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
  refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
  obtain rfl := quiet_idle_eq rfl h
  refine .inr ⟨quiet_perform (o := .inl b) (by exact ⟨rfl, rfl⟩), fun c h => ?_⟩
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
  have hk : (patient retry also).step (.got b) (.answer b) = some (.working, .do .finish) := by simp [patient]
  refine .inr ⟨quiet_kernel hk, fun c h => ?_⟩
  obtain rfl := quiet_idle_eq hk h
  refine .inr ⟨quiet_perform (o := .inl true) (by exact ⟨rfl, rfl⟩), fun c h => ?_⟩
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
  refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
  obtain rfl := quiet_idle_eq rfl h
  exact hd

theorem patient_goals (retry also) : Goals whenRunning (patient retry also) shared patientGoal (fun _ => 7) := by
  rintro ⟨s, w, p, q⟩ _ i hi
  cases i with
  | answer => exact hi.elim
  | start x =>
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact patient_finishes retry also w ⟨.inr waiting_idle, rfl⟩
  | ext x =>
    obtain ⟨⟨asks, rfl⟩, rfl⟩ := hi
    cases x with
    | quit =>
      refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
      obtain rfl := quiet_idle_eq (s' := s) (r := .exit 0) (by cases s <;> rfl) h
      exact .inl ⟨.inl trivial, trivial⟩
    | key =>
      refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
      obtain rfl := quiet_idle_eq (s' := s) (r := .wait (asksIn also s)) (by cases s <;> rfl) h
      exact .inl ⟨.inr waiting_idle, trivial⟩
    | tick =>
      refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
      by_cases hs : s = .gaveUp ∧ retry = true
      · obtain ⟨rfl, rfl⟩ := hs
        obtain rfl := quiet_idle_eq rfl h
        exact patient_finishes true also w ⟨.inr waiting_idle, trivial⟩
      · obtain rfl := quiet_idle_eq (s' := s) (r := .wait (asksIn also s))
          (by cases s <;> cases retry <;> simp_all [patient]) h
        exact .inl ⟨.inr waiting_idle, trivial⟩

/-- What the wait of this kernel asks for, in each state. -/
theorem patient_asks {retry also c} (hc : Reach whenRunning (patient retry also) shared c) (hw : Waiting c) :
    c.p = .idle (asksIn also c.s) := by
  have inv : Invariant whenRunning (patient retry also) shared fun c =>
      ∀ asks, c.p = .idle asks → c.q = [] → asks = asksIn also c.s := by
    refine w2 (fun _ _ _ h => nomatch h) ?_
    rintro r ⟨s, w, p, q⟩ c' ih hs asks hp hq
    cases hs with
    | start => cases hq
    | kernel _ q hk =>
      simp only [patient, Option.some.injEq] at hk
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
  rw [hp, inv c hc asks hp hq]

/-- The claims about a kernel that waits hold of every version in which the wait for another try asks for nothing
that does not help. -/
theorem patient_waiting_claims {retry also} (h : ∀ x ∈ also, x = .tick ∧ retry = true) :
    WaitingClaims whenRunning (patient retry also) shared patientGoal (fun c => patientBound c + 7)
      (fun x => x = .quit) (fun x => x = .tick) .quit := by
  have quits : ∀ c, Reach whenRunning (patient retry also) shared c → Waiting c → Awaits c .quit := fun c hc hw =>
    ⟨_, patient_asks hc hw, by cases c.s <;> simp [asksIn]⟩
  refine ⟨fun c hc => endsIn_mono (patient_rests retry also c hc) (by omega),
    fun c hc i hi => endsIn_mono (patient_goals retry also c hc i hi) (by show 7 ≤ _; omega), ?_, ?_, ?_, ?_, ?_⟩
  · rintro c hc hw
    refine ⟨quits c hc hw, ?_⟩
    obtain ⟨s, w, p, q⟩ := c
    obtain ⟨⟨asks, rfl⟩, rfl⟩ := hw
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq (s' := s) (r := .exit 0) (by cases s <;> rfl) h
    exact endsIn_mono (n := 0) trivial (Nat.zero_le _)
  · exact ⟨⟨.s0, (false, false), .off none, []⟩, (), .init (w := (false, false)) rfl, trivial, by simp [patientGoal, given]⟩
  · refine ⟨⟨.s0, (false, false), .idle [], []⟩, .quit, ?_, waiting_idle, by simp [patientGoal]⟩
    exact .step (.step (.init (w := (false, false)) rfl) (.start _ _ ())) (.kernel (r := .wait []) _ _ rfl)
  · exact fun c hc hw => ⟨.quit, quits c hc hw, .inl rfl⟩
  · rintro c asks hc hw hp x hx hk
    rw [patient_asks hc hw] at hp
    cases hp
    obtain ⟨s, w, p, q⟩ := c
    simp only at hx hk
    cases s <;> simp only [asksIn, List.mem_cons, List.not_mem_nil, or_false] at hx
    case gaveUp =>
      rcases hx with rfl | hx
      · cases hk
      · obtain ⟨rfl, rfl⟩ := h x hx; cases hk
    all_goals subst hx; cases hk

/-- **Control: the claims without `Carried` accept the kernel that gives up.** -/
theorem giving_up_meets_the_other_claims :
    WaitingClaims whenRunning (patient false []) shared patientGoal (fun c => patientBound c + 7)
      (fun x => x = .quit) (fun x => x = .tick) .quit := patient_waiting_claims (by simp)

/-- The history of the one command: taken on, its last request made, or nothing owed. Quitting cancels it. -/
inductive Job where | free | owed | closing
deriving DecidableEq

def jobs : Fold (Bool × Bool) Job Unit Look Bool Ev where
  first := fun _ => .free
  told := fun h i r => match i, r with
    | .start _, _ => .owed
    | .ext .quit, _ => .free
    | _, .do .finish => .closing
    | .answer _, _ => if h = .closing then .free else h
    | _, _ => h

def Unfinished (h : Job) (_ : Unit) : Prop := h ≠ .free

/-- One move of somebody else between the two reads leads to a wait with the command owed. -/
theorem gives_up_reached (retry also) : ReachH whenRunning (patient retry also) shared jobs
    (⟨.gaveUp, (true, false), .idle (.quit :: also), []⟩, .owed) := by
  have r0 : ReachH whenRunning (patient retry also) shared jobs (⟨.s0, (false, false), .off none, []⟩, .free) := .init rfl
  have r1 := ReachH.step r0 (.keep _ (by decide) (.start _ _ ()))
  have r2 := ReachH.step r1 (.kernel (s' := .asked) (r := .do .look) _ _ _ rfl)
  have r3 := ReachH.step r2 (.keep _ (by decide) (.perform (w' := (false, false)) (o := .inl false) _ _ (by exact ⟨rfl, rfl⟩)))
  have r4 := ReachH.step r3 (.kernel (s' := .got false) (r := .do .look) _ _ _ rfl)
  have r5 := ReachH.step r4 (.keep _ (by decide) (.others (w' := (true, false)) (x := none) _ _ _ (.inl ⟨rfl, rfl⟩)))
  have r6 := ReachH.step r5 (.keep _ (by decide) (.perform (w' := (true, false)) (o := .inl true) _ _ (by exact ⟨rfl, rfl⟩)))
  exact .step r6 (.kernel (s' := Ps.gaveUp) (r := .wait (.quit :: also)) _ _ _ rfl)

/-- **`Carried` rejects it**, whatever events it names and whatever the rank. -/
theorem giving_up_rejected (For rank) :
    ¬ Carried whenRunning (patient false []) shared jobs Unfinished (· = .quit) For rank := by
  refine handed_back_rejected (gives_up_reached false []) waiting_idle (g := ()) (by simp [Unfinished]) ?_ For rank
  intro x hx
  cases x with
  | quit => exact absurd rfl hx
  | _ =>
    exact ⟨waiting_idle, .step (.inl rfl) (.kernel (s' := .gaveUp) (r := .wait [.quit]) _ _ _ rfl) (.refl _), .inr waiting_idle⟩

def startsNext : List (Inp Cmd Ans Ext) → Bool | .start _ :: _ => true | _ => false
def answersNext : List (Inp Cmd Ans Ext) → Bool | .answer _ :: _ => true | _ => false

theorem startsNext_append {q l : List (Inp Cmd Ans Ext)} (h : startsNext q = true) : startsNext (q ++ l) = true := by
  cases q with
  | nil => cases h
  | cons i q => cases i <;> first | rfl | cases h
theorem answersNext_append {q l : List (Inp Cmd Ans Ext)} (h : answersNext q = true) : answersNext (q ++ l) = true := by
  cases q with
  | nil => cases h
  | cons i q => cases i <;> first | rfl | cases h

/-- The kernel that tries again is carried on by the next tick, whether its wait asks for ticks or not. -/
theorem trying_again_advances (also) : Advances whenRunning (patient true also) shared jobs Unfinished (· = .quit)
    (fun (s : Ps) _ x => s = .gaveUp ∧ x = .tick) (fun _ _ _ => 0) := by
  have inv : InvariantH whenRunning (patient true also) shared jobs fun c h => c.p.Off ∨ match c.s with
      | .s0 => (∃ l, c.p = .idle l) ∧ startsNext c.q = true
      | .asked | .got _ => (∃ l, c.p = .idle l) → answersNext c.q = true
      | .working => h = .closing ∧ ((∃ l, c.p = .idle l) → answersNext c.q = true)
      | .resting => (∃ l, c.p = .idle l) ∧ h = .free
      | .gaveUp => ∃ l, c.p = .idle l := by
    refine w2_history (fun _ _ => .inl trivial) ?_
    rintro r ⟨s, w, p, q⟩ h c' h' ih hs
    cases hs with
    | @kernel _ i s' r _ _ q _ hk =>
      cases s <;> cases i <;> simp only [patient, Option.some.injEq] at hk <;>
        (try split at hk) <;> (try split at hk) <;> cases hk <;>
        (try simp only [startsNext, answersNext, Bool.false_eq_true, and_false, imp_false] at ih) <;>
        (try simp [after, jobs, answersNext]) <;> (try simp_all)
    | keep _ hn hs =>
      cases hs with
      | start => exact .inr ⟨⟨_, rfl⟩, rfl⟩
      | kernel => exact absurd rfl hn
      | @perform _ e _ o _ _ hs =>
        cases e <;> obtain ⟨rfl, rfl⟩ := hs <;> cases s <;> simp_all [landed, answersNext]
      | @others _ _ x _ _ _ hs =>
        cases p with
        | off => exact .inl trivial
        | busy e => cases s <;> simp_all
        | idle => cases s <;> cases x <;> simp_all [enqueue, whenRunning, startsNext_append, answersNext_append]
      | kill => exact .inl trivial
      | power => exact .inl trivial
  have waits : ∀ c h, ReachH whenRunning (patient true also) shared jobs (c, h) → Waiting c → Unfinished h () →
      c.s = .gaveUp := by
    rintro ⟨s, w, p, q⟩ h hr ⟨⟨l, hp⟩, hq⟩ ho
    have := inv _ _ hr
    simp only at hp hq; subst hp hq
    cases s <;> simp_all [Unfinished, startsNext, answersNext]
  have ticked : ∀ w l h c' h', RunH (patient true also) shared jobs (⟨.gaveUp, w, .idle l, [.ext .tick]⟩, h) (c', h') →
      Quiescent c' → ¬ Unfinished h' () := by
    rintro ⟨b, f⟩ l h c' h' hr hq
    have hr := runH_idle (s' := .asked) (r := .do .look) rfl hr hq
    obtain ⟨_, _, ⟨rfl, rfl⟩, hr⟩ := runH_busy hr hq
    have hr := runH_idle (s' := .got b) (r := .do .look) rfl hr hq
    obtain ⟨_, _, ⟨rfl, rfl⟩, hr⟩ := runH_busy hr hq
    have hr := runH_idle (s' := .working) (r := .do .finish) (by simp [patient]) hr hq
    obtain ⟨_, _, ⟨rfl, rfl⟩, hr⟩ := runH_busy hr hq
    have hr := runH_idle (s' := .resting) (r := .wait [.quit]) rfl hr hq
    have := runH_rest hr (.inr waiting_idle)
    cases this
    simp [Unfinished, jobs]
  have round : ∀ c h, ReachH whenRunning (patient true also) shared jobs (c, h) → ∀ x c' h', x ≠ Ev.quit →
      Round (patient true also) shared jobs x (c, h) (c', h') → Unfinished h () → Unfinished h' () →
      x = .key ∧ Waiting c' := by
    rintro ⟨s, w, p, q⟩ h hr x c' h' hx ⟨hw, hd, hq⟩ ho ho'
    obtain rfl : s = .gaveUp := waits _ _ hr hw ho
    obtain ⟨⟨l, rfl⟩, rfl⟩ := hw
    cases x with
    | quit => exact absurd rfl hx
    | tick => exact absurd ho' (ticked _ _ _ _ _ hd hq)
    | key =>
      have := runH_rest (runH_idle (s' := .gaveUp) (r := .wait (asksIn also .gaveUp)) rfl hd hq) (.inr waiting_idle)
      cases this
      exact ⟨rfl, waiting_idle⟩
  refine ⟨fun c h hr hw g ho => ⟨.tick, ⟨waits c h hr hw ho, rfl⟩, by simp⟩, ?_,
    fun c h hr g x c' h' hx hd ho ho' => ⟨(round c h hr x c' h' hx hd ho ho').2, Nat.le_refl _⟩, ?_⟩
  · rintro c h hr g x c' h' ⟨_, rfl⟩ hx hd ho ho'
    cases (round c h hr _ c' h' hx hd ho ho').1
  intro s w asks i q h s' _ hk g
  simp only [patient, Option.some.injEq] at hk
  split at hk <;> (try split at hk) <;> cases hk
  simp [jobs, Unfinished]

/-- **`Carried` accepts the kernel that tries again** and asks for the clock: the next tick finishes the command. -/
theorem trying_again_is_carried : Carried whenRunning (patient true [.tick]) shared jobs Unfinished (· = .quit)
    (fun (s : Ps) _ x => s = .gaveUp ∧ x = .tick) (fun _ _ _ => 0) where
  toAdvances := trying_again_advances _
  awaited := by
    rintro c h hr hw g x _ ⟨hs, rfl⟩
    exact ⟨_, patient_asks (history_is_not_read.1 ⟨h, hr⟩) hw, by simp [hs, asksIn]⟩

/-- **Control: progress on a clock that nobody asked for.** The same kernel, but its waits ask for `quit` only. It
meets the claims about waiting, and every event that its command needs would carry it on. One wait is reached with
the command owed, and no wait asks for an event that the command needs. -/
theorem clock_that_nobody_asked_for :
    let For := fun (s : Ps) (_ : Unit) (x : Ev) => s = .gaveUp ∧ x = .tick
    WaitingClaims whenRunning (patient true []) shared patientGoal (fun c => patientBound c + 7)
      (fun x => x = .quit) (fun x => x = .tick) .quit ∧
    Advances whenRunning (patient true []) shared jobs Unfinished (· = .quit) For (fun _ _ _ => 0) ∧
    (∃ c h, ReachH whenRunning (patient true []) shared jobs (c, h) ∧ Waiting c ∧ Unfinished h ()) ∧
    ∀ c, Reach whenRunning (patient true []) shared c → Waiting c → ¬ ∃ g x, Awaits c x ∧ For c.s g x := by
  refine ⟨patient_waiting_claims (by simp), trying_again_advances _,
    ⟨_, _, gives_up_reached true [], waiting_idle, by simp [Unfinished]⟩, ?_⟩
  rintro c hc hw ⟨_, x, ⟨asks, hp, hx⟩, _, rfl⟩
  rw [patient_asks hc hw] at hp; cases hp
  cases hs : c.s <;> simp [hs, asksIn] at hx

/-- **`Carried` rejects it**, whatever events it is said to need and whatever the rank. -/
theorem unasked_clock_rejected (For rank) :
    ¬ Carried whenRunning (patient true []) shared jobs Unfinished (· = .quit) For rank := by
  intro hc
  have ho : Unfinished .owed () := by simp [Unfinished]
  obtain ⟨x, hf, hx⟩ := hc.held _ _ (gives_up_reached true []) waiting_idle () ho
  obtain ⟨_, hp, hm⟩ := hc.awaited _ _ (gives_up_reached true []) waiting_idle () x ho hf
  cases hp
  exact hx (List.mem_singleton.1 hm)

/-- **Control: without the delivery there is no progress.** The kernel that `Carried` accepts, while only keys are
pressed: every event is answered, none cancels, and the command stays unfinished. -/
theorem no_delivery_no_progress : ∃ (p : Nat → Cfg Ps (Bool × Bool) Unit Look Bool Ev × Job) (x : Nat → Ev),
    (∀ n, ReachH whenRunning (patient true [.tick]) shared jobs (p n)) ∧
    (∀ n, x n ≠ .quit ∧ Round (patient true [.tick]) shared jobs (x n) (p n) (p (n + 1))) ∧
    ∀ n, Unfinished (p n).2 () :=
  ⟨fun _ => (⟨.gaveUp, (true, false), .idle [.quit, .tick], []⟩, .owed), fun _ => .key, fun _ => gives_up_reached true _,
    fun _ => ⟨by simp, waiting_idle, .step (.inl rfl) (.kernel (s' := .gaveUp) (r := .wait [.quit, .tick]) _ _ _ rfl) (.refl _),
      .inr waiting_idle⟩, fun _ => by simp [Unfinished]⟩

/-! ### An obligation that is handed back for ever -/

/-- Takes on an obligation with its command. At every tick it makes a request about it, and holds it as before. -/
def handsBack : Kernel Bool Unit Unit Unit Ev where
  s0 := false
  step := fun s i => some <| match i with
    | .start _ => (true, .do ())
    | .answer _ => (true, .wait [.quit, .tick])
    | .ext .tick => (true, .do ())
    | .ext .quit => (s, .exit 1)
    | .ext .key => (s, .wait [.quit, .tick])

def clock : World Unit Unit Unit Ev where
  init := fun _ => True
  sem := fun _ _ _ o => o = .inl ()
  others := fun _ _ _ => True
  power := fun _ _ => True

/-- Is the obligation still open? No request of this kernel finishes it. -/
def opened : Fold Unit Bool Unit Unit Unit Ev where
  first := fun _ => false
  told := fun h i _ => match i with | .start _ => true | _ => h

/-- **Countermodel: nothing is lost, and nothing is ever finished.** The kernel holds the obligation at every
wait, it comes to rest, and `Carried` rejects it whatever the rank. -/
theorem handing_back_rejected :
    (∀ c h, ReachH whenRunning handsBack clock opened (c, h) → Waiting c → c.s = true) ∧
    (∃ N, Rest whenRunning handsBack clock N) ∧
    ∀ For rank, ¬ Carried whenRunning handsBack clock opened (fun h (_ : Unit) => h = true) (· = .quit) For rank := by
  refine ⟨fun c h hr hw => ?_, ⟨fun c => match c.p with
    | .off _ => 0
    | .idle _ => (c.q.map fun | .answer _ => 1 | _ => 4).sum
    | .busy _ => (c.q.map fun | .answer _ => 1 | _ => 4).sum + 2, ?_⟩, fun For rank => ?_⟩
  · have inv : InvariantH whenRunning handsBack clock opened fun c _ =>
        c.p.Off ∨ c.s = true ∨ ((∃ l, c.p = .idle l) ∧ startsNext c.q = true) := by
      refine w2_history (fun _ _ => .inl trivial) ?_
      rintro r ⟨s, w, p, q⟩ h c' h' ih hs
      cases hs with
      | @kernel _ i s' r _ _ q _ hk =>
        simp only [handsBack, Option.some.injEq] at hk
        split at hk <;> cases hk <;> simp_all [after, startsNext]
      | keep _ hn hs =>
        cases hs with
        | start => exact .inr (.inr ⟨⟨_, rfl⟩, rfl⟩)
        | kernel => exact absurd rfl hn
        | @perform _ _ _ o _ _ _ =>
          rcases ih with h | h | ⟨⟨_, h⟩, _⟩
          · exact h.elim
          · exact .inr (.inl (by cases o <;> exact h))
          · cases h
        | @others _ _ x _ _ _ hs =>
          rcases ih with h | h | ⟨⟨l, h⟩, h'⟩
          · exact .inl h
          · exact .inr (.inl h)
          · simp only at h h'; subst h
            cases x
            · exact .inr (.inr ⟨⟨_, rfl⟩, h'⟩)
            · exact .inr (.inr ⟨⟨_, rfl⟩, startsNext_append h'⟩)
        | kill => exact .inl trivial
        | power => exact .inl trivial
    rcases inv c h hr with h | h | ⟨_, h⟩
    · obtain ⟨_, hp⟩ := hw.1; rw [hp] at h; exact h.elim
    · exact h
    · rw [hw.2] at h; cases h
  · refine rest_by_measure (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨(), _, rfl⟩) _ ?_
    rintro ⟨s, w, p, q⟩ c' _ hq
    cases p with
    | off => exact absurd hq quiet_off
    | busy e => obtain ⟨w', o, rfl, rfl⟩ := quiet_busy.1 hq; simp [landed]; omega
    | idle =>
      cases q with
      | nil => exact absurd hq quiet_waiting
      | cons i q =>
        obtain ⟨s', r, h, rfl⟩ := quiet_idle.1 hq
        simp only [handsBack, Option.some.injEq] at h
        split at h <;> cases h <;> simp [after] <;> omega
  · have r0 : ReachH whenRunning handsBack clock opened (⟨false, (), .off none, []⟩, false) := .init trivial
    have r1 := ReachH.step r0 (.keep _ (by decide) (.start _ _ ()))
    have r2 := ReachH.step r1 (.kernel (s' := true) (r := .do ()) _ _ _ rfl)
    have r3 := ReachH.step r2 (.keep _ (by decide) (.perform (w' := ()) (o := .inl ()) _ _ rfl))
    have r4 := ReachH.step r3 (.kernel (s' := true) (r := .wait [.quit, .tick]) _ _ _ rfl)
    refine handed_back_rejected r4 waiting_idle (g := ()) rfl ?_ For rank
    intro x hx
    cases x with
    | quit => exact absurd rfl hx
    | key =>
      exact ⟨waiting_idle, .step (.inl rfl) (.kernel (s' := true) (r := .wait [.quit, .tick]) _ _ _ rfl) (.refl _),
        .inr waiting_idle⟩
    | tick =>
      exact ⟨waiting_idle, .step (.inl rfl) (.kernel (s' := true) (r := .do ()) _ _ _ rfl)
        (.step (.inr rfl) (.keep _ (by decide) (.perform (w' := ()) (o := .inl ()) _ _ rfl))
          (.step (.inl rfl) (.kernel (s' := true) (r := .wait [.quit, .tick]) _ _ _ rfl) (.refl _))), .inr waiting_idle⟩

end Spec3.Model
