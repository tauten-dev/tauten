import Spec3.P00Model
/-!
# Page 5: assumptions, W1 to W3, abstract worlds, kernels that wait, and what the claims force

`Narrows` is the old meaning of an assumption and `Assumes` the present one. Durability and publication are in
`P05Durability`.
-/
namespace Spec3.Model
variable {S W Cmd Req Ans Ext : Type}
  {listen : Pend Req → Bool} {K : Kernel S Cmd Req Ans Ext} {𝒲 𝒲' : World W Req Ans Ext}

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
def Invariant (listen : Pend Req → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext) (Inv : Cfg S W Cmd Req Ans Ext → Prop) : Prop :=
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
    exact ⟨rfl, trivial⟩
  · intro h
    rcases h _ (.init (w := ()) trivial) rfl () with h | ⟨_, h⟩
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
      | @kernel s i s' r w q h => cases r <;> exact ih
      | @perform _ _ _ o _ _ h => cases o <;> exact h
      | others _ _ _ h => exact h.elim
      | kill => exact ih
      | power _ _ _ h => exact h
  · intro h
    have := h _ (.step (c' := ⟨(), false, .off, []⟩) (.init rfl) (.others (x := none) _ _ _ trivial))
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
    (h : ∃ w, 𝒲'.init w ∧ ¬ Goal ⟨K.s0, w, .off, []⟩) : ∃ w, 𝒲'.init w := h.imp fun _ h => h.1

/-- **W2, as written.** -/
theorem w2 {Inv : Cfg S W Cmd Req Ans Ext → Prop} (h0 : ∀ w, 𝒲.init w → Inv ⟨K.s0, w, .off, []⟩)
    (hs : ∀ r c c', Inv c → Step listen K 𝒲 r c c' → Inv c') : Invariant listen K 𝒲 Inv := by
  intro c hc
  induction hc with
  | init h => exact h0 _ h
  | step _ h ih => exact hs _ _ _ ih h

/-- **W3, as written**: with `step` total and a world that always answers, a running process that is not
waiting on an empty queue has a quiet step. -/
theorem w3 (hk : ∀ s i, ∃ r, K.step s i = some r) (hw : ∀ w e, ∃ w' o, 𝒲.sem w e w' o)
    (c : Cfg S W Cmd Req Ans Ext) (hp : c.p ≠ .off) (hi : ¬ (c.p = .idle ∧ c.q = [])) : ∃ c', Quiet K 𝒲 c c' := by
  obtain ⟨s, w, p, q⟩ := c
  cases p with
  | off => exact absurd rfl hp
  | idle =>
    cases q with
    | nil => exact absurd ⟨rfl, rfl⟩ hi
    | cons i q => obtain ⟨⟨s', r⟩, h⟩ := hk s i; exact ⟨_, quiet_idle.2 ⟨_, _, h, rfl⟩⟩
  | busy e => obtain ⟨w', a, h⟩ := hw w e; exact ⟨_, quiet_busy.2 ⟨_, _, h, rfl⟩⟩

/-- W3 is enabledness, not progress: under its hypotheses a kernel can ask for ever. -/
theorem w3_is_not_progress : ∃ K : Kernel Unit Unit Unit Unit Unit,
    (∀ s i, ∃ r, K.step s i = some r) ∧ ∀ Goal N, ¬ Progress asWritten K still Goal N := by
  refine ⟨⟨(), fun _ _ => some ((), .do ())⟩, fun _ _ => ⟨_, rfl⟩, fun Goal N h => ?_⟩
  have never : ∀ n, (∀ q, ¬ EndsIn (⟨(), fun _ _ => some ((), .do ())⟩ : Kernel Unit Unit Unit Unit Unit) still (Exited Goal) n ⟨(), (), .busy (), q⟩) ∧
      ∀ i q, ¬ EndsIn (⟨(), fun _ _ => some ((), .do ())⟩ : Kernel Unit Unit Unit Unit Unit) still (Exited Goal) n ⟨(), (), .idle, i :: q⟩ := by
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
  exact (never N).2 _ _ (h _ (.init trivial) rfl ())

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
        | @kernel s i s' r w q hk => cases r <;> exact .kernel _ q hk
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
      | @kernel s i s' r w q h => cases r <;> exact ih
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
    exact .inl ⟨rfl, rfl⟩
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
    exact .inl ⟨rfl, rfl⟩
  · intro s i s' e h
    unfold direct at h
    simp only [Option.some.injEq] at h
    split at h
    · cases h; exact ⟨2, .look, rfl, by decide⟩
    · cases h

/-! ## What an assumption may narrow -/

/-- **An assumption.** It may take away starting states, moves of others, and answers that report a failure.
It leaves at least one starting state and an answer to every request, and it does not touch what a power loss
can leave. -/
structure Assumes (failed : Ans → Prop) (𝒲' 𝒲 : World W Req Ans Ext) : Prop where
  init : ∀ w, 𝒲'.init w → 𝒲.init w
  init_ne : ∃ w, 𝒲'.init w
  others : ∀ w w' x, 𝒲'.others w w' x → 𝒲.others w w' x
  sem : ∀ w e w' o, 𝒲'.sem w e w' o → 𝒲.sem w e w' o
  sem_keeps : ∀ w e w' o, 𝒲.sem w e w' o → (∀ a, o = .inl a → ¬ failed a) → 𝒲'.sem w e w' o
  sem_ne : ∀ w e, ∃ w' o, 𝒲'.sem w e w' o
  power : ∀ w w', 𝒲'.power w w' ↔ 𝒲.power w w'

theorem Assumes.narrows {failed} (h : Assumes failed 𝒲' 𝒲) : Narrows 𝒲' 𝒲 :=
  ⟨h.init, h.sem, h.others, fun w w' => (h.power w w').1⟩

/-- **W1**: what holds without an assumption holds with it: invariants, with or without a history, coming to
rest, and the goals. -/
theorem w1 {failed} (h : Assumes failed 𝒲' 𝒲) :
    (∀ Inv, Invariant listen K 𝒲 Inv → Invariant listen K 𝒲' Inv) ∧
    (∀ (Hist : Type) (F : Fold W Hist Cmd Req Ans Ext) Inv,
      InvariantH listen K 𝒲 F Inv → InvariantH listen K 𝒲' F Inv) ∧
    (∀ N, Rest listen K 𝒲 N → Rest listen K 𝒲' N) ∧
    (∀ Goal N, Goals listen K 𝒲 Goal N → Goals listen K 𝒲' Goal N) := by
  refine ⟨fun Inv hi => w1_invariant h.narrows hi, fun Hist F Inv hi c hist hr => hi c hist ?_,
    fun N hn c hc => h.narrows.endsIn h.sem_ne _ _ (hn c (w1_reach h.narrows hc)),
    fun G N hg c hc i hi => h.narrows.endsIn h.sem_ne _ _ (hg c (w1_reach h.narrows hc) i hi)⟩
  have all : ∀ p, ReachH listen K 𝒲' F p → ReachH listen K 𝒲 F p := by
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
theorem assumption_is_not_empty {failed} (h : Assumes failed 𝒲' 𝒲) :
    (∃ c, Reach listen K 𝒲' c) ∧
    ∀ c c', Step listen K 𝒲 .power c c' → Step listen K 𝒲' .power c c' := by
  obtain ⟨w, hw⟩ := h.init_ne
  refine ⟨⟨_, .init hw⟩, fun c c' hs => ?_⟩
  cases hs with | power s p q hp => exact .power s p q ((h.power _ _).2 hp)

/-- The world without a starting state is no longer an assumption. -/
theorem empty_start_rejected (failed) (𝒲 : World W Req Ans Ext) :
    ¬ Assumes failed { 𝒲 with init := fun _ => False } 𝒲 := fun h => h.init_ne.elim fun _ h => h

/-- **W2 with a history.** -/
theorem w2_history {Hist : Type} {F : Fold W Hist Cmd Req Ans Ext} {Inv : Cfg S W Cmd Req Ans Ext → Hist → Prop}
    (h0 : ∀ w, 𝒲.init w → Inv ⟨K.s0, w, .off, []⟩ (F.first w))
    (hs : ∀ r c h c' h', Inv c h → StepH listen K 𝒲 F r (c, h) (c', h') → Inv c' h') :
    InvariantH listen K 𝒲 F Inv := by
  have : ∀ p, ReachH listen K 𝒲 F p → Inv p.1 p.2 := by
    intro p hp
    induction hp with
    | init h => exact h0 _ h
    | step _ h ih => exact hs _ _ _ _ _ ih h
  exact fun c h hr => this _ hr

/-! ## Kernels that wait -/

/-- A process that waits and has nothing to read. -/
def Waiting (c : Cfg S W Cmd Req Ans Ext) : Prop := c.p = .idle ∧ c.q = []

/-- What is owed for a kernel that can wait, besides its invariants, **without** the claim `Carried` below.
`awaits` names the events a wait is for; `user` and `tick` say which events are the user's and the clock's. -/
structure WaitingClaims (listen : Pend Req → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (Goal : Cfg S W Cmd Req Ans Ext → Inp Cmd Ans Ext → Cfg S W Cmd Req Ans Ext → Prop)
    (N : Cfg S W Cmd Req Ans Ext → Nat) (awaits : S → Ext → Prop) (user tick : Ext → Prop) (quit : Ext) : Prop where
  rest : Rest listen K 𝒲 N
  goals : Goals listen K 𝒲 Goal N
  /-- a stated event ends the process from every wait -/
  quits : ∀ c, Reach listen K 𝒲 c → Waiting c →
    EndsIn K 𝒲 (fun c' => c'.p = .off) (N (given K c (.ext quit))) (given K c (.ext quit))
  /-- the goal is not free, for a command and for an event -/
  start_not_free : ∃ c x, NotFree listen K.s0 𝒲 Goal c (.start x)
  event_not_free : ∃ c x, NotFree listen K.s0 𝒲 Goal c (.ext x)
  /-- a wait names an event, and if not the user's then a deadline -/
  named : ∀ c, Reach listen K 𝒲 c → Waiting c → ∃ x, awaits c.s x ∧ (user x ∨ tick x)
  heard : ∀ s x, awaits s x → K.step s (.ext x) ≠ some (s, .wait)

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

/-- **What is begun is carried to its end.** `Owes h g`: by the history, `g` was taken on, and is neither
finished nor cancelled. `g` is a command, or an obligation: a value that has to be finished. `For s g x`: a
wait in state `s` expects `x` in order to go on with `g`. `rank` says how many such events are still needed. -/
structure Carried (listen : Pend Req → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
    (F : Fold W Hist Cmd Req Ans Ext) (Owes : Hist → G → Prop) (cancels : Ext → Prop) (For : S → G → Ext → Prop)
    (rank : Cfg S W Cmd Req Ans Ext → Hist → G → Nat) : Prop where
  /-- a wait with something owed names an event for it, and that event is not the one that cancels -/
  held : ∀ c h, ReachH listen K 𝒲 F (c, h) → Waiting c → ∀ g, Owes h g → ∃ x, For c.s g x ∧ ¬ cancels x
  /-- that event finishes it, or brings it nearer -/
  nearer : ∀ c h, ReachH listen K 𝒲 F (c, h) → ∀ g x c' h', For c.s g x → ¬ cancels x → Round K 𝒲 F x (c, h) (c', h') →
    Owes h g → Owes h' g → Waiting c' ∧ rank c' h' g < rank c h g
  /-- no other event moves it away -/
  kept : ∀ c h, ReachH listen K 𝒲 F (c, h) → ∀ g x c' h', ¬ cancels x → Round K 𝒲 F x (c, h) (c', h') →
    Owes h g → Owes h' g → Waiting c' ∧ rank c' h' g ≤ rank c h g
  /-- success is not reported while something is owed -/
  ends : ∀ s w i q h s', ReachH listen K 𝒲 F (⟨s, w, .idle, i :: q⟩, h) → K.step s i = some (s', .exit 0) →
    ∀ g, ¬ Owes (F.told h i (.exit 0)) g

/-- Rounds from `p` to `p'` in which nothing is cancelled and `g` stays owed; `n` of the events were for `g`. -/
inductive Rounds (listen : Pend Req → Bool) (K : Kernel S Cmd Req Ans Ext) (𝒲 : World W Req Ans Ext)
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

/-- **Eventually finished**: while `g` is still owed, no more of its events have come than its rank said. So,
when nobody else disturbs the kernel, `g` is finished at the latest by the event after that. -/
theorem carried_is_finished {Owes : Hist → G → Prop} {cancels For rank}
    (hc : Carried listen K 𝒲 F Owes cancels For rank) {g n p p'}
    (h : Rounds listen K 𝒲 F Owes cancels For g n p p') : rank p'.1 p'.2 g + n ≤ rank p.1 p.2 g := by
  induction h with
  | nil => exact Nat.le_refl _
  | expected h hr hf hx hd ho ih => have := (hc.nearer _ _ hr _ _ _ _ hf hx hd h.owes ho).2; omega
  | other h hr hx hd ho ih => have := (hc.kept _ _ hr _ _ _ _ hx hd h.owes ho).2; omega

/-- A wait that an expected event leads back to itself, with the same thing owed, is no carrying, whatever
the rank. -/
theorem handed_back_rejected {Owes : Hist → G → Prop} {cancels : Ext → Prop} {c h g}
    (hr : ReachH listen K 𝒲 F (c, h)) (hw : Waiting c) (ho : Owes h g)
    (hb : ∀ x, ¬ cancels x → Round K 𝒲 F x (c, h) (c, h)) (For rank) :
    ¬ Carried listen K 𝒲 F Owes cancels For rank := by
  intro hc
  obtain ⟨x, hf, hx⟩ := hc.held c h hr hw g ho
  exact absurd (hc.nearer c h hr g x c h hf hx (hb x hx) ho ho).2 (Nat.lt_irrefl _)

theorem runH_idle {s w i q h p' s' r} (hk : K.step s i = some (s', r))
    (hr : RunH K 𝒲 F (⟨s, w, .idle, i :: q⟩, h) p') (hq : Quiescent p'.1) :
    RunH K 𝒲 F (after s' w r q, F.told h i r) p' := by
  cases hr with
  | refl => rcases hq with hq | ⟨_, hq⟩ <;> cases hq
  | step hr hs hp =>
    cases hs with
    | kernel w q h hk' => rw [hk] at hk'; cases hk'; exact hp
    | keep h hn hs => rcases hr with rfl | rfl; exact absurd rfl hn; cases hs

theorem runH_busy {s w e q h p'} (hr : RunH K 𝒲 F (⟨s, w, .busy e, q⟩, h) p') (hq : Quiescent p'.1) :
    ∃ w' o, 𝒲.sem w e w' o ∧ RunH K 𝒲 F (landed s w' o q, h) p' := by
  cases hr with
  | refl => rcases hq with hq | ⟨hq, _⟩ <;> cases hq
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
tick; without, it waits for the user to quit, and the command stays unfinished for ever. -/

inductive Ps where | s0 | asked | got (b : Bool) | working | resting | gaveUp
deriving DecidableEq
inductive Look where | look | finish
deriving DecidableEq
inductive Ev where | quit | tick
deriving DecidableEq

def patient (retry : Bool) : Kernel Ps Unit Look Bool Ev where
  s0 := .s0
  step := fun s i => some <| match s, i with
    | _, .start _ => (.asked, .do .look)
    | s, .ext .quit => (s, .exit 0)
    | .gaveUp, .ext .tick => if retry then (.asked, .do .look) else (.gaveUp, .wait)
    | s, .ext .tick => (s, .wait)
    | .asked, .answer b => (.got b, .do .look)
    | .got b, .answer b' => if b = b' then (.working, .do .finish) else (.gaveUp, .wait)
    | .working, .answer _ => (.resting, .wait)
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
  match i with | .start _ => c'.w.2 = true | .ext .quit => c'.p = .off | _ => True

def weight : Inp Unit Bool Ev → Nat | .answer _ => 1 | _ => 10
def cost : Ps → Nat | .asked => 6 | .got _ => 3 | .working => 1 | _ => 0
def patientBound (c : Cfg Ps (Bool × Bool) Unit Look Bool Ev) : Nat :=
  match c.p with
  | .off => 0
  | .idle => cost c.s + (c.q.map weight).sum
  | .busy _ => cost c.s + 2 + (c.q.map weight).sum

theorem shared_answers (w e) : ∃ w' o, shared.sem w e w' o := by cases e <;> exact ⟨_, _, rfl, rfl⟩

theorem patient_rests (retry) : Rest whenRunning (patient retry) shared patientBound := by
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
theorem patient_finishes (retry w) {done : Cfg Ps (Bool × Bool) Unit Look Bool Ev → Prop}
    (hd : done ⟨.resting, (w.1, true), .idle, []⟩) : EndsIn (patient retry) shared done 6 ⟨.asked, w, .busy .look, []⟩ := by
  obtain ⟨b, f⟩ := w
  refine .inr ⟨quiet_perform (o := .inl b) (by exact ⟨rfl, rfl⟩), fun c h => ?_⟩
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
  refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
  obtain rfl := quiet_idle_eq rfl h
  refine .inr ⟨quiet_perform (o := .inl b) (by exact ⟨rfl, rfl⟩), fun c h => ?_⟩
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
  have hk : (patient retry).step (.got b) (.answer b) = some (.working, .do .finish) := by simp [patient]
  refine .inr ⟨quiet_kernel hk, fun c h => ?_⟩
  obtain rfl := quiet_idle_eq hk h
  refine .inr ⟨quiet_perform (o := .inl true) (by exact ⟨rfl, rfl⟩), fun c h => ?_⟩
  obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := quiet_busy.1 h
  refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
  obtain rfl := quiet_idle_eq rfl h
  exact hd

theorem patient_goals (retry) : Goals whenRunning (patient retry) shared patientGoal (fun _ => 7) := by
  rintro ⟨s, w, p, q⟩ _ i hi
  cases i with
  | answer => exact hi.elim
  | start x =>
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact patient_finishes retry w ⟨.inr ⟨rfl, rfl⟩, rfl⟩
  | ext x =>
    cases x with
    | quit =>
      refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
      obtain rfl := quiet_idle_eq (s' := s) (r := .exit 0) (by cases s <;> rfl) h
      exact .inl ⟨.inl rfl, rfl⟩
    | tick =>
      refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
      by_cases hs : s = .gaveUp ∧ retry = true
      · obtain ⟨rfl, rfl⟩ := hs
        obtain rfl := quiet_idle_eq rfl h
        exact patient_finishes true w ⟨.inr ⟨rfl, rfl⟩, trivial⟩
      · obtain rfl := quiet_idle_eq (s' := s) (r := .wait) (by cases s <;> cases retry <;> simp_all [patient]) h
        exact .inl ⟨.inr ⟨rfl, rfl⟩, trivial⟩

/-- **Control: the claims without `Carried` accept the kernel that gives up**, as they accept the one that
tries again. -/
theorem giving_up_meets_the_other_claims (retry) :
    WaitingClaims whenRunning (patient retry) shared patientGoal (fun c => patientBound c + 7)
      (fun _ x => x = .quit) (fun x => x = .quit) (fun x => x = .tick) .quit := by
  refine ⟨fun c hc => endsIn_mono (patient_rests retry c hc) (by omega),
    fun c hc i hi => endsIn_mono (patient_goals retry c hc i hi) (by show 7 ≤ _; omega), ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, w, p, q⟩ _ _
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq (s' := s) (r := .exit 0) (by cases s <;> rfl) h
    exact endsIn_mono (n := 0) rfl (Nat.zero_le _)
  · exact ⟨⟨.s0, (false, false), .off, []⟩, (), .init (w := (false, false)) rfl, rfl, by simp [patientGoal, given]⟩
  · refine ⟨⟨.s0, (false, false), .idle, []⟩, .quit, ?_, ⟨rfl, rfl⟩, by simp [patientGoal, given]⟩
    exact .step (.step (.init (w := (false, false)) rfl) (.start _ _ ())) (.kernel (r := .wait) _ _ rfl)
  · exact fun _ _ _ => ⟨.quit, rfl, .inl rfl⟩
  · rintro s x rfl h; cases s <;> cases h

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

/-- One move of somebody else between the two reads leads the kernel that gives up to a wait with its command
owed. -/
theorem gives_up_reached (retry) : ReachH whenRunning (patient retry) shared jobs
    (⟨.gaveUp, (true, false), .idle, []⟩, .owed) := by
  have r0 : ReachH whenRunning (patient retry) shared jobs (⟨.s0, (false, false), .off, []⟩, .free) := .init rfl
  have r1 := ReachH.step r0 (.keep _ (by decide) (.start _ _ ()))
  have r2 := ReachH.step r1 (.kernel (s' := .asked) (r := .do .look) _ _ _ rfl)
  have r3 := ReachH.step r2 (.keep _ (by decide) (.perform (w' := (false, false)) (o := .inl false) _ _ (by exact ⟨rfl, rfl⟩)))
  have r4 := ReachH.step r3 (.kernel (s' := .got false) (r := .do .look) _ _ _ rfl)
  have r5 := ReachH.step r4 (.keep _ (by decide) (.others (w' := (true, false)) (x := none) _ _ _ (.inl ⟨rfl, rfl⟩)))
  have r6 := ReachH.step r5 (.keep _ (by decide) (.perform (w' := (true, false)) (o := .inl true) _ _ (by exact ⟨rfl, rfl⟩)))
  exact .step r6 (.kernel (s' := Ps.gaveUp) (r := .wait) _ _ _ rfl)

/-- **`Carried` rejects it**, whatever events it names and whatever the rank. -/
theorem giving_up_rejected (For rank) :
    ¬ Carried whenRunning (patient false) shared jobs Unfinished (· = .quit) For rank := by
  refine handed_back_rejected (gives_up_reached false) ⟨rfl, rfl⟩ (g := ()) (by simp [Unfinished]) ?_ For rank
  intro x hx
  cases x with
  | quit => exact absurd rfl hx
  | tick =>
    exact ⟨⟨rfl, rfl⟩, .step (.inl rfl) (.kernel (s' := .gaveUp) (r := .wait) _ _ _ rfl) (.refl _), .inr ⟨rfl, rfl⟩⟩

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

/-- **`Carried` accepts the kernel that tries again**: the next tick finishes the command. -/
theorem trying_again_is_carried : Carried whenRunning (patient true) shared jobs Unfinished (· = .quit)
    (fun (s : Ps) _ x => s = .gaveUp ∧ x = .tick) (fun _ _ _ => 0) := by
  have inv : InvariantH whenRunning (patient true) shared jobs fun c h => c.p = .off ∨ match c.s with
      | .s0 => c.p = .idle ∧ startsNext c.q = true
      | .asked | .got _ => c.p = .idle → answersNext c.q = true
      | .working => h = .closing ∧ (c.p = .idle → answersNext c.q = true)
      | .resting => c.p = .idle ∧ h = .free
      | .gaveUp => c.p = .idle := by
    refine w2_history (fun _ _ => .inl rfl) ?_
    rintro r ⟨s, w, p, q⟩ h c' h' ih hs
    cases hs with
    | @kernel _ i s' r _ q _ hk =>
      cases s <;> cases i <;> simp only [patient, Option.some.injEq] at hk <;>
        (try split at hk) <;> (try split at hk) <;> cases hk <;>
        (try simp only [reduceCtorEq, false_or, startsNext, answersNext, Bool.false_eq_true, and_false, imp_false, not_true_eq_false, forall_const] at ih) <;>
        (try simp [after, jobs, answersNext]) <;> (try simp_all)
    | keep _ hn hs =>
      cases hs with
      | start => exact .inr ⟨rfl, rfl⟩
      | kernel => exact absurd rfl hn
      | @perform _ e _ o _ _ hs =>
        cases e <;> obtain ⟨rfl, rfl⟩ := hs <;> cases s <;> simp_all [landed, answersNext]
      | @others _ _ x _ _ _ hs =>
        cases p with
        | off => exact .inl rfl
        | busy e => cases s <;> simp_all
        | idle => cases s <;> cases x <;> simp_all [enqueue, whenRunning, startsNext_append, answersNext_append]
      | kill => exact .inl rfl
      | power => exact .inl rfl
  have waits : ∀ c h, ReachH whenRunning (patient true) shared jobs (c, h) → Waiting c → Unfinished h () →
      c.s = .gaveUp := by
    rintro ⟨s, w, p, q⟩ h hr ⟨hp, hq⟩ ho
    have := inv _ _ hr
    simp only at hp hq; subst hp hq
    cases s <;> simp_all [Unfinished, startsNext, answersNext]
  have ticked : ∀ w h c' h', RunH (patient true) shared jobs (⟨.gaveUp, w, .idle, [.ext .tick]⟩, h) (c', h') →
      Quiescent c' → ¬ Unfinished h' () := by
    rintro ⟨b, f⟩ h c' h' hr hq
    have hr := runH_idle (s' := .asked) (r := .do .look) rfl hr hq
    obtain ⟨_, _, ⟨rfl, rfl⟩, hr⟩ := runH_busy hr hq
    have hr := runH_idle (s' := .got b) (r := .do .look) rfl hr hq
    obtain ⟨_, _, ⟨rfl, rfl⟩, hr⟩ := runH_busy hr hq
    have hr := runH_idle (s' := .working) (r := .do .finish) (by simp [patient]) hr hq
    obtain ⟨_, _, ⟨rfl, rfl⟩, hr⟩ := runH_busy hr hq
    have hr := runH_idle (s' := .resting) (r := .wait) rfl hr hq
    have := runH_rest hr (.inr ⟨rfl, rfl⟩)
    cases this
    simp [Unfinished, jobs]
  have round : ∀ c h, ReachH whenRunning (patient true) shared jobs (c, h) → ∀ x c' h', x ≠ Ev.quit →
      Round (patient true) shared jobs x (c, h) (c', h') → Unfinished h () → ¬ Unfinished h' () := by
    rintro ⟨s, w, p, q⟩ h hr x c' h' hx ⟨hw, hd, hq⟩ ho
    obtain rfl : s = .gaveUp := waits _ _ hr hw ho
    cases x with
    | quit => exact absurd rfl hx
    | tick => exact ticked _ _ _ _ hd hq
  refine ⟨fun c h hr hw g ho => ⟨.tick, ⟨waits c h hr hw ho, rfl⟩, by simp⟩,
    fun c h hr g x c' h' _ hx hd ho ho' => absurd ho' (round c h hr x c' h' hx hd ho),
    fun c h hr g x c' h' hx hd ho ho' => absurd ho' (round c h hr x c' h' hx hd ho), ?_⟩
  intro s w i q h s' _ hk g
  simp only [patient, Option.some.injEq] at hk
  split at hk <;> (try split at hk) <;> cases hk
  simp [jobs, Unfinished]

/-- **Control: progress on a clock that nobody asked for.** The kernel that tries again meets every claim above
while its waits name the event `quit` only: one wait is reached with the command owed, all the progress of that
command rests on the tick, and no event is both awaited and expected for it. -/
theorem clock_that_nobody_asked_for :
    let awaits := fun (_ : Ps) (x : Ev) => x = .quit
    let For := fun (s : Ps) (_ : Unit) (x : Ev) => s = .gaveUp ∧ x = .tick
    WaitingClaims whenRunning (patient true) shared patientGoal (fun c => patientBound c + 7) awaits
      (fun x => x = .quit) (fun x => x = .tick) .quit ∧
    Carried whenRunning (patient true) shared jobs Unfinished (· = .quit) For (fun _ _ _ => 0) ∧
    (∃ c h, ReachH whenRunning (patient true) shared jobs (c, h) ∧ Waiting c ∧ Unfinished h ()) ∧
    ¬ ∃ s g x, awaits s x ∧ For s g x :=
  ⟨giving_up_meets_the_other_claims true, trying_again_is_carried,
    ⟨_, _, gives_up_reached true, ⟨rfl, rfl⟩, by simp [Unfinished]⟩, fun ⟨_, _, _, h, _, h'⟩ => by rw [h] at h'; cases h'⟩

/-! ### An obligation that is handed back for ever -/

/-- Takes on an obligation with its command. At every tick it makes a request about it, and holds it as before. -/
def handsBack : Kernel Bool Unit Unit Unit Ev where
  s0 := false
  step := fun s i => some <| match i with
    | .start _ => (true, .do ())
    | .answer _ => (true, .wait)
    | .ext .tick => (true, .do ())
    | .ext .quit => (s, .exit 1)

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
    | .off => 0
    | .idle => (c.q.map fun | .answer _ => 1 | _ => 4).sum
    | .busy _ => (c.q.map fun | .answer _ => 1 | _ => 4).sum + 2, ?_⟩, fun For rank => ?_⟩
  · have inv : InvariantH whenRunning handsBack clock opened fun c _ =>
        c.p = .off ∨ c.s = true ∨ (c.p = .idle ∧ startsNext c.q = true) := by
      refine w2_history (fun _ _ => .inl rfl) ?_
      rintro r ⟨s, w, p, q⟩ h c' h' ih hs
      cases hs with
      | @kernel _ i s' r _ q _ hk =>
        simp only [handsBack, Option.some.injEq] at hk
        split at hk <;> cases hk <;> simp [after]
      | keep _ hn hs =>
        cases hs with
        | start => exact .inr (.inr ⟨rfl, rfl⟩)
        | kernel => exact absurd rfl hn
        | @perform _ _ _ o _ _ _ =>
          rcases ih with h | h | ⟨h, _⟩
          · cases h
          · exact .inr (.inl (by cases o <;> exact h))
          · cases h
        | @others _ _ x _ _ _ hs =>
          rcases ih with h | h | ⟨h, h'⟩
          · exact .inl h
          · exact .inr (.inl h)
          · simp only at h h'; subst h
            cases x
            · exact .inr (.inr ⟨rfl, h'⟩)
            · exact .inr (.inr ⟨rfl, startsNext_append h'⟩)
        | kill => exact .inl rfl
        | power => exact .inl rfl
    rcases inv c h hr with h | h | ⟨_, h⟩
    · rw [hw.1] at h; cases h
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
  · have r0 : ReachH whenRunning handsBack clock opened (⟨false, (), .off, []⟩, false) := .init trivial
    have r1 := ReachH.step r0 (.keep _ (by decide) (.start _ _ ()))
    have r2 := ReachH.step r1 (.kernel (s' := true) (r := .do ()) _ _ _ rfl)
    have r3 := ReachH.step r2 (.keep _ (by decide) (.perform (w' := ()) (o := .inl ()) _ _ rfl))
    have r4 := ReachH.step r3 (.kernel (s' := true) (r := .wait) _ _ _ rfl)
    refine handed_back_rejected r4 ⟨rfl, rfl⟩ (g := ()) rfl ?_ For rank
    intro x hx
    cases x with
    | quit => exact absurd rfl hx
    | tick =>
      exact ⟨⟨rfl, rfl⟩, .step (.inl rfl) (.kernel (s' := true) (r := .do ()) _ _ _ rfl)
        (.step (.inr rfl) (.keep _ (by decide) (.perform (w' := ()) (o := .inl ()) _ _ rfl))
          (.step (.inl rfl) (.kernel (s' := true) (r := .wait) _ _ _ rfl) (.refl _))), .inr ⟨rfl, rfl⟩⟩

end Spec3.Model
