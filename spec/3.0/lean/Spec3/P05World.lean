import Spec3.P00Model
/-!
# Page 5: assumptions, W1 to W3, abstract worlds, and what the claims force

Durability (5.2, 5.7) is in `P05Durability`.
-/
namespace Spec3.Model
variable {S W Cmd Req Ans Ext : Type}
  {listen : Pend Req → Bool} {K : Kernel S Cmd Req Ans Ext} {𝒲 𝒲' : World W Req Ans Ext}

/-- `𝒲'` is `𝒲` narrowed by an assumption: some outcomes are removed, none is added. -/
structure Narrows (𝒲' 𝒲 : World W Req Ans Ext) : Prop where
  init : ∀ w, 𝒲'.init w → 𝒲.init w
  sem : ∀ w e w' a, 𝒲'.sem w e w' a → 𝒲.sem w e w' a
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

/-- W1 for quiet progress, which the page does not state: it holds when the narrowed world can still
answer every request. -/
theorem w1_progress (h : Narrows 𝒲' 𝒲) (hp : ∀ w e, ∃ w' a, 𝒲'.sem w e w' a) {Goal N}
    (hc : Progress listen K 𝒲 Goal N) : Progress listen K 𝒲' Goal N := by
  have weaken : ∀ {c c' : Cfg S W Cmd Req Ans Ext}, Quiet K 𝒲' c c' → Quiet K 𝒲 c c' := fun hq => hq.imp h.step h.step
  have lift : ∀ n c, EndsIn K 𝒲 (Exited Goal) n c → EndsIn K 𝒲' (Exited Goal) n c := by
    intro n
    induction n with
    | zero => intro c h; exact h
    | succ n ih =>
      rintro ⟨s, w, p, qu⟩ (h | ⟨⟨c', h1⟩, h2⟩)
      · exact .inl h
      · refine .inr ⟨?_, fun c' hc' => ih _ (h2 _ (weaken hc'))⟩
        rcases h1 with h1 | h1
        · cases h1 with | kernel w q hk => exact ⟨_, .inl (.kernel _ _ hk)⟩
        · cases h1 with
          | perform s' q' hk => obtain ⟨w', a, h⟩ := hp w _; exact ⟨_, .inr (.perform _ _ h)⟩
  exact fun c hr hoff x => lift _ _ (hc c (w1_reach h hr) hoff x)

def deadWorld : World Unit Unit Unit Unit where
  init := fun _ => True
  sem := fun _ _ _ _ => False
  others := fun _ _ _ => False
  power := fun _ _ => True

/-- A kernel that makes one request and ends. -/
def once : Kernel Unit Unit Unit Unit Unit where
  s0 := ()
  step := fun _ i => some ((), match i with | .start _ => .do () | _ => .exit)

/-- Without that condition it fails: an assumption that removes every answer destroys progress. The
check "not contradictory" of 5.3 is therefore a hypothesis of any W1 for progress. -/
theorem w1_progress_needs_answers :
    Narrows deadWorld still ∧ Progress asWritten once still (fun _ => True) 3 ∧
    ¬ Progress asWritten once deadWorld (fun _ => True) 3 := by
  refine ⟨⟨fun _ _ => trivial, fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ => trivial⟩, ?_, ?_⟩
  · intro c _ _ x
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    refine .inr ⟨⟨_, quiet_busy.2 ⟨(), (), trivial, rfl⟩⟩, fun c h => ?_⟩
    obtain ⟨_, _, _, rfl⟩ := quiet_busy.1 h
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
      | perform _ _ h => exact h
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
    (∀ c, Reach listen K 𝒲' c → (∀ e, ∃ w' a, 𝒲'.sem c.w e w' a) ∧ ∃ w', 𝒲'.power c.w w') ∧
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
theorem w3 (hk : ∀ s i, ∃ r, K.step s i = some r) (hw : ∀ w e, ∃ w' a, 𝒲.sem w e w' a)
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
        · exact ih.2 (.answer ()) q (h _ (quiet_busy.2 ⟨(), (), trivial, rfl⟩))
      · rintro i q (h | ⟨_, h⟩)
        · cases h.1
        · exact ih.1 q (h _ (quiet_idle.2 ⟨_, _, rfl, rfl⟩))
  exact (never N).2 _ _ (h _ (.init trivial) rfl ())

/-! ## 5.6: an abstract world -/

/-- The claim of 5.6: every move of the default world is matched through `β`. -/
structure Simulates {W' : Type} (β : W → W') (𝒲 : World W Req Ans Ext) (𝒜 : World W' Req Ans Ext) : Prop where
  init : ∀ w, 𝒲.init w → 𝒜.init (β w)
  sem : ∀ w e w' a, 𝒲.sem w e w' a → 𝒜.sem (β w) e (β w') a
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
        | perform s q hk => exact .perform s q (h.sem _ _ _ _ hk)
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
      | perform _ _ h => exact h
      | others _ _ _ h => exact h
      | kill => exact ih
      | power _ _ _ h => exact h
  · intro h; cases h _ (.init (w := true) trivial)

/-! ## 4.4, item 2: "a reachable configuration in which the claims force the request" -/

inductive Rq where | set | look
deriving DecidableEq

def flag : World Bool Rq Unit Unit where
  init := fun _ => True
  sem := fun w e w' _ => w' = (match e with | .set => true | .look => w)
  others := fun _ _ _ => False
  power := fun w w' => w' = w

/-- Sets the flag and ends. -/
def direct : Kernel Nat Unit Rq Unit Unit where
  s0 := 0
  step := fun s i => some <| match s, i with
    | 0, .start _ => (1, .do .set)
    | _, _ => (0, .exit)

/-- Looks first, without need; then sets the flag and ends. -/
def detour : Kernel Nat Unit Rq Unit Unit where
  s0 := 0
  step := fun s i => some <| match s, i with
    | 0, .start _ => (2, .do .look)
    | 2, _ => (1, .do .set)
    | _, _ => (0, .exit)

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
    refine .inr ⟨⟨_, quiet_busy.2 ⟨_, (), rfl, rfl⟩⟩, fun c h => ?_⟩
    obtain ⟨_, _, rfl, rfl⟩ := quiet_busy.1 h
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact .inl ⟨rfl, rfl⟩
  · intro c _ _ x
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    refine .inr ⟨⟨_, quiet_busy.2 ⟨_, (), rfl, rfl⟩⟩, fun c h => ?_⟩
    obtain ⟨_, _, rfl, rfl⟩ := quiet_busy.1 h
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    refine .inr ⟨⟨_, quiet_busy.2 ⟨_, (), rfl, rfl⟩⟩, fun c h => ?_⟩
    obtain ⟨_, _, rfl, rfl⟩ := quiet_busy.1 h
    refine .inr ⟨quiet_kernel rfl, fun c h => ?_⟩
    obtain rfl := quiet_idle_eq rfl h
    exact .inl ⟨rfl, rfl⟩
  · intro s i s' e h
    unfold direct at h
    simp only [Option.some.injEq] at h
    split at h
    · cases h; exact ⟨2, .look, rfl, by decide⟩
    · cases h

end Spec3.Model
