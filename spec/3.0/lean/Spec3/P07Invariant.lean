import Spec3.P07Server
import Spec3.P04Evidence
/-!
# Page 7: what holds in every state that the server can reach

`Reachable` is the states that the step of `P07Server` gives, from the empty one, for any events in any order. What is stated here is of
these states and of the steps from them. What a run is counted against, its verdict, its entries and its count are computed from the
state in each statement: none is a hypothesis.
-/
namespace Spec3.Server
open Spec3.Judge hiding Cov
open Spec3.Judge.Tiers Spec3.Ledger
open Spec3.Ratchet (Man Promise AtLeast Key Entry counted countedWith mark afterTheRun)

/-- **The states that the server can reach.** -/
inductive Reachable (w : World) : State → Prop
  | start : Reachable w {}
  | step {st : State} (before : Reachable w st) (e : Event) : Reachable w (step {} w st e)

/-! ## The manifest of the files -/

theorem man_at_promise {l : List (Claim × Promise)} {roles : Claim → FSet} {rest : Man} (h : ∀ e ∈ rest, e.1.kind ≠ .promise) {c : Claim} :
    Man.at ((l.flatMap fun s => [(⟨.promise, s.1⟩, Entry.promise s.2), (⟨.tasks, s.1⟩, .tasks (roles s.1))]) ++ rest) ⟨.promise, c⟩ =
      (l.find? fun s => s.1 == c).map fun s => .promise s.2 := by
  induction l with
  | nil =>
    refine Ratchet.man_none fun hk => ?_
    obtain ⟨e, he, hk⟩ := List.mem_map.1 hk
    exact h e he (by rw [hk])
  | cons s l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, Ratchet.man_cons, List.find?_cons, ih]
    by_cases hs : s.1 = c
    · simp [hs]
    · rw [show (s.1 == c) = false from beq_eq_false_iff_ne.2 hs]; simp [hs]

theorem man_at_tasks {l : List (Claim × Promise)} {roles : Claim → FSet} {rest : Man} (h : ∀ e ∈ rest, e.1.kind ≠ .tasks) {c : Claim} :
    Man.at ((l.flatMap fun s => [(⟨.promise, s.1⟩, Entry.promise s.2), (⟨.tasks, s.1⟩, .tasks (roles s.1))]) ++ rest) ⟨.tasks, c⟩ =
      if c ∈ l.map (·.1) then some (.tasks (roles c)) else none := by
  induction l with
  | nil =>
    refine Ratchet.man_none fun hk => ?_
    obtain ⟨e, he, hk⟩ := List.mem_map.1 hk
    exact h e he (by rw [hk])
  | cons s l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, Ratchet.man_cons, ih, List.map_cons, List.mem_cons]
    by_cases hs : s.1 = c
    · subst hs; simp
    · have hs' : ¬ c = s.1 := fun e => hs e.symm
      by_cases hc : c ∈ l.map (·.1) <;> simp only [hs, hs', hc, false_or, Ratchet.Key.mk.injEq, true_and, reduceCtorEq, false_and, ite_true, ite_false]

theorem promise_eq {r : Reading} {c : Claim} : r.tree.promise c = (r.stated.find? fun s => s.1 == c).map (·.2) := by
  have h := man_at_promise (l := r.stated) (roles := r.roles) (rest := r.rest.filter fun e => e.1.kind != .promise && e.1.kind != .tasks)
    (fun e he => by have := (List.mem_filter.1 he).2; simp at this; exact this.1) (c := c)
  unfold Tree.promise
  show (match r.man.at ⟨.promise, c⟩ with | some (.promise p) => some p | _ => none) = _
  rw [show r.man.at ⟨.promise, c⟩ = _ from h]
  cases r.stated.find? fun s => s.1 == c <;> rfl

theorem tasks_eq {r : Reading} {c : Claim} : r.man.at ⟨.tasks, c⟩ = if c ∈ r.claims then some (.tasks (r.roles c)) else none :=
  man_at_tasks fun e he => by have := (List.mem_filter.1 he).2; simp at this; exact this.2

theorem promise_at {r : Reading} {c : Claim} {p : Promise} : r.tree.promise c = some p ↔ r.man.at ⟨.promise, c⟩ = some (.promise p) := by
  unfold Tree.promise
  show (match r.man.at ⟨.promise, c⟩ with | some (.promise p) => some p | _ => none) = some p ↔ _
  cases r.man.at ⟨.promise, c⟩ with
  | none => simp
  | some e => cases e <;> simp

/-- The claims of the files are those with a promise in the manifest. -/
theorem claims_iff {r : Reading} {c : Claim} : c ∈ r.claims ↔ ∃ p, r.tree.promise c = some p := by
  rw [promise_eq]
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    cases hf : r.stated.find? fun x => x.1 == s.1 with
    | none => exact absurd (List.find?_eq_none.1 hf s hs) (by simp)
    | some x => exact ⟨x.2, rfl⟩
  · rintro ⟨p, h⟩
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact List.mem_map.2 ⟨s, List.mem_of_find?_eq_some hs, by simpa using List.find?_some hs⟩

/-- **The names in the manifest are those of the roles that the jobs play**: of an engine, a tier and a purpose each. -/
theorem mem_roles {r : Reading} {c : Claim} {x : Nat} : x ∈ r.roles c ↔
    ∃ t : Tier, ∃ k ∈ r.asks t c, ∃ ρ : Role, roleOf t k = some ρ ∧ ρ.name = x := by
  have all : ∀ t : Tier, t ∈ Tier.d.upTo := fun t => by cases t <;> decide
  simp only [Reading.roles, FSet.mem_of, List.mem_flatMap, List.mem_filterMap, Reading.own, List.mem_filter, Option.map_eq_some_iff]
  constructor
  · rintro ⟨t, _, k, ⟨hk, _⟩, ρ, h, e⟩; exact ⟨t, k, hk, ρ, h, e⟩
  · rintro ⟨t, k, hk, ρ, h, e⟩; exact ⟨t, all t, k, ⟨hk, by simp [h]⟩, ρ, h, e⟩

/-! ## What a step does to a run -/

/-- What may become of a run in one step. -/
inductive Change (w : World) (st : State) (n : Nat) (g : Going) : Event → Going → Prop
  | none (e : Event) : Change w st n g e g
  | heard (f : Found) (on : g.phase = .running) (valid : (g.run w.toSources n).valid f = true) :
      Change w st n g (.admit n f) { g with found := g.found ++ [f] }
  | ended (X : List Err) (on : g.phase = .running) : Change w st n g (.complete n X) { g with
      errors := X, phase := if (({ g with errors := X } : Going).outcome w.toSources n).1 == .green then .passed else .failed }
  | stopped (on : g.phase = .running) : Change w st n g (.stop n) { g with phase := .stopped }
  | published (may : publishable {} w st n g = true) : Change w st n g (.publish n) { g with phase := .published }

/-- A run as it begins. -/
def begins (w : World) (st : State) (c : Nat) (t : Tier) : Going :=
  { commit := c, tier := t, again := replays {} w.toSources st c, bases := basesNow {} w.toSources st c }

theorem at_get {st : State} {m n : Nat} {g g' : Going} (h : st.runs[n]? = some g) :
    (st.at m g').runs[n]? = some (if m = n then g' else g) := by
  have hl : n < st.runs.length := (List.getElem?_eq_some_iff.1 h).1
  simp only [State.at, List.getElem?_set]
  by_cases e : m = n
  · subst e; simp [hl]
  · simp [e, h]

theorem at_none {st : State} {m n : Nat} {g' : Going} (h : st.runs[n]? = none) : (st.at m g').runs[n]? = none := by
  simp only [State.at, List.getElem?_eq_none_iff, List.length_set] at *; exact h

/-- **No run is ever taken away**, and a step changes one in no way but these. -/
theorem step_keeps {w : World} {st : State} {n : Nat} {g : Going} (h : st.runs[n]? = some g) (e : Event) :
    ∃ g', (step {} w st e).runs[n]? = some g' ∧ Change w st n g e g' := by
  have stay : ∀ {e}, ∃ g', st.runs[n]? = some g' ∧ Change w st n g e g' := ⟨g, h, .none _⟩
  have other : ∀ {e} m (y : Going), (m = n → Change w st n g e y) →
      ∃ g', (st.at m y).runs[n]? = some g' ∧ Change w st n g e g' := fun m y hy => by
    refine ⟨_, at_get h, ?_⟩
    by_cases e : m = n
    · rw [ite_eq_left e]; exact hy e
    · rw [ite_eq_right e]; exact .none _
  cases e with
  | start c t =>
    simp only [step]; split
    · exact ⟨g, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, .none _⟩
    · exact stay
  | admit m f =>
    simp only [step]; split
    · rename_i x hx; split
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact other m _ fun e => by subst e; rw [h] at hx; cases hx; exact .heard f hc.1 hc.2
      · exact stay
    · exact stay
  | complete m X =>
    simp only [step]; split
    · rename_i x hx; split
      · rename_i hc
        exact other m _ fun e => by subst e; rw [h] at hx; cases hx; exact .ended X (by simpa using hc)
      · exact stay
    · exact stay
  | stop m =>
    simp only [step]; split
    · rename_i x hx; split
      · rename_i hc
        exact other m _ fun e => by subst e; rw [h] at hx; cases hx; exact .stopped (by simpa using hc)
      · exact stay
    · exact stay
  | publish m =>
    simp only [step]; split
    · rename_i x hx; split
      · rename_i hc
        exact other m _ fun e => by subst e; rw [h] at hx; cases hx; exact .published hc
      · exact stay
    · exact stay
  | acknowledge m =>
    simp only [step]; split
    · split
      · split <;> exact stay
      · exact stay
    · exact stay

/-- And a run that was not there has just begun. -/
theorem step_new {w : World} {st : State} {n : Nat} {g' : Going} {e : Event} (h : (step {} w st e).runs[n]? = some g')
    (new : st.runs[n]? = none) : ∃ c t, t.server = true ∧ w.serves c = true ∧ g' = begins w st c t := by
  have no : ∀ {P : Prop}, st.runs[n]? = some g' → P := fun h' => by rw [new] at h'; cases h'
  have no' : ∀ {P : Prop} {m y}, (st.at m y).runs[n]? = some g' → P := fun h' => by rw [at_none new] at h'; cases h'
  cases e with
  | start c t =>
    simp only [step] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      rw [List.getElem?_append_right (List.getElem?_eq_none_iff.1 new)] at h
      have hl := (List.getElem?_eq_some_iff.1 h).1
      have h0 : n - st.runs.length = 0 := by simpa using hl
      rw [h0] at h; cases h
      exact ⟨c, t, hc.1, hc.2, rfl⟩
    · exact no h
  | admit m f => simp only [step] at h; repeat' split at h
                 all_goals first | exact no h | exact no' h
  | complete m X => simp only [step] at h; repeat' split at h
                    all_goals first | exact no h | exact no' h
  | stop m => simp only [step] at h; repeat' split at h
              all_goals first | exact no h | exact no' h
  | publish m => simp only [step] at h; repeat' split at h
                 all_goals first | exact no h | exact no' h
  | acknowledge m => simp only [step] at h; repeat' split at h
                     all_goals exact no h

/-- What holds of a run as it begins, and is kept by each change, holds of each run of a reachable state. -/
theorem each_run {w : World} {P : Nat → Going → Prop}
    (first : ∀ st c t n, t.server = true → w.serves c = true → P n (begins w st c t))
    (next : ∀ st n g e g', P n g → Change w st n g e g' → P n g') {st : State} (at_ : Reachable w st) :
    ∀ n g, st.runs[n]? = some g → P n g := by
  induction at_ with
  | start => intro n g h; cases h
  | @step st _ e ih =>
    intro n g' h
    cases old : st.runs[n]? with
    | none => obtain ⟨c, t, h1, h2, rfl⟩ := step_new h old; exact first _ _ _ _ h1 h2
    | some g =>
      obtain ⟨g'', h', ch⟩ := step_keeps (w := w) old e
      rw [h] at h'; cases h'
      exact next _ _ _ _ _ (ih _ _ old) ch

/-! ## Runs -/

/-- What is so of each run. -/
structure Sound (w : World) (n : Nat) (g : Going) : Prop where
  server : g.tier.server = true
  tool : w.serves g.commit = true
  /-- the ledger asked only about claims that the commit has -/
  again : ∀ j ∈ g.again, j.claim ∈ (w.of g.commit).claims
  admitted : ∀ f ∈ g.found, (g.run w.toSources n).valid f = true
  green : g.phase = .passed ∨ g.phase = .published → (g.outcome w.toSources n).1 = .green
  red : g.phase = .failed → (g.outcome w.toSources n).1 = .red
  last : g.phase = .published → g.tier = .d

/-- What the condition of publication says, clause by clause. -/
structure MayPublish (w : World) (st : State) (n : Nat) (g : Going) : Prop where
  passed : g.phase = .passed
  tier : g.tier = .d
  new : g.commit ∉ st.released
  onward : ∀ r ∈ st.released, g.commit ∉ (w.git.val r).behind
  tools : w.says.val g.commit = (w.of g.commit).man
  bases : g.bases = Server.bases w.git.val st.released g.commit
  again : ∀ j ∈ replays {} w.toSources st g.commit, j ∈ g.again
  looser : ∀ k ∈ (report {} w.toSources st n g (Server.bases w.git.val st.released g.commit)).looser, ∃ x ∈ st.reads, x.commit = g.commit ∧ k ∈ x.looser
  listed : (report {} w.toSources st n g (Server.bases w.git.val st.released g.commit)).listed = []

theorem may_publish {w : World} {st : State} {n : Nat} {g : Going} (h : publishable {} w st n g = true) : MayPublish w st n g := by
  simp only [publishable, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.true_and, Bool.not_true, Bool.false_or, ite_true,
    List.all_eq_true, List.contains_iff_mem, Report.count, unread, Nat.add_eq_zero_iff, distinct_zero, List.map_eq_nil_iff,
    List.length_eq_zero_iff, List.filter_eq_nil_iff, basesNow] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩ := h
  refine ⟨h1, h2, fun hc => ?_, fun r hr hc => ?_, h4, h5, h6, fun k hk => ?_, h8⟩
  · rw [← List.contains_iff_mem, h3] at hc; cases hc
  · exact absurd (List.contains_iff_mem.2 hc) (List.any_eq_false.1 h3' r hr)
  · have := h7 k hk
    simpa using this

theorem sound {w : World} {st : State} (at_ : Reachable w st) : ∀ n g, st.runs[n]? = some g → Sound w n g := by
  refine each_run (fun st c t n h1 h2 => ?_) (fun st n g e g' h ch => ?_) at_
  · refine ⟨h1, h2, fun j hj => ?_, fun f hf => (List.not_mem_nil hf).elim, ?_, ?_, ?_⟩
    · obtain ⟨_, _, _, _, hp, _, rfl⟩ := replays_exact.1 hj
      exact claims_iff.2 hp
    all_goals simp [begins]
  · cases ch with
    | none => exact h
    | heard f on valid =>
      refine ⟨h.server, h.tool, h.again, fun f' hf => ?_, ?_, ?_, ?_⟩
      · rcases List.mem_append.1 hf with hf | hf
        · exact h.admitted f' hf
        · cases List.mem_singleton.1 hf; exact valid
      all_goals simp [on]
    | ended X on =>
      refine ⟨h.server, h.tool, h.again, h.admitted, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
      · show (({ g with errors := X } : Going).outcome w.toSources n).1 = .green
        simp only at hp; split at hp
        · rename_i e; exact beq_iff_eq.1 e
        · simp at hp
      · show (({ g with errors := X } : Going).outcome w.toSources n).1 = .red
        simp only at hp; split at hp
        · cases hp
        · rename_i e; cases hc : (({ g with errors := X } : Going).outcome w.toSources n).1 with
          | red => rfl
          | green => exact absurd (beq_iff_eq.2 hc) e
      · simp only at hp; split at hp <;> cases hp
    | stopped on => exact ⟨h.server, h.tool, h.again, h.admitted, by simp, by simp, by simp⟩
    | published may =>
      have m := may_publish may
      exact ⟨h.server, h.tool, h.again, h.admitted, fun _ => h.green (.inl m.passed), by simp, fun _ => m.tier⟩

/-- **A run that has ended is frozen.** Whatever happens after that, its records, its errors and all else of it are as they were. Its
phase too, but that one that passed may be published. -/
theorem frozen {w : World} {n : Nat} {g : Going} (events : List Event) {st : State} (here : st.runs[n]? = some g) (ended : g.phase ≠ .running) :
    ∃ p, (events.foldl (step {} w) st).runs[n]? = some { g with phase := p } ∧ (p = g.phase ∨ g.phase = .passed ∧ p = .published) := by
  induction events generalizing st g with
  | nil => exact ⟨g.phase, here, .inl rfl⟩
  | cons e events ih =>
    obtain ⟨g', h', ch⟩ := step_keeps (w := w) here e
    cases ch with
    | none => exact ih h' ended
    | heard _ on _ => exact absurd on ended
    | ended _ on => exact absurd on ended
    | stopped on => exact absurd on ended
    | published may =>
      obtain ⟨p, h, hp⟩ := ih h' (by simp)
      refine ⟨p, h, .inr ⟨(may_publish may).passed, ?_⟩⟩
      rcases hp with hp | ⟨hp, _⟩
      · exact hp
      · cases hp

/-- **A record that comes after the end changes nothing at all.** -/
theorem nothing_is_heard_after_the_end {w : World} {st : State} {n : Nat} {g : Going} (here : st.runs[n]? = some g) (ended : g.phase ≠ .running)
    (f : Found) : step {} w st (.admit n f) = st := by
  simp [step, here, ended]

/-- **The verdict and the ledger are of one thing, in every state.** A run that came to its end was green exactly when it had no
error, each of its tiers asked for something, and it left nothing that was not met. -/
theorem green_leaves_no_entry {w : World} {st : State} (at_ : Reachable w st) {n : Nat} {g : Going} (here : st.runs[n]? = some g)
    (ended : g.phase ≠ .running ∧ g.phase ≠ .stopped) : g.phase ≠ .failed ↔ g.errors = [] ∧
      (∀ s, s.le g.tier → asked (owedAt (w.of g.commit).min (w.of g.commit).claims s) = true) ∧ (g.outcome w.toSources n).2 = [] := by
  have h := sound at_ n g here
  refine Iff.trans ?_ (verdict_and_ledger h.again)
  constructor
  · intro hp; exact h.green (by revert hp ended; cases g.phase <;> simp)
  · intro hg hp; have := (h.red hp).symm.trans hg; cases this

theorem mem_ledger {s : Sources} {st : State} {x : Row} : x ∈ ledger {} s st ↔ ∃ n : Nat, ∃ g : Going, st.runs[n]? = some g ∧ x ∈ g.rows s n := by
  simp only [ledger, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨g, n, h, hx⟩ => ⟨n, g, h, hx⟩, fun ⟨n, g, h, hx⟩ => ⟨g, n, h, hx⟩⟩

theorem mem_rows {s : Sources} {n : Nat} {g : Going} {x : Row} : x ∈ g.rows s n ↔ ∃ m ∈ (g.outcome s n).2,
    (g.phase ≠ .running ∨ Failure.isRefuted m.failure = true) ∧ ∃ p, (s.of g.commit).tree.promise m.claim = some p ∧
      x = ⟨m.tier, m.asked, ⟨n, (s.of g.commit).tree.what m.claim p (resolved (s.of g.commit).fails m.claim m.failure)⟩⟩ := by
  simp only [Going.rows, List.mem_filterMap, List.mem_filter, Tree.entry, Option.map_map, Option.map_eq_some_iff, Bool.or_eq_true, bne_iff_ne, and_assoc]
  exact exists_congr fun m => and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun p => and_congr Iff.rfl eq_comm))

/-- What was missed is missed of a claim that the commit states. -/
theorem missed_is_stated {w : World} {n : Nat} {g : Going} {m : Missed} (h : m ∈ (g.outcome w.toSources n).2) :
    ∃ p, (w.of g.commit).tree.promise m.claim = some p := by
  obtain ⟨_, _, hf⟩ := mem_missed.1 h
  obtain ⟨_, ho, _⟩ := failures_exact.1 hf
  exact claims_iff.1 (mem_owedAt.1 ho).1

/-- **Whatever a run did not see met has an entry, at each tier.** A counterexample has it at once, and anything else when the
run has ended, however it did. The entry has the tier that failed, the minimum that was asked for there, and the whole promise. -/
theorem missed_is_kept {w : World} {st : State} {n : Nat} {g : Going} (here : st.runs[n]? = some g) {m : Missed}
    (missed : m ∈ (g.outcome w.toSources n).2) (ended : g.phase ≠ .running ∨ Failure.isRefuted m.failure = true) :
    ∃ p, (w.of g.commit).tree.promise m.claim = some p ∧ (⟨m.tier, m.asked, ⟨n, (w.of g.commit).tree.what m.claim p
      (resolved (w.of g.commit).fails m.claim m.failure)⟩⟩ : Row) ∈ ledger {} w.toSources st := by
  obtain ⟨p, hp⟩ := missed_is_stated missed
  exact ⟨p, hp, mem_ledger.2 ⟨n, g, here, mem_rows.2 ⟨m, missed, ended, p, hp, rfl⟩⟩⟩

/-- **Nothing is ever taken out of the ledger.** -/
theorem ledger_only_grows {w : World} {st : State} {x : Row} (h : x ∈ ledger {} w.toSources st) (e : Event) :
    x ∈ ledger {} w.toSources (step {} w st e) := by
  obtain ⟨n, g, hg, hx⟩ := mem_ledger.1 h
  obtain ⟨g', hg', ch⟩ := step_keeps (w := w) hg e
  refine mem_ledger.2 ⟨n, g', hg', ?_⟩
  obtain ⟨m, hm, he, p, hp, rfl⟩ := mem_rows.1 hx
  cases ch with
  | none => exact hx
  | heard f on _ =>
    have he := he.resolve_left (absurd on)
    refine mem_rows.2 ⟨m, ?_, .inr he, p, hp, rfl⟩
    obtain ⟨h1, h2, hf⟩ := mem_missed.1 hm
    refine mem_missed.2 ⟨h1, h2, ?_⟩
    obtain ⟨m', ho, h⟩ := failures_exact.1 hf
    refine failures_exact.2 ⟨m', ho, .inl ?_⟩
    rcases h with ⟨y, hy, r, hr, hc⟩ | ⟨_, hy, _⟩ | ⟨hy, _⟩
    · obtain ⟨f', hf', hv, rfl⟩ := mem_admit.1 hr
      exact ⟨y, hy, _, mem_admit.2 ⟨f', List.mem_append_left _ hf', hv, rfl⟩, hc⟩
    · rw [hy] at he; cases he
    · rw [hy] at he; cases he
  | ended X on => exact mem_rows.2 ⟨m, hm, .inr (he.resolve_left (absurd on)), p, hp, rfl⟩
  | stopped on => exact mem_rows.2 ⟨m, hm, .inl (by simp), p, hp, rfl⟩
  | published _ => exact mem_rows.2 ⟨m, hm, .inl (by simp), p, hp, rfl⟩

/-! ## Releases -/

theorem mem_released {st : State} {c : Nat} : c ∈ st.released ↔ ∃ n : Nat, ∃ g : Going, st.runs[n]? = some g ∧ g.phase = .published ∧ g.commit = c := by
  simp only [State.released, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨g, ⟨hg, hp⟩, hc⟩; obtain ⟨n, h⟩ := List.getElem?_of_mem hg; exact ⟨n, g, h, hp, hc⟩
  · rintro ⟨n, g, h, hp, hc⟩; exact ⟨g, ⟨List.mem_of_getElem? h, hp⟩, hc⟩

/-- **A release is of a run that passed, and the condition held in the state before it.** So a run that is not at its end, was stopped
or was red is never published. What it was counted against are the bases of the releases at that moment. -/
theorem release_from_passed {w : World} {st : State} {e : Event} {n : Nat} {g g' : Going} (was : st.runs[n]? = some g) (not : g.phase ≠ .published)
    (is : (step {} w st e).runs[n]? = some g') (published : g'.phase = .published) : e = .publish n ∧ MayPublish w st n g := by
  obtain ⟨g'', h, ch⟩ := step_keeps (w := w) was e
  rw [is] at h; cases h
  cases ch with
  | none => exact absurd published not
  | heard _ on _ => rw [on] at published; cases published
  | ended _ _ => simp only at published; split at published <;> cases published
  | stopped _ => cases published
  | published may => exact ⟨rfl, may_publish may⟩

/-- **A commit is released once.** Two published runs of one commit are one run. -/
theorem released_once {w : World} {st : State} (at_ : Reachable w st) {n n' : Nat} {g g' : Going} (h : st.runs[n]? = some g)
    (h' : st.runs[n']? = some g') (p : g.phase = .published) (p' : g'.phase = .published) (same : g.commit = g'.commit) : n = n' := by
  induction at_ generalizing n n' g g' with
  | start => cases h
  | @step st _ e ih =>
    have was : ∀ {m x}, (step {} w st e).runs[m]? = some x → x.phase = .published →
        ∃ y, st.runs[m]? = some y ∧ y.commit = x.commit ∧ (y.phase = .published ∨ e = .publish m ∧ y.commit ∉ st.released) := by
      intro m x hx px
      cases old : st.runs[m]? with
      | none => obtain ⟨_, _, _, _, rfl⟩ := step_new hx old; cases px
      | some y =>
        obtain ⟨x', hx', ch⟩ := step_keeps (w := w) old e
        rw [hx] at hx'; cases hx'
        refine ⟨y, rfl, by cases ch <;> rfl, ?_⟩
        by_cases hy : y.phase = .published
        · exact .inl hy
        · obtain ⟨he, may⟩ := release_from_passed old hy hx px
          exact .inr ⟨he, may.new⟩
    obtain ⟨y, hy, cy, ky⟩ := was h p
    obtain ⟨y', hy', cy', ky'⟩ := was h' p'
    have same' : y.commit = y'.commit := by rw [cy, cy', same]
    rcases ky with py | ⟨e1, ny⟩ <;> rcases ky' with py' | ⟨e2, ny'⟩
    · exact ih hy hy' py py' same'
    · exact absurd (mem_released.2 ⟨n, y, hy, py, same'⟩) ny'
    · exact absurd (mem_released.2 ⟨n', y', hy', py', same'.symm⟩) ny
    · rw [e1] at e2; injection e2

/-- **To publish a commit that is a release, or that a release has behind it, changes nothing.** -/
theorem republishing_changes_nothing {w : World} {st : State} {n : Nat} {g : Going} (here : st.runs[n]? = some g)
    (old : g.commit ∈ st.released ∨ ∃ r ∈ st.released, g.commit ∈ (w.git.val r).behind) : step {} w st (.publish n) = st := by
  simp only [step, here]
  split
  · rename_i h
    rcases old with old | ⟨r, hr, old⟩
    · exact absurd old (may_publish h).new
    · exact absurd old ((may_publish h).onward r hr)
  · rfl

/-! ## The bases -/

theorem mem_tips {git : Nat → Git} {set : List Nat} {b : Nat} : b ∈ tips git set ↔ b ∈ set ∧ ∀ r ∈ set, b ∉ (git r).behind := by
  simp [tips]

theorem mem_bases {git : Nat → Git} {released : List Nat} {c b : Nat} :
    let line (l : Nat) := released.filter fun r => (git r).line == l
    let behind := tips git (released.filter (git c).behind.contains)
    b ∈ bases git released c ↔ b ∈ behind ∨ (∃ x ∈ behind, b ∈ tips git (line (git x).line)) ∨ b ∈ tips git (line (git c).line) ∨
      ((line (git c).line = [] ∨ behind = []) ∧ b ∈ tips git released) := by
  have sub : ∀ {f : Nat → Bool}, b ∈ tips git (released.filter f) → b ∈ released := fun h => (List.mem_filter.1 (mem_tips.1 h).1).1
  simp only [bases, List.mem_filter, List.contains_iff_mem, List.mem_append, List.mem_flatMap, List.mem_ite_nil_right, Bool.or_eq_true,
    List.isEmpty_iff, or_assoc]
  refine ⟨(·.2), fun h => ⟨?_, h⟩⟩
  rcases h with h | ⟨_, _, h⟩ | h | ⟨_, h⟩
  · exact sub h
  · exact sub h
  · exact sub h
  · exact (mem_tips.1 h).1

/-- **A base is a release.** -/
theorem bases_are_releases {git : Nat → Git} {released : List Nat} {c b : Nat} (h : b ∈ bases git released c) : b ∈ released := (List.mem_filter.1 h).1

/-- **When something was published does not choose the bases.** The same releases in any order, each as often as you like, give
the same bases. -/
theorem bases_by_set {git : Nat → Git} {released released' : List Nat} (same : ∀ r, r ∈ released ↔ r ∈ released') {c b : Nat} :
    b ∈ bases git released c ↔ b ∈ bases git released' c := by
  have part : ∀ f : Nat → Bool, ∀ r, r ∈ released.filter f ↔ r ∈ released'.filter f := fun f r => by simp [same]
  have tip : ∀ {l l' : List Nat}, (∀ r, r ∈ l ↔ r ∈ l') → ∀ r, r ∈ tips git l ↔ r ∈ tips git l' := fun h r => by simp only [mem_tips, h]
  have empty : ∀ {l l' : List Nat}, (∀ r, r ∈ l ↔ r ∈ l') → (l = [] ↔ l' = []) := fun h => by simp only [List.eq_nil_iff_forall_not_mem, h]
  simp only [mem_bases, tip (part _), tip same, empty (part _), empty (tip (part (git c).behind.contains))]

/-- **The first release of a line**, and a commit with no release behind it, have as a base each release that no other has behind it. -/
theorem first_of_a_line_bases {git : Nat → Git} {released : List Nat} {c : Nat}
    (new : (∀ r ∈ released, (git r).line ≠ (git c).line) ∨ ∀ r ∈ released, r ∉ (git c).behind) :
    ∀ b ∈ tips git released, b ∈ bases git released c := fun b hb =>
  mem_bases.2 (.inr (.inr (.inr ⟨new.imp (fun h => by simpa [List.filter_eq_nil_iff] using h) fun h => by
    rw [show released.filter (git c).behind.contains = [] by simpa [List.filter_eq_nil_iff] using h]; rfl, hb⟩)))

/-- What the commits behind a commit are, in a repository: none has itself behind it, and what is behind a commit that is behind is
behind. -/
structure Git.Ordered (git : Nat → Git) : Prop where
  irrefl : ∀ c, c ∉ (git c).behind
  trans : ∀ a b c, a ∈ (git b).behind → b ∈ (git c).behind → a ∈ (git c).behind

/-- Above each commit of a list there is a tip of it. -/
theorem top {git : Nat → Git} (ord : Git.Ordered git) (l : List Nat) (k : Nat) : ∀ r ∈ l, (l.filter fun x => (git x).behind.contains r).length ≤ k →
    ∃ b ∈ tips git l, b = r ∨ r ∈ (git b).behind := by
  induction k with
  | zero =>
    intro r hr h
    have h := List.filter_eq_nil_iff.1 (List.length_eq_zero_iff.1 (Nat.le_zero.1 h))
    exact ⟨r, mem_tips.2 ⟨hr, fun x hx hb => h x hx (List.contains_iff_mem.2 hb)⟩, .inl rfl⟩
  | succ k ih =>
    intro r hr h
    by_cases no : ∀ x ∈ l, r ∉ (git x).behind
    · exact ⟨r, mem_tips.2 ⟨hr, no⟩, .inl rfl⟩
    · simp only [Classical.not_forall, Classical.not_not] at no
      obtain ⟨y, hy, hb⟩ := no
      have sub : (l.filter fun x => (git x).behind.contains y) =
          (l.filter fun x => (git x).behind.contains r).filter fun x => (git x).behind.contains y := by
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        cases hx : (git x).behind.contains y with
        | false => simp
        | true => simpa using ord.trans _ _ _ hb (List.contains_iff_mem.1 hx)
      have less : (l.filter fun x => (git x).behind.contains y).length < (l.filter fun x => (git x).behind.contains r).length := by
        rw [sub]
        exact List.length_filter_lt_length_iff_exists.2 ⟨y, List.mem_filter.2 ⟨hy, List.contains_iff_mem.2 hb⟩, by simpa using ord.irrefl y⟩
      obtain ⟨b, hb', h1⟩ := ih y hy (by omega)
      refine ⟨b, hb', .inr ?_⟩
      rcases h1 with rfl | h1
      · exact hb
      · exact ord.trans _ _ _ hb h1

/-- **No release is passed over.** Each release behind the commit is a base, or a base has it behind. So is each release of its line, and of
the line of each last release behind it; and for the first release of a line, and for a commit with no release behind it, each release of all. -/
theorem each_release_has_a_base {git : Nat → Git} (ord : Git.Ordered git) {released : List Nat} {c r : Nat} (hr : r ∈ released)
    (here : r ∈ (git c).behind ∨ (git r).line = (git c).line ∨ (∃ x ∈ tips git (released.filter (git c).behind.contains), (git r).line = (git x).line) ∨ (∀ x ∈ released, (git x).line ≠ (git c).line) ∨ ∀ x ∈ released, x ∉ (git c).behind) :
    ∃ b ∈ bases git released c, b = r ∨ r ∈ (git b).behind := by
  have go : ∀ l : List Nat, r ∈ l → (∀ b ∈ tips git l, b ∈ bases git released c) → ∃ b ∈ bases git released c, b = r ∨ r ∈ (git b).behind :=
    fun l hl h => have ⟨b, hb, h'⟩ := top ord l _ r hl (Nat.le_refl _); ⟨b, h b hb, h'⟩
  rcases here with h | h | ⟨x, hx, h⟩ | h
  · exact go (released.filter (git c).behind.contains) (by simpa [hr] using h) fun b hb => mem_bases.2 (.inl hb)
  · exact go (released.filter fun r => (git r).line == (git c).line) (by simpa [hr] using h) fun b hb => mem_bases.2 (.inr (.inr (.inl hb)))
  · exact go (released.filter fun r => (git r).line == (git x).line) (by simpa [hr] using h) fun b hb => mem_bases.2 (.inr (.inl ⟨x, hx, hb⟩))
  · exact go released hr (first_of_a_line_bases h)

/-! ## What a release keeps -/

theorem mem_binding {s : Sources} {st : State} {c : Nat} {x : Row} :
    x ∈ binding {} s st c ↔ x ∈ ledger {} s st ∧ settled (st.acks s) (s.of c).tree x.entry = false := by simp [binding]

/-- The owner acknowledged a list with this entry. If the commit has the code that failed, so had the one that was acknowledged. -/
def ReadOf (s : Sources) (st : State) (commit : Nat) (e : Ledger.Entry) : Prop := ∃ x ∈ st.reads, e ∈ x.listed ∧
  ((s.of commit).code e.what.claim = e.what.code → (s.of x.commit).code e.what.claim = e.what.code)

/-- **What is in the ledger is in each release, or was read.** Take any entry when a commit is released. The owner read a list with
it. Or it binds, and it is a counterexample, and the function of the release passes the old statement; or the release has the claim, with a
promise at least as tight, with each of the tasks, and with no less asked at the tier that failed. -/
theorem release_keeps {w : World} {st : State} {n : Nat} {g : Going} (may : MayPublish w st n g) {x : Row} (hx : x ∈ ledger {} w.toSources st) :
    ReadOf w.toSources st g.commit x.entry ∨ x ∈ binding {} w.toSources st g.commit ∧ (excused (w.of g.commit).old x.entry = true ∨
      parted (w.of g.commit).tree x.entry = false ∧ x.asked.le ((w.of g.commit).min x.tier x.entry.what.claim) = true) := by
  cases hs : settled (st.acks w.toSources) (w.of g.commit).tree x.entry with
  | true =>
    obtain ⟨a, ha, hl, hc⟩ := settled_iff.1 hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact .inl ⟨r, hr, hl, hc⟩
  | false =>
    have bind := mem_binding.2 ⟨hx, hs⟩
    refine .inr ⟨bind, ?_⟩
    have no := List.filter_eq_nil_iff.1 may.listed x bind
    simp only [Reading.drops, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and] at no
    cases he : excused (w.of g.commit).old x.entry with
    | true => exact .inl rfl
    | false =>
      refine .inr ⟨?_, ?_⟩
      · rw [← Bool.not_eq_true]; exact fun h => no (.inl h) he
      · rw [← Bool.not_eq_false]; exact fun h => no (.inr h) he

theorem upTo_d (t : Tier) : t.le .d := by cases t <;> decide

/-- **What a run did not see met is not dropped in silence.** A run has ended, in any way, and did not see a claim met at some tier: a job had
no answer, or too little was shown. A commit is released later. Then the owner read a list with that entry. Or the release
has the claim with a promise at least as tight and every task of it, and its run met the minimum that the failed tier had asked for, with what
that tier admits. -/
theorem no_silent_drop {w : World} {st : State} (at_ : Reachable w st) {n : Nat} {g : Going} (here : st.runs[n]? = some g)
    (may : MayPublish w st n g) {n' : Nat} {g' : Going} (ran : st.runs[n']? = some g') (ended : g'.phase ≠ .running) {m : Missed}
    (missed : m ∈ (g'.outcome w.toSources n').2) (kind : Failure.isRefuted m.failure = false) :
    ∃ p, (w.of g'.commit).tree.promise m.claim = some p ∧
      (ReadOf w.toSources st g.commit ⟨n', (w.of g'.commit).tree.what m.claim p m.failure⟩ ∨
      ∃ p', (w.of g.commit).tree.promise m.claim = some p' ∧ AtLeast (.promise p') (.promise p) ∧
        ((w.of g'.commit).tree.tasks m.claim).sub ((w.of g.commit).tree.tasks m.claim) = true ∧
        Sat ((runAt (w.of g.commit).own (w.of g.commit).min (w.of g.commit).claims g.again (g.run w.toSources n) m.tier).admit g.found) m.claim m.asked) := by
  obtain ⟨p, hp, hx⟩ := missed_is_kept (w := w) ran missed (.inl ended)
  have hf : resolved (w.of g'.commit).fails m.claim m.failure = m.failure := by revert kind; cases m.failure <;> simp [resolved, Failure.isRefuted]
  rw [hf] at hx
  refine ⟨p, hp, ?_⟩
  rcases release_keeps may hx with h | ⟨_, h | ⟨h, hl⟩⟩
  · exact .inl h
  · exfalso; revert h kind; cases hm : m.failure <;> simp [excused, Tree.what, Failure.isRefuted]
  · refine .inr ?_
    simp only [parted, Tree.what] at h
    split at h
    · cases h
    · rename_i p' hp'
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      refine ⟨p', hp', of_decide_eq_true h.1.1, h.1.2, ?_⟩
      have green := (sound at_ n g here).green (.inl may.passed)
      have hj := judgeAt_green.1 green m.tier (may.tier ▸ upTo_d _)
      exact sat_lower hl (((judge_spec _ _ _ _).1 hj).allSatisfied _ _ (mem_owedAt.2 ⟨claims_iff.2 ⟨p', hp'⟩, rfl⟩))

/-- Which input breaks which law on which code. It is the truth, and nothing that the server has. -/
abbrev Breaks := (meaning domain : Nat) → (code : Option Nat) → (witness : Nat) → Prop

/-- **What has to be right outside the server.** The tool of the base runs an input on a commit, and it does what it says. And an engine that
reports that an input holds, where the ledger asked for it, is right. -/
structure Honest (breaks : Breaks) (w : World) (st : State) : Prop where
  fails : ∀ c k y p, (w.of c).tree.promise k = some p → (w.of c).fails k y = true → breaks p.meaning p.domain ((w.of c).code k) y
  old : ∀ c (e : Ledger.Entry) y, e.what.failure = .refuted y → (w.of c).old e = some true →
    ¬ breaks e.what.promise.meaning e.what.promise.domain ((w.of c).code e.what.claim) y
  replays : ∀ n : Nat, ∀ g : Going, st.runs[n]? = some g → ∀ f ∈ g.found, ∀ y p, f.record.job.task.purpose = .replay y →
    (w.of g.commit).tree.promise f.record.job.claim = some p → (∃ k b a, f.record.ev = .held k b a) →
    ¬ breaks p.meaning p.domain ((w.of g.commit).code f.record.job.claim) y

/-- **Code that a run refuted is not released in silence.** A run found a counterexample to a claim, at any tier, and it went on, ended
or was stopped. A commit is released later that has the same code under that name, whatever it says of it. Then the owner read a list with
that counterexample, of a commit with that code. -/
theorem no_silent_release {breaks : Breaks} {w : World} {st : State} (at_ : Reachable w st) (honest : Honest breaks w st) {n : Nat} {g : Going}
    (here : st.runs[n]? = some g) (may : MayPublish w st n g) {n' : Nat} {g' : Going} (ran : st.runs[n']? = some g') {m : Missed}
    (missed : m ∈ (g'.outcome w.toSources n').2) {y : Nat} (refuted : m.failure = .refuted y)
    (same : (w.of g.commit).code m.claim = (w.of g'.commit).code m.claim) :
    ∃ x ∈ st.reads, (w.of x.commit).code m.claim = (w.of g'.commit).code m.claim ∧ ∃ e ∈ x.listed, e.run = n' ∧ e.what.claim = m.claim ∧
      (e.what.failure = .refuted y ∨ e.what.failure = .unresolved y) := by
  obtain ⟨p, hp, hx⟩ := missed_is_kept (w := w) ran missed (.inr (by rw [refuted]; rfl))
  have hf : resolved (w.of g'.commit).fails m.claim m.failure = if (w.of g'.commit).fails m.claim y then .refuted y else .unresolved y := by
    rw [refuted]; rfl
  rw [hf] at hx
  cases hr : (w.of g'.commit).fails m.claim y with
  | false =>
    simp only [hr] at hx
    rcases release_keeps may hx with ⟨x, hx, hl, hc⟩ | ⟨_, h | ⟨h, _⟩⟩
    · exact ⟨x, hx, hc same, _, hl, rfl, rfl, .inr rfl⟩
    · simp [excused, Tree.what] at h
    · simp only [parted, Tree.what] at h; split at h <;> simp at h
  | true =>
    simp only [hr, ite_true] at hx
    have breaks_ := honest.fails _ _ _ _ hp hr
    rcases release_keeps may hx with ⟨x, hx, hl, hc⟩ | ⟨bind, h | ⟨h, _⟩⟩
    · exact ⟨x, hx, hc same, _, hl, rfl, rfl, .inl rfl⟩
    · exfalso
      simp only [excused, Tree.what, beq_iff_eq] at h
      refine honest.old _ _ y rfl h ?_
      show breaks p.meaning p.domain ((w.of g.commit).code m.claim) y
      rw [same]; exact breaks_
    · exfalso
      simp only [parted, Tree.what] at h
      split at h
      · cases h
      · rename_i p' hp'
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
        obtain ⟨⟨h1, _⟩, ha⟩ := h
        obtain ⟨h1, h2, _⟩ := of_decide_eq_true h1
        have hj : Ledger.again (w.of g.commit).runner (w.of g.commit).limits m.claim y ∈ g.again := by
          exact may.again _ (replays_exact.2 ⟨_, List.mem_filter.2 ⟨List.mem_map_of_mem (f := Row.entry) bind, rfl⟩, y, rfl, ⟨p', hp'⟩, ha, rfl⟩)
        have green := (sound at_ n g here).green (.inl may.passed)
        have hg := (judge_spec _ _ _ _).1 (judgeAt_green.1 green .d (by rw [may.tier]; exact upTo_d _))
        obtain ⟨r, hr, e⟩ := hg.allConcluded _ (mem_plan.2 (.inr hj))
        obtain ⟨f, hf, _, rfl⟩ := mem_admit.1 hr
        have hc : f.record.job.claim = m.claim := by rw [e]; rfl
        have held : ∃ k b a, f.record.ev = .held k b a := by
          cases hev : f.record.ev with
          | refuted y' => exact absurd ⟨hc, y', hev⟩ ((hg.allSatisfied _ _ (mem_owedAt.2 ⟨claims_iff.2 ⟨p', hp'⟩, rfl⟩)).1 _ hr)
          | held k b a => exact ⟨k, b, a, rfl⟩
        refine honest.replays n g here f hf y p' (by rw [e]; rfl) (by rw [hc]; exact hp') held ?_
        rw [hc, h1, h2, same]; exact breaks_

/-- **The count is 0 exactly when no key got looser against any base and nothing is listed.** -/
theorem count_zero {r : Report} : r.count = 0 ↔ r.looser = [] ∧ r.listed = [] := by
  rw [Report.count, Nat.add_eq_zero_iff, List.length_eq_zero_iff, distinct_zero, List.map_eq_nil_iff]

/-- **The count of a release is 0, or the owner read what is in it.** For each of its bases, as they are when it is published: no key got
looser against the manifest that the base was released with, or the owner acknowledged for this commit that the key did. Where there is no release
the base is the empty manifest. -/
theorem release_is_counted {w : World} {st : State} {n : Nat} {g : Going} (may : MayPublish w st n g) :
    ∀ b ∈ st.against w.toSources (bases w.git.val st.released g.commit), ∀ k ∈ countedWith mark b.2 (g.man w.toSources n),
      ∃ x ∈ st.reads, x.commit = g.commit ∧ (b.1, k) ∈ x.looser := fun b hb k hk =>
  may.looser (b.1, k) (List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨k, hk, rfl⟩⟩)

/-- The manifests to compare with are those of the releases that are bases, and where there is no base the empty one. -/
theorem mem_against {s : Sources} {st : State} {bases : List Nat} {b : Option Nat × Man} : b ∈ st.against s bases ↔
    bases = [] ∧ b = (none, []) ∨ ∃ c ∈ bases, b = (some c, st.manOf s c) := by
  unfold State.against
  cases bases with
  | nil => simp
  | cons c l => simp [eq_comm]

/-- And the manifest of a release is that of its run. -/
theorem man_of_release {w : World} {st : State} (at_ : Reachable w st) {n : Nat} {g : Going} (here : st.runs[n]? = some g)
    (published : g.phase = .published) : st.manOf w.toSources g.commit = g.man w.toSources n := by
  unfold State.manOf
  cases hf : st.runs.zipIdx.find? fun (x, _) => x.phase == .published && x.commit == g.commit with
  | none => exact absurd (List.find?_eq_none.1 hf (g, n) (List.mem_zipIdx_iff_getElem?.2 here)) (by simp [published])
  | some x =>
    obtain ⟨g', n'⟩ := x
    have h := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have here' := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hf)
    obtain rfl := released_once at_ here here' published h.1 h.2.symm
    rw [here] at here'; cases here'; rfl

/-- **What counts as read is one report, whole.** Only an acknowledgement adds to it. It is of a run that was green at the last tier, and has
the report of that run against the bases of that moment: nothing that the owner was not shown, and nothing less. -/
theorem what_is_read {w : World} {st : State} {e : Event} {x : Read} (new : x ∈ (step {} w st e).reads) (not : x ∉ st.reads) :
    ∃ n g, e = .acknowledge n ∧ st.runs[n]? = some g ∧ g.phase = .passed ∧ g.tier = .d ∧ x.commit = g.commit ∧
      x.looser = (report {} w.toSources st n g (Server.bases w.git.val st.released g.commit)).looser ∧
      x.listed = (report {} w.toSources st n g (Server.bases w.git.val st.released g.commit)).listed.map (·.entry) := by
  cases e with
  | acknowledge n =>
    simp only [step] at new; split at new
    · rename_i g here; split at new
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        split at new
        · exact absurd new not
        · rcases List.mem_cons.1 new with rfl | h
          · exact ⟨n, g, rfl, here, hc.1, hc.2, rfl, rfl, rfl⟩
          · exact absurd h not
      · exact absurd new not
    · exact absurd new not
  | _ => simp only [step] at new; repeat' split at new
         all_goals exact absurd new not

/-- **An error ends a run red**, whatever was shown. -/
theorem an_error_is_red {w : World} {st : State} {n : Nat} {g : Going} {X : List Err} (here : st.runs[n]? = some g) (on : g.phase = .running)
    (error : X ≠ []) : (step {} w st (.complete n X)).runs[n]? = some { g with errors := X, phase := .failed } := by
  have red : (({ g with errors := X } : Going).outcome w.toSources n).1 ≠ .green := fun h => by
    have := (judgeAt_green.1 h .a (by cases g.tier <;> decide))
    exact error ((judge_spec _ _ _ _).1 this).noError
  simp only [step, here, on, beq_self_eq_true, ite_true]
  exact (at_get here).trans (by simpa [on] using red)

/-! ## The main line, and who said what -/

/-- **The base of the main line only moves on.** It is a run that was green, of a commit on that line; and when it moves, the last one is behind
the new one. -/
theorem main_moves_on {w : World} {st : State} {e : Event} {m m' : Nat} {last : Going} (was : st.main = some m) (here : st.runs[m]? = some last)
    (is : (step {} w st e).main = some m') : m' = m ∨ ∃ g, (step {} w st e).runs[m']? = some g ∧ g.phase = .passed ∧
      (w.git.val g.commit).main = true ∧ last.commit ∈ (w.git.val g.commit).behind := by
  have stay : st.main = some m' → ∀ {P}, m' = m ∨ P := fun h => .inl (Option.some.inj (h.symm.trans was))
  cases e with
  | complete n X =>
    simp only [step] at is ⊢; split at is
    · rename_i g hg
      split at is
      · rename_i on
        simp only at is; split at is
        · rename_i hc
          cases is
          simp only [Bool.and_eq_true] at hc
          have hx := at_get (m := m') (g' := { g with
            errors := X, phase := if (({ g with errors := X } : Going).outcome w.toSources m').1 == .green then .passed else .failed }) hg
          rw [ite_eq_left rfl] at hx
          refine .inr ⟨{ g with errors := X, phase := .passed }, ?_, rfl, hc.1.2, ?_⟩
          · rw [ite_eq_left on]; refine hx.trans ?_; rw [ite_eq_left hc.1.1]
          · have hs := hc.2
            simp only [againstMain, was, here, Option.bind_some] at hs
            split at hs
            · rename_i hb; exact List.contains_iff_mem.1 hb
            · cases hs
        · exact stay is
      · exact stay is
    · exact stay is
  | start c t => simp only [step] at is; split at is <;> exact stay is
  | admit n f => simp only [step] at is; repeat' split at is
                 all_goals exact stay is
  | stop n => simp only [step] at is; repeat' split at is
              all_goals exact stay is
  | publish n => simp only [step] at is; repeat' split at is
                 all_goals exact stay is
  | acknowledge n => simp only [step] at is; repeat' split at is
                     all_goals exact stay is

/-- **A number against the main line is against the last commit that qualified there**, and the candidate has it behind. -/
theorem against_the_last {s : Sources} {st : State} {n m k : Nat} {g last : Going} (main : st.main = some m) (here : st.runs[m]? = some last)
    (number : againstMain s st n g = some k) : last.commit ∈ (s.git.val g.commit).behind ∧ k = counted (last.man s m) (g.man s n) := by
  simp only [againstMain, main, here, Option.bind_some] at number
  split at number
  · rename_i h; exact ⟨List.contains_iff_mem.1 h, (Option.some.inj number).symm⟩
  · cases number

/-- **The tool of the candidate can stop a publication, and can do nothing else.** Two worlds differ in what it says alone. Each other event
gives the same state in both. If a publication does not, then one of them published nothing. -/
theorem candidates_tool_only_stops {w w' : World} (same : w.toSources = w'.toSources) (st : State) (e : Event) :
    step {} w st e = step {} w' st e ∨ ∃ n, e = .publish n ∧ (step {} w st e = st ∨ step {} w' st e = st) := by
  obtain ⟨s, says⟩ := w
  obtain ⟨s', says'⟩ := w'
  obtain rfl : s = s' := same
  cases e with
  | publish n =>
    simp only [step]
    split
    · rename_i g _
      by_cases h : publishable {} ⟨s, says⟩ st n g = true
      · by_cases h' : publishable {} ⟨s, says'⟩ st n g = true
        · exact .inl (by rw [ite_eq_left h, ite_eq_left h'])
        · exact .inr ⟨n, rfl, .inr (by rw [ite_eq_right h'])⟩
      · exact .inr ⟨n, rfl, .inl (by rw [ite_eq_right h])⟩
    · exact .inl rfl
  | _ => exact .inl rfl

end Spec3.Server
