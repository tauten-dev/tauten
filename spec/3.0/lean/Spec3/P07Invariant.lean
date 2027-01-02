import Spec3.P07Server
import Spec3.P07Oracle
import Spec3.P04Evidence
/-!
# Page 7: what holds in every state that the server can reach

`Reachable` is the states that the step of `P07Server` gives, from the empty one, for any events in any order. What is stated here is of
these states and of the steps from them. The baseline, the verdict of a run, its entries and its count are computed from the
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
  | confirmed (c : Claim) (x : Nat) (on : g.phase = .running) (fails : (w.of g.commit).fails c x = true) :
      Change w st n g (.confirm n c x) { g with confirmed := (c, x) :: g.confirmed }

/-- A run as it begins. -/
def begins (w : World) (st : State) (c : Nat) (t : Tier) : Going :=
  { commit := c, tier := t, again := replays {} w.toSources st c }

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
  | confirm m c y =>
    simp only [step]; split
    · rename_i x hx; split
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact other m _ fun e => by subst e; rw [h] at hx; cases hx; exact .confirmed c y hc.1.1 hc.2
      · exact stay
    · exact stay
  | merge m => simp only [step]; repeat' split
               all_goals exact stay
  | release m => simp only [step]; repeat' split
                 all_goals exact stay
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
  | confirm m c y => simp only [step] at h; repeat' split at h
                     all_goals first | exact no h | exact no' h
  | merge m => simp only [step] at h; repeat' split at h
               all_goals exact no h
  | release m => simp only [step] at h; repeat' split at h
                 all_goals exact no h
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
  /-- what was confirmed did fail again -/
  agreed : ∀ x ∈ g.confirmed, (w.of g.commit).fails x.1 x.2 = true
  green : g.phase = .passed → (g.outcome w.toSources n).1 = .green
  red : g.phase = .failed → (g.outcome w.toSources n).1 = .red

/-- What the condition for a merge and for a release says, clause by clause. -/
structure MayAccept (w : World) (st : State) (n : Nat) (g : Going) : Prop where
  passed : g.phase = .passed
  tools : w.says.val g.commit = (w.of g.commit).man
  again : ∀ j ∈ replays {} w.toSources st g.commit, j ∈ g.again
  looser : ∀ k ∈ (report {} w.toSources st n g).looser, ∃ x ∈ st.reads, x.commit = g.commit ∧ k ∈ x.looser
  listed : (report {} w.toSources st n g).listed = []

theorem may_accept {w : World} {st : State} {n : Nat} {g : Going} (h : acceptable {} w st n g = true) : MayAccept w st n g := by
  simp only [acceptable, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or, List.all_eq_true, List.contains_iff_mem,
    Report.count, unread, Nat.add_eq_zero_iff, distinct_zero, List.map_eq_nil_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  exact ⟨h1, h2, h3, fun k hk => by simpa using h4 k hk, h5⟩

theorem may_merge {w : World} {st : State} {n : Nat} {g : Going} (h : mergeable {} w st n g = true) : n ∉ st.merged ∧ MayAccept w st n g := by
  simp only [mergeable, Bool.and_eq_true, Bool.true_and, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1, may_accept h.2⟩

theorem may_release {w : World} {st : State} {n : Nat} {g : Going} (h : releasable {} w st n g = true) :
    g.tier = .d ∧ (∃ m ∈ st.merged, st.commit m = g.commit) ∧ n ∉ st.tagged ∧ MayAccept w st n g := by
  simp only [releasable, Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true (List.contains _ _),
    List.contains_iff_mem, List.mem_map] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, may_accept h.2⟩

theorem sound {w : World} {st : State} (at_ : Reachable w st) : ∀ n g, st.runs[n]? = some g → Sound w n g := by
  refine each_run (fun st c t n h1 h2 => ?_) (fun st n g e g' h ch => ?_) at_
  · refine ⟨h1, h2, fun j hj => ?_, fun f hf => (List.not_mem_nil hf).elim, fun x hx => (List.not_mem_nil hx).elim, ?_, ?_⟩
    · obtain ⟨_, _, _, _, hp, _, rfl⟩ := replays_exact.1 hj
      exact claims_iff.2 hp
    all_goals simp [begins]
  · cases ch with
    | none => exact h
    | heard f on valid =>
      refine ⟨h.server, h.tool, h.again, fun f' hf => ?_, h.agreed, ?_, ?_⟩
      · rcases List.mem_append.1 hf with hf | hf
        · exact h.admitted f' hf
        · cases List.mem_singleton.1 hf; exact valid
      all_goals simp [on]
    | confirmed c x on fails =>
      refine ⟨h.server, h.tool, h.again, h.admitted, fun y hy => ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact fails
        · exact h.agreed y hy
      all_goals simp [on]
    | ended X on =>
      refine ⟨h.server, h.tool, h.again, h.admitted, h.agreed, fun hp => ?_, fun hp => ?_⟩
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
    | stopped on => exact ⟨h.server, h.tool, h.again, h.admitted, h.agreed, by simp, by simp⟩

/-- **A run that has ended is frozen.** Whatever happens after that, it is as it was. -/
theorem frozen {w : World} {n : Nat} {g : Going} (events : List Event) {st : State} (here : st.runs[n]? = some g) (ended : g.phase ≠ .running) :
    (events.foldl (step {} w) st).runs[n]? = some g := by
  induction events generalizing st with
  | nil => exact here
  | cons e events ih =>
    obtain ⟨g', h', ch⟩ := step_keeps (w := w) here e
    cases ch with
    | none => exact ih h'
    | heard _ on _ => exact absurd on ended
    | confirmed _ _ on _ => exact absurd on ended
    | ended _ on => exact absurd on ended
    | stopped on => exact absurd on ended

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
      x = ⟨m.tier, m.asked, ⟨n, (s.of g.commit).tree.what m.claim p (resolved g.agreed m.claim m.failure)⟩⟩ := by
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
      (resolved g.agreed m.claim m.failure)⟩⟩ : Row) ∈ ledger {} w.toSources st := by
  obtain ⟨p, hp⟩ := missed_is_stated missed
  exact ⟨p, hp, mem_ledger.2 ⟨n, g, here, mem_rows.2 ⟨m, missed, ended, p, hp, rfl⟩⟩⟩

/-- **Nothing is ever taken out of the ledger.** An entry stays, and an unresolved one may become a counterexample that failed again. -/
theorem ledger_only_grows {w : World} {st : State} {x : Row} (h : x ∈ ledger {} w.toSources st) (e : Event) :
    x ∈ ledger {} w.toSources (step {} w st e) ∨ ∃ y, x.entry.what.failure = .unresolved y ∧
      { x with entry := { x.entry with what := { x.entry.what with failure := .refuted y } } } ∈ ledger {} w.toSources (step {} w st e) := by
  obtain ⟨n, g, hg, hx⟩ := mem_ledger.1 h
  obtain ⟨g', hg', ch⟩ := step_keeps (w := w) hg e
  have put : ∀ {y}, y ∈ g'.rows w.toSources n → y ∈ ledger {} w.toSources (step {} w st e) := fun h => mem_ledger.2 ⟨n, g', hg', h⟩
  obtain ⟨m, hm, he, p, hp, rfl⟩ := mem_rows.1 hx
  -- it is enough that the run still misses it, and agrees with no fewer counterexamples
  suffices g'.commit = g.commit ∧ m ∈ (g'.outcome w.toSources n).2 ∧ (g'.phase ≠ .running ∨ Failure.isRefuted m.failure = true) ∧
      ∀ c y, g.agreed c y = true → g'.agreed c y = true by
    obtain ⟨hc, hm', he', more⟩ := this
    have mine := put (mem_rows.2 ⟨m, hm', he', p, by rw [hc]; exact hp, rfl⟩)
    rw [hc] at mine
    cases hf : m.failure with
    | refuted y =>
      rw [hf] at mine
      cases ha : g.agreed m.claim y with
      | true => exact .inl (by simpa [resolved, ha, more _ _ ha] using mine)
      | false => cases hb : g'.agreed m.claim y with
        | true => exact .inr ⟨y, by simp [resolved, ha, Tree.what], by simpa [resolved, ha, hb, Tree.what] using mine⟩
        | false => exact .inl (by simpa [resolved, ha, hb] using mine)
    | unresolved _ => rw [hf] at mine; exact .inl mine
    | unanswered _ => rw [hf] at mine; exact .inl mine
    | unmet => rw [hf] at mine; exact .inl mine
  cases ch with
  | none => exact ⟨rfl, hm, he, fun _ _ h => h⟩
  | heard f on _ =>
    have he := he.resolve_left (absurd on)
    refine ⟨rfl, ?_, .inr he, fun c y h => ?_⟩
    · obtain ⟨h1, h2, hf⟩ := mem_missed.1 hm
      refine mem_missed.2 ⟨h1, h2, ?_⟩
      obtain ⟨m', ho, h⟩ := failures_exact.1 hf
      refine failures_exact.2 ⟨m', ho, .inl ?_⟩
      rcases h with ⟨y, hy, r, hr, hc⟩ | ⟨_, hy, _⟩ | ⟨hy, _⟩
      · obtain ⟨f', hf', hv, rfl⟩ := mem_admit.1 hr
        exact ⟨y, hy, _, mem_admit.2 ⟨f', List.mem_append_left _ hf', hv, rfl⟩, hc⟩
      · rw [hy] at he; cases he
      · rw [hy] at he; cases he
    · simp only [Going.agreed, List.any_append, Bool.or_eq_true] at h ⊢
      exact h.imp id .inl
  | confirmed c x on _ =>
    refine ⟨rfl, hm, .inr (he.resolve_left (absurd on)), fun c' y h => ?_⟩
    simp only [Going.agreed, List.contains_cons, Bool.or_eq_true] at h ⊢
    exact h.imp .inr id
  | ended X on => exact ⟨rfl, hm, .inr (he.resolve_left (absurd on)), fun _ _ h => h⟩
  | stopped on => exact ⟨rfl, hm, .inl (by simp), fun _ _ h => h⟩

/-! ## The baseline -/

/-- What a step does to the baselines and to what the owner read: it adds reads alone, or it is a merge. -/
theorem step_merges {w : World} (st : State) (e : Event) : ((step {} w st e).merged = st.merged ∧ ∀ x ∈ st.reads, x ∈ (step {} w st e).reads) ∨
    ∃ n g, e = .merge n ∧ st.runs[n]? = some g ∧ n ∉ st.merged ∧ MayAccept w st n g ∧ step {} w st e = { st with merged := n :: st.merged } := by
  cases e with
  | merge n =>
    simp only [step]; split
    · rename_i g here; split
      · rename_i h; exact .inr ⟨n, g, rfl, here, (may_merge h).1, (may_merge h).2, rfl⟩
      · exact .inl ⟨rfl, fun _ h => h⟩
    · exact .inl ⟨rfl, fun _ h => h⟩
  | acknowledge n => simp only [step]; repeat' split
                     all_goals first | exact .inl ⟨rfl, fun _ h => h⟩ | exact .inl ⟨rfl, fun _ h => List.mem_cons_of_mem _ h⟩
  | _ => simp only [step]; repeat' split
         all_goals exact .inl ⟨rfl, fun _ h => h⟩

/-- **One event moves the baseline**: a merge that the server accepted, in the state before it. No run does, at any tier, and nor does a
release, an acknowledgement, or a push that the server did not see. -/
theorem only_a_merge_moves {w : World} {st : State} {e : Event} (moved : (step {} w st e).baseline ≠ st.baseline) :
    ∃ n g, e = .merge n ∧ st.runs[n]? = some g ∧ MayAccept w st n g ∧ (step {} w st e).baseline = some n := by
  rcases step_merges (w := w) st e with ⟨h, _⟩ | ⟨n, g, he, here, _, may, h⟩
  · exact absurd (by rw [State.baseline, h]; rfl) moved
  · exact ⟨n, g, he, here, may, by rw [h]; rfl⟩

/-- **A release is of a commit that was the baseline**, from a run that was green at the last tier, and its count is 0 or was read. -/
theorem release_from_passed {w : World} {st : State} {e : Event} {n : Nat} (is : n ∈ (step {} w st e).tagged) (not : n ∉ st.tagged) :
    e = .release n ∧ ∃ g, st.runs[n]? = some g ∧ g.tier = .d ∧ (∃ m ∈ st.merged, st.commit m = g.commit) ∧ MayAccept w st n g := by
  cases e with
  | release m =>
    simp only [step] at is; split at is
    · rename_i g here; split at is
      · rename_i h
        rcases List.mem_cons.1 is with rfl | is
        · have := may_release h; exact ⟨rfl, g, here, this.1, this.2.1, this.2.2.2⟩
        · exact absurd is not
      · exact absurd is not
    · exact absurd is not
  | _ => simp only [step] at is; repeat' split at is
         all_goals exact absurd is not

/-- Each baseline is of a run that passed, and each of them is another run. -/
theorem merged_passed {w : World} {st : State} (at_ : Reachable w st) :
    st.merged.Nodup ∧ ∀ n ∈ st.merged, ∃ g, st.runs[n]? = some g ∧ g.phase = .passed := by
  induction at_ with
  | start => exact ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | @step st _ e ih =>
    have keep : ∀ {n : Nat}, (∃ g : Going, st.runs[n]? = some g ∧ g.phase = .passed) → ∃ g : Going, (step {} w st e).runs[n]? = some g ∧ g.phase = .passed :=
      fun ⟨g, h, p⟩ => ⟨g, frozen [e] h (by rw [p]; decide), p⟩
    rcases step_merges (w := w) st e with ⟨h, _⟩ | ⟨n, g, _, here, new, may, h⟩
    · rw [h]; exact ⟨ih.1, fun n hn => keep (ih.2 n hn)⟩
    · refine ⟨by rw [h]; exact List.nodup_cons.2 ⟨new, ih.1⟩, fun m hm => keep ?_⟩
      rw [h] at hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨g, here, may.passed⟩
      · exact ih.2 m hm

/-- **The stored manifest stays.** Nothing that comes after a merge changes what the baseline says, or whose it is. -/
theorem man_stays {w : World} {st : State} (at_ : Reachable w st) {b : Option Nat} (h : b ∈ st.history) (e : Event) :
    (step {} w st e).man w.toSources b = st.man w.toSources b ∧ ∀ n, b = some n → (step {} w st e).commit n = st.commit n := by
  cases b with
  | none => exact ⟨rfl, fun _ h => by cases h⟩
  | some n =>
    obtain ⟨g, hg, p⟩ := (merged_passed at_).2 n (by simpa [State.history] using h)
    have hg' := frozen (w := w) [e] hg (by rw [p]; decide)
    simp only [List.foldl_cons, List.foldl_nil] at hg'
    exact ⟨by simp only [State.man, hg, hg'], fun m hm => by cases hm; simp only [State.commit, hg, hg']⟩

/-- **Which keys count**: those that got looser or cannot be compared in the order, and those of the baseline that the tool cannot compare.
Each is there by its name, so many at once are many. -/
theorem mem_lost {s : Sources} {st : State} {c : Nat} {now : Man} {b : Option Nat} {k : Key} : k ∈ st.lost {} s c now b ↔
    ¬ Ratchet.Tight (now.at k) ((st.man s b).at k) ∨
      ((st.man s b).at k).isSome = true ∧ s.comparable.val c ((b.map st.commit).getD c) k = false := by
  simp only [State.lost, lostKeys, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Ratchet.not_counts, Bool.not_eq_false]
  refine and_iff_right_of_imp fun h => Classical.byContradiction fun hk => ?_
  have : k ∉ (st.man s b).map (·.1) ∧ k ∉ now.map (·.1) := by simpa [Ratchet.keysOf, List.mem_eraseDups, not_or] using hk
  rw [Ratchet.man_none this.1, Ratchet.man_none this.2] at h
  rcases h with h | ⟨h, _⟩ <;> cases h

theorem mem_looser {w : World} {st : State} {n : Nat} {g : Going} {x : Option Nat × Key} : x ∈ (report {} w.toSources st n g).looser ↔
    x.1 = st.baseline ∧ x.2 ∈ st.lost {} w.toSources g.commit (g.man w.toSources n) st.baseline := by
  obtain ⟨b, k⟩ := x
  simp only [report, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, e, e'⟩ => ⟨e.symm, e' ▸ h⟩, fun ⟨e, h⟩ => ⟨k, h, e.symm, rfl⟩⟩

/-! ## No loss is silent -/

/-- In the manifest of the files each entry stands under a key of its kind. -/
def Sources.Keyed (s : Sources) : Prop := ∀ c, ∀ e ∈ (s.of c).rest, e.2.Fits e.1.kind

theorem man_keyed {s : Sources} (keyed : s.Keyed) (n : Nat) (g : Going) : (g.man s n).Keyed := by
  have all : ∀ e ∈ g.man s n, e.2.Fits e.1.kind := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 (List.mem_filter.1 he).1 with he | he
      · obtain ⟨x, _, hx⟩ := List.mem_flatMap.1 he
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · cases List.mem_singleton.1 hx; rfl
      · exact keyed _ e (List.mem_filter.1 he).1
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 he; rfl
  intro k e h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have := all x (List.mem_of_find?_eq_some hx)
  rwa [show x.1 = k from by simpa using List.find?_some hx] at this

theorem base_keyed {s : Sources} (keyed : s.Keyed) (st : State) (b : Option Nat) : (st.man s b).Keyed := by
  cases b with
  | none => intro k e h; cases h
  | some m => cases h : st.runs[m]? with
    | none => simp only [State.man, h]; intro k e h; cases h
    | some g => simp only [State.man, h]; exact man_keyed keyed m g

/-- What the owner read about the commit of a baseline. -/
def State.readOf (st : State) : Option Nat → List (Option Nat × Key)
  | none => []
  | some n => (st.reads.filter (·.commit == st.commit n)).flatMap (·.looser)

/-- What the owner was told stays told, when the manifests are the same and nothing was read less. -/
theorem told_stays {man man' : Option Nat → Man} {read read' : Option Nat → List (Option Nat × Key)} {k : Key} {e : Option Ratchet.Entry} :
    ∀ {l : List (Option Nat)}, (∀ b ∈ l, man' b = man b ∧ ∀ x ∈ read b, x ∈ read' b) → Oracle.told man read k e l = true → Oracle.told man' read' k e l = true
  | [], _, h => h
  | [_], _, h => h
  | q :: b :: l, same, h => by
    simp only [Oracle.told, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h ⊢
    refine h.imp (fun h => ⟨(same q (by simp)).2 _ h.1, by rw [(same b (by simp)).1]; exact h.2⟩) fun h => told_stays (fun x hx => same x (List.mem_cons_of_mem _ hx)) h

theorem holds_stays {man man' : Option Nat → Man} {read read' : Option Nat → List (Option Nat × Key)} {history : List (Option Nat)}
    (same : ∀ b ∈ history, man' b = man b ∧ ∀ x ∈ read b, x ∈ read' b) (holds : Oracle.Holds man read history) : Oracle.Holds man' read' history := by
  intro since m before split k
  have hm : m ∈ history := by rw [split]; simp
  have hh : history.head?.getD none ∈ history := by rw [split]; cases since <;> simp
  rw [(same _ hm).1, (same _ hh).1]
  exact (holds since m before split k).imp id (told_stays fun b hb => same b (by
    rw [split]; rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ h
    · cases List.mem_singleton.1 h; simp))

/-- **No loss is silent.** In each state that the server can reach: take each baseline that there ever was, and each key of it. The baseline
of now holds it at least as strongly, or the owner read of its loss when one of the baselines since then took the place of another. -/
theorem no_loss_is_silent {w : World} (keyed : w.toSources.Keyed) {st : State} (at_ : Reachable w st) :
    Oracle.Holds (st.man w.toSources) st.readOf st.history := by
  induction at_ with
  | start =>
    intro since m before split k
    cases since with
    | nil => cases split; exact .inl (Ratchet.tight_refl _)
    | cons _ s => cases s <;> cases split
  | @step st at_ e ih =>
    have same : ∀ b ∈ st.history, (step {} w st e).man w.toSources b = st.man w.toSources b ∧ ∀ x ∈ st.readOf b, x ∈ (step {} w st e).readOf b := by
      intro b hb
      refine ⟨(man_stays at_ hb e).1, fun x hx => ?_⟩
      cases b with
      | none => exact hx
      | some n =>
        obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨hr, hc⟩ := List.mem_filter.1 hr
        refine List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨?_, by rw [(man_stays at_ hb e).2 n rfl]; exact hc⟩, hx⟩
        rcases step_merges (w := w) st e with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h⟩
        · exact h r hr
        · rw [h]; exact hr
    rcases step_merges (w := w) st e with ⟨h, _⟩ | ⟨n, g, _, here, _, may, h⟩
    · have : (step {} w st e).history = st.history := by rw [State.history, h]; rfl
      rw [this]; exact holds_stays same ih
    · rw [h] at same ⊢
      have top : ∃ older, st.history = st.baseline :: older := by
        unfold State.history State.baseline
        cases st.merged with
        | nil => exact ⟨[], rfl⟩
        | cons a l => exact ⟨l.map some ++ [none], rfl⟩
      obtain ⟨older, top⟩ := top
      show Oracle.Holds _ _ (some n :: st.history)
      rw [top] at ih same ⊢
      refine Oracle.holds_next (holds_stays same ih) (base_keyed keyed _) fun k hk => ?_
      have mine : ({ st with merged := n :: st.merged } : State).man w.toSources (some n) = g.man w.toSources n := by simp only [State.man, here]; rfl
      rw [mine] at hk
      obtain ⟨x, hx, hc, hl⟩ := may.looser (st.baseline, k) (mem_looser.2 ⟨rfl, mem_lost.2 (.inl hk)⟩)
      exact List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨hx, by simp [State.commit, here, hc]⟩, hl⟩

/-- **And no number hides one.** The server makes the report of any run, at any tier, of any commit. Take any key of any baseline that there
was. The run holds it at least as strongly, or it is on the list of that report, or the owner read of its loss before. -/
theorem no_number_hides_a_loss {w : World} (keyed : w.toSources.Keyed) {st : State} (at_ : Reachable w st) (n : Nat) (g : Going)
    {since before : List (Option Nat)} {m : Option Nat} (was : st.history = since ++ m :: before) (k : Key) :
    Oracle.Kept (st.man w.toSources) st.readOf (g.man w.toSources n) (since ++ [m]) k ((st.man w.toSources m).at k) ∨
      (st.baseline, k) ∈ (report {} w.toSources st n g).looser := by
  have holds := no_loss_is_silent keyed at_
  have top : ∃ older, st.history = st.baseline :: older := by
    unfold State.history State.baseline
    cases st.merged with
    | nil => exact ⟨[], rfl⟩
    | cons a l => exact ⟨l.map some ++ [none], rfl⟩
  obtain ⟨older, top⟩ := top
  rw [top] at holds was
  exact (Oracle.one_step holds (base_keyed keyed st) (man_keyed keyed n g) was).imp id fun h => mem_looser.2 ⟨rfl, mem_lost.2 (.inl h.1)⟩

/-! ## What a merge and a release keep -/

theorem mem_binding {s : Sources} {st : State} {c : Nat} {x : Row} :
    x ∈ binding {} s st c ↔ x ∈ ledger {} s st ∧ settled (st.acks s) (s.of c).tree x.entry = false := by simp [binding]

/-- The owner acknowledged a list with this entry. If the commit has the code that failed, so had the one that was acknowledged. -/
def ReadOf (s : Sources) (st : State) (commit : Nat) (e : Ledger.Entry) : Prop := ∃ x ∈ st.reads, e ∈ x.listed ∧
  ((s.of commit).code e.what.claim = e.what.code → (s.of x.commit).code e.what.claim = e.what.code)

/-- **What is in the ledger is in each commit that is accepted, or was read.** Take any entry when a commit is merged or released. The owner read a list with
it. Or it binds, and it is a counterexample, and the function of the commit passes the old statement; or the commit has the claim, with a
promise at least as tight, with each of the tasks, and with no less asked at the tier that failed. -/
theorem release_keeps {w : World} {st : State} {n : Nat} {g : Going} (may : MayAccept w st n g) {x : Row} (hx : x ∈ ledger {} w.toSources st) :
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
theorem upTo_self (t : Tier) : t.le t := by cases t <;> decide

/-- **What a run did not see met is not dropped in silence.** A run has ended, in any way, and did not see a claim met at some tier: a job had
no answer, or too little was shown. A commit is merged or released later, by a run that reached that tier; a release reaches each. Then the
owner read a list with that entry. Or the commit has the claim with a promise at least as tight and every task of it, and its run met the minimum that the failed tier had asked for, with what
that tier admits. -/
theorem no_silent_drop {w : World} {st : State} (at_ : Reachable w st) {n : Nat} {g : Going} (here : st.runs[n]? = some g)
    (may : MayAccept w st n g) {n' : Nat} {g' : Going} (ran : st.runs[n']? = some g') (ended : g'.phase ≠ .running) {m : Missed}
    (missed : m ∈ (g'.outcome w.toSources n').2) (kind : Failure.isRefuted m.failure = false)
    (reached : m.tier.le g.tier) :
    ∃ p, (w.of g'.commit).tree.promise m.claim = some p ∧
      (ReadOf w.toSources st g.commit ⟨n', (w.of g'.commit).tree.what m.claim p m.failure⟩ ∨
      ∃ p', (w.of g.commit).tree.promise m.claim = some p' ∧ AtLeast (.promise p') (.promise p) ∧
        ((w.of g'.commit).tree.tasks m.claim).sub ((w.of g.commit).tree.tasks m.claim) = true ∧
        Sat ((runAt (w.of g.commit).own (w.of g.commit).min (w.of g.commit).claims g.again (g.run w.toSources n) m.tier).admit g.found) m.claim m.asked) := by
  obtain ⟨p, hp, hx⟩ := missed_is_kept (w := w) ran missed (.inl ended)
  have hf : resolved g'.agreed m.claim m.failure = m.failure := by revert kind; cases m.failure <;> simp [resolved, Failure.isRefuted]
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
      have green := (sound at_ n g here).green may.passed
      have hj := judgeAt_green.1 green m.tier reached
      exact sat_lower hl (((judge_spec _ _ _ _).1 hj).allSatisfied _ _ (mem_owedAt.2 ⟨claims_iff.2 ⟨p', hp'⟩, rfl⟩))

/-- Which input breaks which law on which code. It is the truth, and nothing that the server has. -/
abbrev Breaks := (meaning domain : Nat) → (code : Option Nat) → (witness : Nat) → Prop

/-- **What has to be right outside the server.** The tool of the base runs an input on a commit, and it does what it says. And an engine that
runs an input that the ledger asked for is right, whether it says that it holds or that it fails. -/
structure Honest (breaks : Breaks) (w : World) (st : State) : Prop where
  fails : ∀ c k y p, (w.of c).tree.promise k = some p → (w.of c).fails k y = true → breaks p.meaning p.domain ((w.of c).code k) y
  old : ∀ c (e : Ledger.Entry) y, e.what.failure = .refuted y → (w.of c).old e = some true →
    ¬ breaks e.what.promise.meaning e.what.promise.domain ((w.of c).code e.what.claim) y
  replays : ∀ n : Nat, ∀ g : Going, st.runs[n]? = some g → ∀ f ∈ g.found, ∀ y p, f.record.job.task.purpose = .replay y →
    (w.of g.commit).tree.promise f.record.job.claim = some p → (∃ k b a, f.record.ev = .held k b a) →
    ¬ breaks p.meaning p.domain ((w.of g.commit).code f.record.job.claim) y
  /-- and where it reports that the input fails, it is right too -/
  refutes : ∀ n : Nat, ∀ g : Going, st.runs[n]? = some g → ∀ f ∈ g.found, ∀ y p, f.record.job.task.purpose = .replay y →
    (w.of g.commit).tree.promise f.record.job.claim = some p → f.record.ev = .refuted y →
    breaks p.meaning p.domain ((w.of g.commit).code f.record.job.claim) y

/-- What a run agreed with breaks the law there. -/
theorem agreed_breaks {breaks : Breaks} {w : World} {st : State} (at_ : Reachable w st) (honest : Honest breaks w st) {n : Nat} {g : Going}
    (here : st.runs[n]? = some g) {c : Claim} {y : Nat} {p : Promise} (hp : (w.of g.commit).tree.promise c = some p) (h : g.agreed c y = true) :
    breaks p.meaning p.domain ((w.of g.commit).code c) y := by
  simp only [Going.agreed, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨f, hf, ⟨rfl, hj⟩, he⟩
  · exact honest.fails _ _ _ _ hp ((sound at_ n g here).agreed _ h)
  · exact honest.refutes n g here f hf y p hj hp he

/-- **Code that a run refuted is not merged or released in silence.** A run found a counterexample to a claim, at any tier, and it went on, ended
or was stopped. A commit is accepted later that has the same code under that name, whatever it says of it. Then the owner read a list with
that counterexample, of a commit with that code. -/
theorem no_silent_release {breaks : Breaks} {w : World} {st : State} (at_ : Reachable w st) (honest : Honest breaks w st) {n : Nat} {g : Going}
    (here : st.runs[n]? = some g) (may : MayAccept w st n g) {n' : Nat} {g' : Going} (ran : st.runs[n']? = some g') {m : Missed}
    (missed : m ∈ (g'.outcome w.toSources n').2) {y : Nat} (refuted : m.failure = .refuted y)
    (same : (w.of g.commit).code m.claim = (w.of g'.commit).code m.claim) :
    ∃ x ∈ st.reads, (w.of x.commit).code m.claim = (w.of g'.commit).code m.claim ∧ ∃ e ∈ x.listed, e.run = n' ∧ e.what.claim = m.claim ∧
      (e.what.failure = .refuted y ∨ e.what.failure = .unresolved y) := by
  obtain ⟨p, hp, hx⟩ := missed_is_kept (w := w) ran missed (.inr (by rw [refuted]; rfl))
  have hf : resolved g'.agreed m.claim m.failure = if g'.agreed m.claim y then .refuted y else .unresolved y := by
    rw [refuted]; rfl
  rw [hf] at hx
  cases hr : g'.agreed m.claim y with
  | false =>
    simp only [hr] at hx
    rcases release_keeps may hx with ⟨x, hx, hl, hc⟩ | ⟨_, h | ⟨h, _⟩⟩
    · exact ⟨x, hx, hc same, _, hl, rfl, rfl, .inr rfl⟩
    · simp [excused, Tree.what] at h
    · simp only [parted, Tree.what] at h; split at h <;> simp at h
  | true =>
    simp only [hr, ite_true] at hx
    have breaks_ := agreed_breaks at_ honest ran hp hr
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
        have green := (sound at_ n g here).green may.passed
        have hg := (judge_spec _ _ _ _).1 (judgeAt_green.1 green g.tier (upTo_self _))
        obtain ⟨r, hr, e⟩ := hg.allConcluded _ (mem_plan.2 (.inr (by rw [ite_eq_left (sound at_ n g here).server]; exact hj)))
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

/-- **A counterexample that was not run again counts until it is read.** A run found one, and ended or was stopped before the input was run
again. Whatever commit is merged or released later, whatever its code is, the owner read a list with that counterexample, as unresolved. -/
theorem not_run_again_is_read {w : World} {st : State} {n : Nat} {g : Going} (may : MayAccept w st n g) {n' : Nat}
    {g' : Going} (ran : st.runs[n']? = some g') {m : Missed} (missed : m ∈ (g'.outcome w.toSources n').2) {y : Nat} (refuted : m.failure = .refuted y)
    (never : g'.agreed m.claim y = false) : ∃ x ∈ st.reads, ∃ e ∈ x.listed, e.run = n' ∧ e.what.claim = m.claim ∧ e.what.failure = .unresolved y := by
  obtain ⟨p, hp, hx⟩ := missed_is_kept (w := w) ran missed (.inr (by rw [refuted]; rfl))
  rw [show resolved g'.agreed m.claim m.failure = .unresolved y by simp [refuted, resolved, never]] at hx
  rcases release_keeps may hx with ⟨x, hx, hl, _⟩ | ⟨_, h | ⟨h, _⟩⟩
  · exact ⟨x, hx, _, hl, rfl, rfl, rfl⟩
  · simp [excused, Tree.what] at h
  · simp only [parted, Tree.what] at h; split at h <;> simp at h

/-- **The count of what is accepted is 0, or the owner read what is in it.** Each key that counts against the baseline of that moment was
acknowledged for this commit, against that baseline. -/
theorem release_is_counted {w : World} {st : State} {n : Nat} {g : Going} (may : MayAccept w st n g) :
    ∀ k ∈ st.lost {} w.toSources g.commit (g.man w.toSources n) st.baseline, ∃ x ∈ st.reads, x.commit = g.commit ∧ (st.baseline, k) ∈ x.looser :=
  fun _ hk => may.looser _ (mem_looser.2 ⟨rfl, hk⟩)

/-- **What counts as read is one report, whole.** Only an acknowledgement adds to it. It is of a run that was green, and has the
report of that run against the baseline of that moment: nothing that the owner was not shown, and nothing less. -/
theorem what_is_read {w : World} {st : State} {e : Event} {x : Read} (new : x ∈ (step {} w st e).reads) (not : x ∉ st.reads) :
    ∃ n g, e = .acknowledge n ∧ st.runs[n]? = some g ∧ g.phase = .passed ∧ x.commit = g.commit ∧
      x.looser = (report {} w.toSources st n g).looser ∧
      x.listed = (report {} w.toSources st n g).listed.map (·.entry) := by
  cases e with
  | acknowledge n =>
    simp only [step] at new; split at new
    · rename_i g here; split at new
      · rename_i hc; simp only [beq_iff_eq] at hc
        split at new
        · exact absurd new not
        · rcases List.mem_cons.1 new with rfl | h
          · exact ⟨n, g, rfl, here, hc, rfl, rfl, rfl⟩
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

/-! ## Who said what -/

/-- **The tool of the candidate can stop a merge or a release, and can do nothing else.** Two worlds differ in what it says alone. Each
other event gives the same state in both. If one of these does not, then in one of the worlds it changed nothing. -/
theorem candidates_tool_only_stops {w w' : World} (same : w.toSources = w'.toSources) (st : State) (e : Event) :
    step {} w st e = step {} w' st e ∨ (∃ n, e = .merge n ∨ e = .release n) ∧ (step {} w st e = st ∨ step {} w' st e = st) := by
  obtain ⟨s, says⟩ := w
  obtain ⟨s', says'⟩ := w'
  obtain rfl : s = s' := same
  cases e with
  | merge n =>
    simp only [step]; split
    · rename_i g _
      by_cases h : mergeable {} ⟨s, says⟩ st n g = true
      · by_cases h' : mergeable {} ⟨s, says'⟩ st n g = true
        · exact .inl (by rw [ite_eq_left h, ite_eq_left h'])
        · exact .inr ⟨⟨n, .inl rfl⟩, .inr (by rw [ite_eq_right h'])⟩
      · exact .inr ⟨⟨n, .inl rfl⟩, .inl (by rw [ite_eq_right h])⟩
    · exact .inl rfl
  | release n =>
    simp only [step]; split
    · rename_i g _
      by_cases h : releasable {} ⟨s, says⟩ st n g = true
      · by_cases h' : releasable {} ⟨s, says'⟩ st n g = true
        · exact .inl (by rw [ite_eq_left h, ite_eq_left h'])
        · exact .inr ⟨⟨n, .inr rfl⟩, .inr (by rw [ite_eq_right h'])⟩
      · exact .inr ⟨⟨n, .inr rfl⟩, .inl (by rw [ite_eq_right h])⟩
    · exact .inl rfl
  | _ => exact .inl rfl

end Spec3.Server
