import Spec3.P07Ratchet
/-!
# Page 7: what the server keeps of a run that did not qualify

The ledger has an entry for each obligation that a run of the server did not see met. It decides what a later run has to
run again, and what the count has beside the changes against the base. The statements come first. Then come traces of a
small world, on the server as it is here and on servers that each leave one rule out.
-/
namespace Spec3.Ledger
open Spec3.Judge hiding Cov
open Spec3.Ratchet (Man Promise AtLeast counted)

/-! ## Entries -/

/-- What was not met: the point by its name, all that was promised for it, the names of its tasks, the code of the function
that the claim is about, and how it was not met. Code is a hash of the function with everything that it reaches; `none` stands for no such function. -/
structure What where
  claim : Claim
  promise : Promise
  tasks : FSet
  code : Option Nat
  failure : Failure
deriving DecidableEq

/-- An entry of the ledger, with the number of the run that it is from. -/
structure Entry where
  run : Nat
  what : What
deriving DecidableEq

/-- What the server reads from the commit that it runs. No result is in it. -/
structure Tree where
  man : Man
  code : Claim → Option Nat
  /-- is this witness an input that the types of the claim admit? -/
  accepts : Claim → Nat → Bool

def Tree.promise (t : Tree) (c : Claim) : Option Promise := match t.man.at ⟨.promise, c⟩ with
  | some (.promise p) => some p
  | _ => none

/-- The names of the tasks of a claim. -/
def Tree.tasks (t : Tree) (c : Claim) : FSet := match t.man.at ⟨.tasks, c⟩ with
  | some (.tasks s) => s
  | _ => .of []

/-- What is kept for a claim of this tree. -/
def Tree.what (t : Tree) (c : Claim) (p : Promise) (f : Failure) : What := ⟨c, p, t.tasks c, t.code c, f⟩

/-- **What is kept of a run**: everything owed that the run did not see met. The function is not told how the run ended, nor
its colour: so it cannot matter. -/
def kept (run : Nat) (t : Tree) (obs : List Ob) (J : Plan) (R : List Record) : List Entry :=
  (failures obs J R).filterMap fun f => (t.promise f.1).map fun p => ⟨run, t.what f.1 p f.2⟩

/-- The owner acknowledged the list of a qualified commit: the entries on it, and the code of that commit. -/
structure Ack where
  code : Claim → Option Nat
  list : List Entry

/-- What the server has stored when a run begins. -/
structure Book where
  entries : List Entry
  acks : List Ack

/-! ## Which entries bind -/

/-- **An entry is settled** for a candidate when the owner acknowledged a list with it. If the candidate has the code that
failed, that code has to have been in the commit that was acknowledged. -/
def settled (acks : List Ack) (t : Tree) (e : Entry) : Bool := acks.any fun a => decide (e ∈ a.list) &&
  (!decide (t.code e.what.claim = e.what.code) || decide (a.code e.what.claim = e.what.code))

/-- **The entries that bind a candidate**: all that are not settled. Nothing is asked about the commit that an entry is
from: it may be on another branch, be the candidate, be the base, or be behind it. -/
def Book.binding (b : Book) (t : Tree) : List Entry := b.entries.filter fun e => !settled b.acks t e

/-! ## What is run again -/

/-- The job that runs a witness again. `runner` is the candidate's own pinned tool, and `limits` are those of the first tier
that the server runs, so that it is one job at both. -/
def again (runner limits : Nat) (c : Claim) (witness : Nat) : Job := ⟨c, ⟨runner, 0, limits, .replay witness⟩⟩

/-- **The jobs that the ledger asks for**: for each counterexample that binds, whose point the candidate has and whose
witness it accepts, the witness is run again, on the claim as the candidate states it. -/
def Book.replays (b : Book) (runner limits : Nat) (t : Tree) : List Job := (b.binding t).filterMap fun e =>
  match e.what.failure with
  | .refuted w => if (t.promise e.what.claim).isSome && t.accepts e.what.claim w then some (again runner limits e.what.claim w)
      else none
  | .unmet => none

/-! ## What is counted -/

/-- The candidate does not keep what the entry is about: the point is gone, its promise is not at least as tight, a task of it
is gone, or its types do not admit the witness any more. -/
def parted (t : Tree) (e : Entry) : Bool := match t.promise e.what.claim with
  | none => true
  | some p => !decide (AtLeast (.promise p) (.promise e.what.promise)) || !e.what.tasks.sub (t.tasks e.what.claim) || (match e.what.failure with
    | .refuted w => !t.accepts e.what.claim w
    | .unmet => false)

/-- What came out when the server ran the witness under the entry's own statement, on the function that the candidate has by
that name. `none`: that statement cannot be built with the candidate. -/
abbrev Old := Entry → Option Bool

/-- The function passes the statement that refuted it, so there is nothing to read. -/
def excused (old : Old) (e : Entry) : Bool := match e.what.failure with
  | .refuted _ => old e == some true
  | .unmet => false

/-- **The list**: each entry that binds, that the candidate parted from, and that is not excused. -/
def Book.listed (b : Book) (old : Old) (t : Tree) : List Entry := (b.binding t).filter fun e => parted t e && !excused old e

/-- **The count**: the keys that changed against the base, and what is on the list. What was not met in the same way in two
runs is counted once. -/
def count (b : Book) (old : Old) (base : Man) (t : Tree) : Nat :=
  counted base t.man + ((b.listed old t).map (·.what)).eraseDups.length

/-! ## Statements -/

theorem kept_exact {run : Nat} {t : Tree} {obs : List Ob} {J : Plan} {R : List Record} {e : Entry} : e ∈ kept run t obs J R ↔
    ∃ c p f, (c, f) ∈ failures obs J R ∧ t.promise c = some p ∧ e = ⟨run, t.what c p f⟩ := by
  simp only [kept, List.mem_filterMap, Option.map_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨c, f, hf, p, hp, rfl⟩; exact ⟨c, p, f, hf, hp, rfl⟩
  · rintro ⟨c, p, f, hf, hp, rfl⟩; exact ⟨c, f, hf, p, hp, rfl⟩

/-- **Nothing that was not met is forgotten.** A claim is owed. If it is not satisfied, or a job about it has no conclusion, or
two that differ, then it has an entry, with its whole promise, its tasks and the code of its function. And it has one for each
counterexample. What else the run did, and how it ended, is not asked. -/
theorem unmet_is_kept {run : Nat} {t : Tree} {obs : List Ob} {J : Plan} {R : List Record} {c m p} (owed : (c, m) ∈ obs)
    (promised : t.promise c = some p) :
    (¬ (Sat R c m ∧ Decided J R c) → ∃ f, ⟨run, t.what c p f⟩ ∈ kept run t obs J R) ∧
    ∀ r ∈ R, ∀ w, r.job.claim = c → r.ev = .refuted w → ⟨run, t.what c p (.refuted w)⟩ ∈ kept run t obs J R := by
  have each : ∀ r ∈ R, ∀ w, r.job.claim = c → r.ev = .refuted w →
      (⟨run, t.what c p (.refuted w)⟩ : Entry) ∈ kept run t obs J R := fun r hr w hc hw =>
    kept_exact.2 ⟨c, p, _, failures_exact.2 ⟨m, owed, .inl ⟨w, rfl, r, hr, hc, hw⟩⟩, promised, rfl⟩
  refine ⟨fun failed => ?_, each⟩
  by_cases h : ∃ r ∈ R, r.Refutes c
  · obtain ⟨r, hr, hc, w, hw⟩ := h
    exact ⟨_, each r hr w hc hw⟩
  · exact ⟨.unmet, kept_exact.2 ⟨c, p, _, failures_exact.2 ⟨m, owed, .inr ⟨rfl, fun r hr hw => h ⟨r, hr, hw⟩, failed⟩⟩,
      promised, rfl⟩⟩

theorem settled_iff {acks : List Ack} {t : Tree} {e : Entry} : settled acks t e = true ↔
    ∃ a ∈ acks, e ∈ a.list ∧ (t.code e.what.claim = e.what.code → a.code e.what.claim = e.what.code) := by
  simp only [settled, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact exists_congr fun a => and_congr Iff.rfl (and_congr Iff.rfl (Decidable.imp_iff_not_or.symm))

/-- **An entry binds until the owner acknowledged a list with it**, and for code that failed, a list of a commit with that
code. A later run that passes settles nothing. -/
theorem binds_until_read {b : Book} {t : Tree} {e : Entry} : e ∈ b.binding t ↔ e ∈ b.entries ∧
    ∀ a ∈ b.acks, e ∈ a.list → t.code e.what.claim = e.what.code ∧ a.code e.what.claim ≠ e.what.code := by
  simp only [Book.binding, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, settled_iff, not_exists, not_and]
  refine and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ => ?_)
  exact Classical.not_imp

/-- **The ledger asks for exactly these jobs.** -/
theorem replays_exact {b : Book} {runner limits : Nat} {t : Tree} {j : Job} : j ∈ b.replays runner limits t ↔
    ∃ e ∈ b.binding t, ∃ w, e.what.failure = .refuted w ∧ (∃ p, t.promise e.what.claim = some p) ∧
      t.accepts e.what.claim w = true ∧ j = again runner limits e.what.claim w := by
  simp only [Book.replays, List.mem_filterMap]
  refine exists_congr fun e => and_congr Iff.rfl ?_
  cases e.what.failure with
  | unmet => simp
  | refuted w =>
    simp only [Failure.refuted.injEq, exists_eq_left', Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.isSome_iff_exists, Option.some.injEq]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c.symm⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c.symm⟩⟩

/-- **The count is 0 exactly when nothing got looser against the base and the list is empty.** -/
theorem count_zero {b : Book} {old : Old} {base : Man} {t : Tree} :
    count b old base t = 0 ↔ counted base t.man = 0 ∧ b.listed old t = [] := by
  rw [count, Nat.add_eq_zero_iff]
  refine and_congr Iff.rfl ?_
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  simp only [List.mem_eraseDups, List.mem_map, not_exists, not_and]
  exact ⟨fun h e he => h _ e he rfl, fun h _ e he _ => h e he⟩

/-- Which input breaks which law on which code. It is the truth, and nothing that the server has. -/
abbrev Breaks := (meaning domain : Nat) → (code : Option Nat) → (witness : Nat) → Prop

/-- What has to be right about the runs for the next statement. -/
structure Right (breaks : Breaks) (b : Book) (old : Old) (t : Tree) (R : List Record) : Prop where
  /-- a counterexample in the ledger is one -/
  entries : ∀ e ∈ b.entries, ∀ w, e.what.failure = .refuted w →
    breaks e.what.promise.meaning e.what.promise.domain e.what.code w
  /-- a witness that was run again, and held, does not break the candidate's law on its code -/
  replays : ∀ r ∈ R, ∀ w p, r.job.task.purpose = .replay w → t.promise r.job.claim = some p →
    (∃ k base a, r.ev = .held k base a) → ¬ breaks p.meaning p.domain (t.code r.job.claim) w
  /-- and nor does one that passed under the old statement break that one -/
  old : ∀ e ∈ b.entries, ∀ w, e.what.failure = .refuted w → old e = some true →
    ¬ breaks e.what.promise.meaning e.what.promise.domain (t.code e.what.claim) w

/-- **Code that a run refuted does not qualify with a count of 0.** Let a candidate be green, with the jobs of the ledger in
its plan, and let its count be 0. Take a counterexample in the ledger. If the candidate has the same code under that name, then
the owner acknowledged a list with that entry, of a commit with that code. -/
theorem refuted_code {breaks : Breaks} {b : Book} {old : Old} {t : Tree} {R : List Record} (right : Right breaks b old t R)
    {tasks obs runner limits X} (green : judge obs (plan tasks obs (b.replays runner limits t)) R X = .green)
    (owed : ∀ c p, t.promise c = some p → ∃ m, (c, m) ∈ obs) {base : Man} (zero : count b old base t = 0)
    {e : Entry} (he : e ∈ b.entries) {w : Nat} (hw : e.what.failure = .refuted w)
    (same : t.code e.what.claim = e.what.code) :
    ∃ a ∈ b.acks, e ∈ a.list ∧ a.code e.what.claim = e.what.code := by
  apply Classical.byContradiction
  intro no
  have bind : e ∈ b.binding t := binds_until_read.2 ⟨he, fun a ha hl => ⟨same, fun hc => no ⟨a, ha, hl, hc⟩⟩⟩
  have hb := right.entries e he w hw
  have hn : e ∉ b.listed old t := by rw [(count_zero.1 zero).2]; exact List.not_mem_nil
  by_cases hx : excused old e = true
  · refine right.old e he w hw ?_ (same ▸ hb)
    simpa [excused, hw] using hx
  have hp : parted t e = false := by
    rw [← Bool.not_eq_true]
    exact fun h => hn (List.mem_filter.2 ⟨bind, by simp [h, hx]⟩)
  unfold parted at hp
  split at hp
  · cases hp
  · rename_i p hprom
    simp only [hw, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hp
    obtain ⟨⟨⟨h1, h2, _⟩, _⟩, ha⟩ := hp
    have hg := (judge_spec _ _ _ _).1 green
    obtain ⟨r, hr, hj⟩ := hg.allConcluded (again runner limits e.what.claim w)
      (mem_plan.2 (.inr (replays_exact.2 ⟨e, bind, w, hw, ⟨p, hprom⟩, ha, rfl⟩)))
    have hc : r.job.claim = e.what.claim := by rw [hj]; rfl
    obtain ⟨m, hm⟩ := owed _ _ hprom
    have held : ∃ k base a, r.ev = .held k base a := by
      cases hev : r.ev with
      | refuted w' => exact absurd ⟨hc, w', hev⟩ ((hg.allSatisfied _ m hm).1 r hr)
      | held k base a => exact ⟨k, base, a, rfl⟩
    refine right.replays r hr w p (by rw [hj]; rfl) (by rw [hc]; exact hprom) held ?_
    rw [hc, h1, h2, same]; exact hb

/-- **An obligation that was not met is not dropped with a count of 0.** As long as its entry binds, a green candidate with a
count of 0 has a promise for it that is at least as tight, and every task that it had; and it is satisfied there at the old
minimum. -/
theorem unmet_is_met {b : Book} {old : Old} {t : Tree} {R : List Record} {obs J X} (green : judge obs J R X = .green)
    (owed : ∀ c p, t.promise c = some p → (c, p.min) ∈ obs) {base : Man} (zero : count b old base t = 0) {e : Entry}
    (bind : e ∈ b.binding t) (hw : e.what.failure = .unmet) :
    ∃ p, t.promise e.what.claim = some p ∧ AtLeast (.promise p) (.promise e.what.promise) ∧
      e.what.tasks.sub (t.tasks e.what.claim) = true ∧ Sat R e.what.claim e.what.promise.min := by
  have hn : e ∉ b.listed old t := by rw [(count_zero.1 zero).2]; exact List.not_mem_nil
  have hp : parted t e = false := by
    rw [← Bool.not_eq_true]
    exact fun h => hn (List.mem_filter.2 ⟨bind, by simp [h, excused, hw]⟩)
  unfold parted at hp
  split at hp
  · cases hp
  · rename_i p hprom
    simp only [hw, Bool.or_false, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hp
    obtain ⟨hp, ht⟩ := hp
    refine ⟨p, hprom, hp, ht, ?_⟩
    obtain ⟨h1, h2⟩ := ((judge_spec _ _ _ _).1 green).allSatisfied _ _ (owed _ _ hprom)
    refine ⟨h1, ?_⟩
    have hl : e.what.promise.min.le p.min = true := hp.2.2.2.1
    cases hm : e.what.promise.min with
    | waived => exact .inl rfl
    | structural => exact .inr (.inl rfl)
    | need k bs as =>
      rw [hm] at hl
      rcases h2 with h2 | h2 | ⟨r, hr, hc, h2⟩
      · rw [h2] at hl; cases hl
      · rw [h2] at hl; cases hl
      · exact .inr (.inr ⟨r, hr, hc, meets_iff.1 (meets_anti hl (meets_iff.2 h2))⟩)

/-! ## The history of a server -/

/-- What happens at the server. A run has an end, or was stopped before it had one. -/
inductive Step where
  | ran (ended : Option End) (t : Tree) (obs : List Ob) (J : Plan) (R : List Record)
  | read (a : Ack)

/-- What is stored after these steps, of which the last is the first in the list. Nothing is ever taken out. -/
def bookOf : List Step → Book
  | [] => ⟨[], []⟩
  | .ran _ t obs J R :: before => ⟨kept before.length t obs J R ++ (bookOf before).entries, (bookOf before).acks⟩
  | .read a :: before => ⟨(bookOf before).entries, a :: (bookOf before).acks⟩

theorem book_keeps {h : List Step} {ended t obs J R} (hq : .ran ended t obs J R ∈ h) :
    ∃ n, ∀ e ∈ kept n t obs J R, e ∈ (bookOf h).entries := by
  induction h with
  | nil => cases hq
  | cons s h ih =>
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨h.length, fun e he => List.mem_append_left _ he⟩
    · obtain ⟨n, hn⟩ := ih hq
      refine ⟨n, fun e he => ?_⟩
      cases s with
      | ran _ _ _ _ _ => exact List.mem_append_right _ (hn e he)
      | read _ => exact hn e he

theorem book_acks {h : List Step} {a : Ack} (ha : a ∈ (bookOf h).acks) : .read a ∈ h := by
  induction h with
  | nil => cases ha
  | cons s h ih =>
    cases s with
    | ran _ _ _ _ _ => exact List.mem_cons_of_mem _ (ih ha)
    | read a' =>
      rcases List.mem_cons.1 ha with rfl | ha
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih ha)

/-- **What a run of the server refuted is not released in silence, for any number of commits and runs.** Some run in the
history found a counterexample to a claim that was owed, and ended in any way. A later candidate is green, with the jobs of the
ledger in its plan, and its count is 0. If it has the same code under that name, then the owner acknowledged the list of a
commit with that code, and the counterexample was on the list. -/
theorem no_silent_release {breaks : Breaks} {h : List Step} {ended q oq Jq Rq} (ran : .ran ended q oq Jq Rq ∈ h)
    {c m p r w} (hm : (c, m) ∈ oq) (hp : q.promise c = some p) (hr : r ∈ Rq) (hc : r.job.claim = c) (hw : r.ev = .refuted w)
    {old : Old} {t : Tree} {R : List Record} (right : Right breaks (bookOf h) old t R) {tasks obs runner limits X}
    (green : judge obs (plan tasks obs ((bookOf h).replays runner limits t)) R X = .green)
    (owed : ∀ c p, t.promise c = some p → ∃ m, (c, m) ∈ obs) {base : Man} (zero : count (bookOf h) old base t = 0)
    (same : t.code c = q.code c) :
    ∃ a, .read a ∈ h ∧ a.code c = q.code c ∧ ∃ e ∈ a.list, e.what = q.what c p (.refuted w) := by
  obtain ⟨n, hn⟩ := book_keeps ran
  have he := hn _ ((unmet_is_kept hm hp).2 r hr w hc hw)
  obtain ⟨a, ha, hl, hk⟩ := refuted_code right green owed zero he rfl same
  exact ⟨a, book_acks ha, hk, _, hl, rfl⟩

/-- **And what a run did not see met is not dropped in silence.** Some run in the history did not see an owed claim met. A later
candidate is green, and its count is 0. Then the owner acknowledged a list with an entry of that claim; or the candidate owes
the claim with a promise that is at least as tight and with every task that it had, and it is satisfied there; or the entry is
a counterexample, and the statement above is about it. -/
theorem no_silent_drop {h : List Step} {ended q oq Jq Rq} (ran : .ran ended q oq Jq Rq ∈ h) {c m p} (hm : (c, m) ∈ oq)
    (hp : q.promise c = some p) (none : ∀ r ∈ Rq, ¬ r.Refutes c) (failed : ¬ (Sat Rq c m ∧ Decided Jq Rq c)) {old : Old} {t : Tree}
    {R : List Record} {obs J X} (green : judge obs J R X = .green) (owed : ∀ c p, t.promise c = some p → (c, p.min) ∈ obs)
    {base : Man} (zero : count (bookOf h) old base t = 0) :
    (∃ a, .read a ∈ h ∧ ∃ e ∈ a.list, e.what = q.what c p .unmet) ∨
    ∃ p', t.promise c = some p' ∧ AtLeast (.promise p') (.promise p) ∧ (q.tasks c).sub (t.tasks c) = true ∧ Sat R c p.min := by
  obtain ⟨n, hn⟩ := book_keeps ran
  have he := hn _ (kept_exact.2 ⟨c, p, _, failures_exact.2 ⟨m, hm, .inr ⟨rfl, none, failed⟩⟩, hp, rfl⟩)
  by_cases hb : (⟨n, q.what c p .unmet⟩ : Entry) ∈ (bookOf h).binding t
  · exact .inr (unmet_is_met green owed zero hb rfl)
  · refine .inl ?_
    apply Classical.byContradiction
    intro no
    exact hb (binds_until_read.2 ⟨he, fun a ha hl => absurd ⟨a, book_acks ha, _, hl, rfl⟩ no⟩)

/-! ## A small world

Claim 1 is one point of the product: a law of one function. The law 10 is what the function is meant to do. The code 100
breaks it at the input 7, and the code 200 does not. The law 12 asks for less, and no input breaks it. The sampler is honest
and out of luck: it never draws 7. -/
namespace Trace

def breaks (meaning : Nat) (code : Option Nat) (witness : Nat) : Bool := meaning == 10 && code == some 100 && witness == 7
/-- A claim of a tree: its law, the code of its function, and the engines that are asked. -/
structure Point where
  claim : Claim
  law : Nat
  code : Nat
  engines : List Nat := [100]
/-- Claim 2 is another law, in every tree. -/
def other : Point := ⟨2, 20, 300, [100]⟩
def sampling (engine : Nat := 100) : Task := ⟨engine, 0, 0, .evidence⟩
def stated : Judge.Cov := .of [1, 2] (by simp)
def held : Judge.Ev := .held stated Base.sampler (.of [])
def need : Min := .need stated Strength.sampled.admits (.of [])
def law (meaning : Nat) : Promise := ⟨meaning, 1, 1, need, (0, 0, 0)⟩
def tree (points : List Point) : Tree where
  man := (points ++ [other]).flatMap fun p => [(⟨.promise, p.claim⟩, .promise (law p.law)), (⟨.tasks, p.claim⟩, .tasks (.of p.engines))]
  code c := ((points ++ [other]).find? (·.claim == c)).map (·.code)
  accepts _ _ := true
def owed (points : List Point) : List Ob := (points ++ [other]).map fun p => (p.claim, need)
def jobs (points : List Point) : Plan := (points ++ [other]).flatMap fun p => p.engines.map fun n => ⟨p.claim, sampling n⟩
/-- What an honest engine answers to a job on this tree. -/
def answer (t : Tree) (j : Job) : Record := ⟨j, match j.task.purpose with
  | .replay w => match t.promise j.claim with
    | some p => if breaks p.meaning (t.code j.claim) w then .refuted w else .held (.of [w] (by simp)) Base.sampler (.of [])
    | none => .refuted w
  | _ => held⟩
/-- The witness, run under the statement of the entry. Where the function is gone that statement cannot be built. -/
def old (t : Tree) : Old := fun e => match e.what.failure, t.code e.what.claim with
  | .refuted w, some k => some (!breaks e.what.promise.meaning (some k) w)
  | _, _ => none

/-- A commit: its name, and the commits before it. A merge has those of both sides. -/
structure Commit where
  name : Nat
  behind : List Nat

/-- A run that the server performed. -/
structure Ran where
  commit : Commit
  ended : Option End
  points : List Point
  records : List Record

/-- A run in which the draws of this one run met the input 7 on claim 1. -/
def red (commit : Commit) (points : List Point) (ended : Option End := some (.verdict .red)) : Ran :=
  ⟨commit, ended, points, [⟨⟨1, sampling⟩, .refuted 7⟩, ⟨⟨2, sampling⟩, held⟩]⟩

/-- A server, by what it does with its runs. The server of this page does what the defaults say. Each other server below
leaves one rule out. -/
structure Server where
  /-- is this entry of this run stored? -/
  keeps : Ran → Entry → Bool := fun _ _ => true
  /-- does an entry of this commit bind this candidate with this base? -/
  looks : (entry candidate base : Commit) → Bool := fun _ _ _ => true
  /-- is it settled? -/
  settles : List Ran → List Ack → Tree → Entry → Bool := fun _ => settled
  /-- did the candidate part from it? -/
  parts : Tree → Entry → Bool := parted

/-- The entries that bind the candidate at this server. -/
def Server.binding (s : Server) (past : List Ran) (acks : List Ack) (commit base : Commit) (t : Tree) : List Entry :=
  (past.zipIdx.flatMap fun (r, n) => (kept n (tree r.points) (owed r.points) (jobs r.points) r.records).filter fun e =>
    s.keeps r e && s.looks r.commit commit base).filter fun e => !s.settles past acks t e

/-- **A qualification of a candidate**: its colour, and its count against the base. -/
def Server.qualify (s : Server) (past : List Ran) (commit base : Commit) (points basePoints : List Point)
    (acks : List Ack := []) : Color × Nat :=
  let t := tree points
  let binding := s.binding past acks commit base t
  let plan := jobs points ++ (⟨binding, []⟩ : Book).replays 9 0 t
  (judge (owed points) plan (plan.map (answer t)) [],
    counted (tree basePoints).man t.man + ((binding.filter fun e => s.parts t e && !excused (old t) e).map (·.what)).eraseDups.length)

/-- The server of this page. -/
def here : Server := {}

def first : Commit := ⟨1, []⟩
def second : Commit := ⟨2, [1]⟩
def sibling : Commit := ⟨3, [1]⟩
def third : Commit := ⟨4, [2, 1]⟩
/-- of the sibling and the second -/
def merge : Commit := ⟨5, [3, 2, 1]⟩

/-- The law and the code that breaks it; the code mended; the code as it was, under a law that asks for less. -/
def wrong : Point := { claim := 1, law := 10, code := 100 }
def mend : Point := { claim := 1, law := 10, code := 200 }
def weak : Point := { claim := 1, law := 12, code := 100 }

/-- **A red result is forgotten.** A commit adds a law that is false at the input 7. Its first run draws 7 and is red. Its
second run draws something else. Without a ledger it is green, and its count is 0. Here the input 7 is run again. -/
theorem red_again : let none : Server := { keeps := fun _ _ => false }
    none.qualify [red second [wrong]] second first [wrong] [wrong] = (.green, 0) ∧
    none.qualify [red second [wrong]] second first [wrong] [] = (.green, 0) ∧
    here.qualify [red second [wrong]] second first [wrong] [] = (.red, 0) := by decide

/-- **A refuted law is removed.** A commit adds a law, and a run finds a counterexample. The next commit takes the law out
and leaves the code. The law was in no manifest that the server stored, so without a ledger the count is 0. -/
theorem refuted_law_removed : let none : Server := { keeps := fun _ _ => false }
    none.qualify [red second [wrong]] third first [] [] = (.green, 0) ∧
    here.qualify [red second [wrong]] third first [] [] = (.green, 1) := by decide

/-- The entry that the run of the second commit leaves. -/
def entry : Entry := ⟨0, ⟨1, law 10, .of [100], some 100, .refuted 7⟩⟩

/-- **A replay that passes settles nothing.** The code is mended on another branch, and the witness passes there. If that
settles the entry, the branch with the refuted code is green with a count of 0. -/
theorem sibling_settles : let pass : Record := answer (tree [mend]) (again 9 0 1 7)
    let server : Server := { settles := fun past _ _ e => past.any fun r => r.records.any fun x => decide (e = entry ∧ x = pass) }
    let past : List Ran := [red second [wrong], ⟨sibling, some (.verdict .green), [mend], (jobs [mend]).map (answer (tree [mend])) ++ [pass]⟩]
    server.qualify past third first [wrong] [] = (.green, 0) ∧ here.qualify past third first [wrong] [] = (.red, 0) := by decide

/-- **An acknowledgement is for the code that was read.** On one side of a merge the function is gone and its law too, and the
owner acknowledged that list. The refuted code comes in from the other side, under a law that asks for less. If the
acknowledgement settles the entry for every code, the count is 0. -/
theorem read_on_other_code : let acks : List Ack := [⟨(tree []).code, [entry]⟩]
    let server : Server := { settles := fun _ acks _ e => acks.any fun a => decide (e ∈ a.list) }
    server.qualify [red second [wrong]] merge sibling [weak] [] acks = (.green, 0) ∧
    here.qualify [red second [wrong]] merge sibling [weak] [] acks = (.green, 1) := by decide

/-- And where the owner acknowledged the list of a commit with the refuted code, it does not come back. -/
theorem read_on_this_code :
    here.qualify [red second [wrong]] third sibling [weak] [] [⟨(tree [weak]).code, [entry]⟩] = (.green, 0) := by decide

/-- **An amended commit does not leave its entries behind.** The red commit is amended, or the branch is put on a new base.
The red commit is then no ancestor of the candidate. If only ancestors are asked, the refuted law is gone with a count
of 0. -/
theorem amended : let server : Server := { looks := fun e c _ => e.name == c.name || c.behind.contains e.name }
    server.qualify [red second [wrong]] sibling first [] [] = (.green, 0) ∧
    here.qualify [red second [wrong]] sibling first [] [] = (.green, 1) := by decide

/-- **An entry binds wherever the base is.** A commit is refuted. Its child does not have the function: the entry is on the
list, the owner acknowledges it, and the child is released. The next commit brings the code back under a law that asks for
less. Or the child mends the code and is released, and the next commit brings the refuted code back with its law. The red
commit is behind the base now. If such entries do not bind, both are green with a count of 0. -/
theorem behind_the_base : let server : Server := { looks := fun e _ base => !base.behind.contains e.name }
    let next : Commit := ⟨6, [4, 2, 1]⟩
    let acks : List Ack := [⟨(tree []).code, [entry]⟩]
    server.qualify [red second [wrong]] next third [weak] [] acks = (.green, 0) ∧
    here.qualify [red second [wrong]] next third [weak] [] acks = (.green, 1) ∧
    server.qualify [red second [wrong]] next third [wrong] [mend] = (.green, 0) ∧
    here.qualify [red second [wrong]] next third [wrong] [mend] = (.red, 0) := by decide

/-- **A run that was stopped counts too.** It found the counterexample, and then its time was over. If only runs with a
verdict are kept, that counterexample is lost. -/
theorem stopped : let server : Server := { keeps := fun r _ => match r.ended with | some (.verdict _) => true | _ => false }
    ∀ ended ∈ [none, some .overBudget],
      server.qualify [red second [wrong] ended] third first [] [] = (.green, 0) ∧
      here.qualify [red second [wrong] ended] third first [] [] = (.green, 1) := by decide

/-- **The whole promise is compared.** The name is kept, the minimum is kept, and the law under that name asks for less. If
only the minimum is compared, the count is 0. -/
theorem promise_changed : let server : Server := { parts := fun t e => match t.promise e.what.claim with
      | some p => !e.what.promise.min.le p.min
      | none => true }
    server.qualify [red second [wrong]] third first [weak] [] = (.green, 0) ∧
    here.qualify [red second [wrong]] third first [weak] [] = (.green, 1) := by decide

/-- **What was not met for another reason is kept as well.** The run ended without an answer for claim 1, and the next commit
takes the claim out. If only counterexamples are kept, the count is 0. -/
theorem unmet_removed : let ran : Ran := ⟨second, some .overBudget, [mend], [⟨⟨2, sampling⟩, held⟩]⟩
    let server : Server := { keeps := fun _ e => e.what.failure != .unmet }
    server.qualify [ran] third first [] [] = (.green, 0) ∧ here.qualify [ran] third first [] [] = (.green, 1) := by decide

/-- **The tasks are kept and compared.** Two engines are asked about claim 1. One meets its minimum, and the other gives no
conclusion. The next commit takes that engine off the claim and keeps the promise. If the tasks are not compared, or if the
claim is not kept because its minimum was met, the count is 0. -/
theorem task_removed : let two : Point := { mend with engines := [100, 101] }
    let ran : Ran := ⟨second, some .overBudget, [two], [⟨⟨1, sampling⟩, held⟩, ⟨⟨2, sampling⟩, held⟩]⟩
    let promiseOnly : Server := { parts := fun t e => match t.promise e.what.claim with
      | some p => !decide (AtLeast (.promise p) (.promise e.what.promise))
      | none => true }
    let notSatisfied : Server := { keeps := fun r e => (owed r.points).any fun o => o.1 == e.what.claim && !sat r.records o }
    promiseOnly.qualify [ran] third first [mend] [] = (.green, 0) ∧ notSatisfied.qualify [ran] third first [mend] [] = (.green, 0) ∧
    here.qualify [ran] third first [mend] [] = (.green, 1) ∧ here.qualify [ran] third first [two] [] = (.green, 0) := by decide

/-- **A claim is known by its name, and not by a hash of its statement.** The same law is stated again in the next commit, and
a helper of it has another text: its hash is 11. If the hash is a part of the identity, the entry is about a claim that the
candidate does not have, and the witness is not run. -/
theorem identity_by_hash :
    (⟨[entry], []⟩ : Book).replays 9 0 (tree [⟨1, 11, 100, [100]⟩]) = [again 9 0 1 7] ∧
    (⟨[entry], []⟩ : Book).replays 9 0 (tree [⟨1011, 11, 100, [100]⟩]) = [] := by decide

/-- **The ordinary way out costs nothing.** The code is mended and the law stays: the witness is run and passes, and the count
is 0. And the code is mended and the law is changed as well: the witness passes under the old law, so nothing is listed. -/
theorem mended : here.qualify [red second [wrong]] third first [mend] [] = (.green, 0) ∧
    here.qualify [red second [wrong]] third first [{ weak with code := 200 }] [] = (.green, 0) := by decide

/-- **The price.** The law was wrong and the code was right: mending the law is counted. And a branch that never had the
function gets the entry of another branch on its list. That takes one acknowledgement. -/
theorem price : here.qualify [red second [wrong]] third first [weak] [] = (.green, 1) ∧
    here.qualify [red second [wrong]] sibling first [] [] = (.green, 1) ∧
    here.qualify [red second [wrong]] sibling first [] [] [⟨(tree []).code, [entry]⟩] = (.green, 0) := by decide

/-- **Limit: the refuted code under a new name.** The function that was refuted gets a new name with a law that asks for less,
and the old name gets a function that passes. The count is 0. -/
theorem renamed : here.qualify [red second [wrong]] third first [mend, { weak with claim := 3 }] [] = (.green, 0) := by decide

/-- **Limit: a law that no run of the server saw.** It is false, and it is taken out before the first run. Nothing is kept of
it, and the count is 0. -/
theorem never_run : here.qualify [] third first [] [] = (.green, 0) := by decide

/-- **Limit: a claim that was met in a red run.** The run is red for claim 2. Claim 1 is new and was met, and the next commit
takes it out. It is in no ledger and in no manifest of the base, and the count is 0. -/
theorem met_and_dropped : let ran : Ran := ⟨second, some .overBudget, [mend], [⟨⟨1, sampling⟩, held⟩]⟩
    here.qualify [ran] third first [] [] = (.green, 0) := by decide

end Trace
end Spec3.Ledger
