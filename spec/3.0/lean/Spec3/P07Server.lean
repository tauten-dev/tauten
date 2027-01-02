import Spec3.P12Cache
/-!
# Page 7: the server, as one machine

The server keeps what its runs reported. From that it computes the verdict of a run with the entries
that the run leaves in the ledger, and the count. First comes the ledger: what an entry is, which bind, and what becomes of them. Then
the machine: a state, the events, and one step. Then what holds in every state that it can reach. `P07Search` tries it in a small world.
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

/-- Was the witness read back from what was written down and run again, and did the claim of the same tree fail again? -/
abbrev Fails := Claim → Nat → Bool

/-- A counterexample that did not fail again, or that nobody ran again, is kept as unresolved. -/
def resolved (fails : Fails) (c : Claim) : Failure → Failure
  | .refuted w => if fails c w then .refuted w else .unresolved w
  | f => f

/-- The entry for one thing that the run with this number did not see met. A claim that the tree does not state has none. -/
def Tree.entry (t : Tree) (run : Nat) (fails : Fails) (c : Claim) (f : Failure) : Option Entry :=
  (t.promise c).map fun p => ⟨run, t.what c p (resolved fails c f)⟩

/-- **What one tier leaves**: everything owed that it did not see met. Neither its colour nor how the run ended is asked for. -/
def kept (run : Nat) (t : Tree) (fails : Fails) (obs : List Ob) (J : Plan) (R : List Record) : List Entry :=
  (failures obs J R).filterMap fun f => t.entry run fails f.1 f.2

/-- The owner acknowledged the list of a qualified commit: the entries on it, and the code of that commit. -/
structure Ack where
  code : Claim → Option Nat
  list : List Entry

/-- What the server has stored when a run begins. -/
structure Book where
  entries : List Entry
  acks : List Ack

/-! ## Which entries bind, and what is run again -/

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
  | _ => none

/-! ## What is counted -/

/-- The candidate does not keep what the entry is about: the point is gone, its promise is not at least as tight, a task of it
is gone, or its types do not admit the witness any more. From an entry whose witness is unresolved every candidate parts, for
nothing can be run again. -/
def parted (t : Tree) (e : Entry) : Bool := match t.promise e.what.claim with
  | none => true
  | some p => !decide (AtLeast (.promise p) (.promise e.what.promise)) || !e.what.tasks.sub (t.tasks e.what.claim) || (match e.what.failure with
    | .refuted w => !t.accepts e.what.claim w
    | .unresolved _ => true
    | _ => false)

/-- What came out when the server ran the witness under the entry's own statement, on the function that the candidate has by
that name. `none`: that statement cannot be built with the candidate. -/
abbrev Old := Entry → Option Bool

/-- The function passes the statement that refuted it, so there is nothing to read. It excuses the counterexample, and no other
entry of the same run. -/
def excused (old : Old) (e : Entry) : Bool := match e.what.failure with
  | .refuted _ => old e == some true
  | _ => false

/-- **The list**: each entry that binds, that the candidate parted from, and that is not excused. -/
def Book.listed (b : Book) (old : Old) (t : Tree) : List Entry := (b.binding t).filter fun e => parted t e && !excused old e

/-- What was not met in the same way in two runs, or at two tiers, is counted once. -/
def distinct (listed : List Entry) : Nat := (listed.map (·.what)).eraseDups.length

/-- The count against one base: the keys that changed, and what is on the list. -/
def count (b : Book) (old : Old) (base : Man) (t : Tree) : Nat := counted base t.man + distinct (b.listed old t)

theorem distinct_zero {listed : List Entry} : distinct listed = 0 ↔ listed = [] := by
  rw [distinct, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  simp only [List.mem_eraseDups, List.mem_map, not_exists, not_and]
  exact ⟨fun h e he => h _ e he rfl, fun h _ e he _ => h e he⟩

/-! ## What these give -/

theorem settled_iff {acks : List Ack} {t : Tree} {e : Entry} : settled acks t e = true ↔
    ∃ a ∈ acks, e ∈ a.list ∧ (t.code e.what.claim = e.what.code → a.code e.what.claim = e.what.code) := by
  simp only [settled, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact exists_congr fun a => and_congr Iff.rfl (and_congr Iff.rfl (Decidable.imp_iff_not_or.symm))

/-- **An entry binds until the owner acknowledged a list with it**, and for code that failed, a list of a commit with that
code. A later run that passes settles nothing. -/
theorem binds_until_read {acks : List Ack} {t : Tree} {e : Entry} : settled acks t e = false ↔
    ∀ a ∈ acks, e ∈ a.list → t.code e.what.claim = e.what.code ∧ a.code e.what.claim ≠ e.what.code := by
  simp only [← Bool.not_eq_true, settled_iff, not_exists, not_and]
  exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ => Classical.not_imp

/-- **The ledger asks for exactly these jobs.** -/
theorem replays_exact {b : Book} {runner limits : Nat} {t : Tree} {j : Job} : j ∈ b.replays runner limits t ↔
    ∃ e ∈ b.binding t, ∃ w, e.what.failure = .refuted w ∧ (∃ p, t.promise e.what.claim = some p) ∧
      t.accepts e.what.claim w = true ∧ j = ⟨e.what.claim, ⟨runner, 0, limits, .replay w⟩⟩ := by
  simp only [Book.replays, List.mem_filterMap]
  refine exists_congr fun e => and_congr Iff.rfl ?_
  cases e.what.failure with
  | unresolved _ => simp
  | unanswered _ => simp
  | unmet => simp
  | refuted w =>
    simp only [Failure.refuted.injEq, exists_eq_left', Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.isSome_iff_exists, Option.some.injEq]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c.symm⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c.symm⟩⟩

end Spec3.Ledger

namespace Spec3.Server
open Spec3.Judge hiding Cov
open Spec3.Judge.Tiers Spec3.Ledger
open Spec3.Ratchet (Man Promise AtLeast Key Entry counted countedWith mark policy afterTheRun toolPin)

/-! ## What the server is told, and by whom -/

/-- Who computed a value. The server reads the repository and keeps its own store. The tool of the base is a released version, which reads
the files and the policy of the candidate by itself. The tool of the candidate is the one that is under examination. -/
inductive Who where | server | base | candidate

/-- A value, with who computed it in its type. So a function that takes the value of one cannot be given that of another. -/
structure By (who : Who) (α : Type) where
  val : α

/-- What the tool of the base reads in the files of a commit. -/
structure Reading where
  /-- the claims, each with its promise -/
  stated : List (Claim × Promise)
  /-- the minimum of a claim at a tier before the last. At the last one it is that of the promise -/
  early : Tier → Claim → Min
  /-- the tasks that a tier adds for a claim -/
  asks : Tier → Claim → List Task
  /-- the other entries of the manifest: the pins, the floors, the relaxations and so on -/
  rest : Man
  code : Claim → Option Nat
  accepts : Claim → Nat → Bool
  /-- a counterexample that is read back from the ledger: does it fail on this commit again? -/
  fails : Fails
  /-- and does it pass the statement of its entry, on the code of this commit? -/
  old : Old
  /-- the key of a job, and the most that it can show -/
  key : Job → Nat
  grant : Job → Grant
  /-- what runs a counterexample again, with its limits -/
  runner : Nat
  limits : Nat

/-- Everything that the count may depend on, beside the state. The tool of the candidate is not in it, and nor is the history of a commit:
what it has behind it, its branch and its line are read by nothing here. -/
structure Sources where
  /-- the digests of the released versions of tauten -/
  tools : By .server (List Nat)
  read : By .base (Nat → Reading)
  /-- when this commit is counted against the stored manifest of that one: can the tool compare this entry of it? -/
  comparable : By .base (Nat → Nat → Key → Bool)

/-- And what the tool of the candidate says: a manifest of its own. It is compared, and nothing else is done with it. -/
structure World extends Sources where
  says : By .candidate (Nat → Man)

def Reading.claims (r : Reading) : List Claim := r.stated.map (·.1)
/-- The tasks that have a role. Only the ledger asks for an old input. -/
def Reading.own (r : Reading) (t : Tier) (c : Claim) : List Task := (r.asks t c).filter fun k => (roleOf t k).isSome
/-- The names of the roles that the jobs of a claim play, for its entry in the manifest. -/
def Reading.roles (r : Reading) (c : Claim) : FSet :=
  .of (Tier.d.upTo.flatMap fun t => (r.own t c).filterMap fun k => (roleOf t k).map Role.name)
/-- **The manifest of the files**: a promise and the roles for each claim, and the rest. -/
def Reading.man (r : Reading) : Man :=
  (r.stated.flatMap fun s => [(⟨.promise, s.1⟩, .promise s.2), (⟨.tasks, s.1⟩, .tasks (r.roles s.1))]) ++
    r.rest.filter fun e => e.1.kind != .promise && e.1.kind != .tasks
def Reading.tree (r : Reading) : Tree := ⟨r.man, r.code, r.accepts⟩
def Reading.min (r : Reading) (t : Tier) (c : Claim) : Min := match t, r.tree.promise c with
  | .d, some p => p.min
  | .d, none => .waived
  | t, _ => r.early t c

def Sources.of (s : Sources) (commit : Nat) : Reading := s.read.val commit
/-- The commit pins a released version of tauten, and only then is anything started. -/
def Sources.serves (s : Sources) (commit : Nat) : Bool := match (s.of commit).man.at toolPin with
  | some (.fixed d) => s.tools.val.contains d
  | _ => false

/-! ## The state -/

/-- A run goes on, or it came to its end and was green or not, or the server stopped it. -/
inductive Phase where | running | passed | failed | stopped
deriving DecidableEq, Repr

structure Going where
  commit : Nat
  tier : Tier
  /-- what the ledger asked for when it began -/
  again : List Job
  found : List Found := []
  /-- the counterexamples that were run again and failed again -/
  confirmed : List (Claim × Nat) := []
  errors : List Err := []
  phase : Phase := .running
deriving DecidableEq

/-- The owner acknowledged a report: of which commit, which keys changed against which baseline, and which entries were listed. A baseline
is known by the number of its run; `none` is the first one, the empty manifest. -/
structure Read where
  commit : Nat
  looser : List (Option Nat × Key)
  listed : List Ledger.Entry
deriving DecidableEq

/-- **All that the server keeps.** The number of a run is its place in the list. The ledger is no part of it, for it is a function of the
runs. Nor is a manifest: that of a run that has ended is one too. -/
structure State where
  runs : List Going := []
  reads : List Read := []
  /-- the runs whose commit was merged into the main line, the last one first. The first in this list is the **baseline** -/
  merged : List Nat := []
  /-- the runs whose commit was released -/
  tagged : List Nat := []
deriving DecidableEq

/-! ## What is computed from it -/

def Going.run (s : Sources) (n : Nat) (g : Going) : Run :=
  let r := s.of g.commit
  ⟨n, g.tier == .c, planAt r.own r.min r.claims g.again g.tier, r.key, r.grant⟩
/-- **The verdict of a run and what it did not see met.** -/
def Going.outcome (s : Sources) (n : Nat) (g : Going) : Color × List Missed :=
  let r := s.of g.commit
  outcomeAt r.own r.min r.claims g.again (g.run s n) g.found g.errors g.tier
/-- **The manifest of a run**: what the files say, and what its admitted records showed. -/
def Going.man (s : Sources) (n : Nat) (g : Going) : Man :=
  afterTheRun (s.of g.commit).man (s.of g.commit).claims ((g.run s n).admit g.found)

/-- An entry of the ledger, with the tier that failed and the minimum that was asked for there. -/
structure Row where
  tier : Tier
  asked : Min
  entry : Ledger.Entry
deriving DecidableEq

/-- **Was this counterexample run again, and did it fail again?** The server ran it, or it is the old input that the ledger had asked for. -/
def Going.agreed (g : Going) : Fails := fun c x => g.confirmed.contains (c, x) ||
  g.found.any fun f => f.record.job.claim == c && f.record.job.task.purpose == .replay x && f.record.ev == .refuted x

def Failure.isRefuted : Failure → Bool
  | .refuted _ => true
  | _ => false

/-- **What a run has in the ledger.** While it goes on, its counterexamples; when it has ended in any way, all that it did not see met. A
counterexample that was not run again is unresolved. -/
def Going.rows (s : Sources) (n : Nat) (g : Going) : List Row :=
  ((g.outcome s n).2.filter fun m => g.phase != .running || Failure.isRefuted m.failure).filterMap fun m =>
    ((s.of g.commit).tree.entry n g.agreed m.claim m.failure).map (Row.mk m.tier m.asked)

def State.commit (st : State) (n : Nat) : Nat := (st.runs[n]?.map (·.commit)).getD 0
def State.released (st : State) : List Nat := st.tagged.map st.commit
/-- **The baseline**: the run that was merged last. -/
def State.baseline (st : State) : Option Nat := st.merged.head?
/-- Each baseline that there ever was, the last one first. It begins with the empty manifest. -/
def State.history (st : State) : List (Option Nat) := st.merged.map some ++ [none]
/-- The manifest that the server computed for a baseline. -/
def State.man (st : State) (s : Sources) : Option Nat → Man
  | none => []
  | some n => (st.runs[n]?.map (·.man s n)).getD []

/-- **The keys that count**: what got looser or cannot be compared in the order, and each entry of the baseline that the tool cannot compare. -/
def lostKeys (can : Key → Bool) (base now : Man) : List Key :=
  (Ratchet.keysOf base now).filter fun k => (mark (base.at k) (now.at k)).counts || ((base.at k).isSome && !can k)

/-- The candidate does not keep what the entry is about, or asks for less than the tier asked for that failed. -/
def Reading.drops (r : Reading) (x : Row) : Bool := parted r.tree x.entry || !x.asked.le (r.min x.tier x.entry.what.claim)

def State.acks (st : State) (s : Sources) : List Ack := st.reads.map fun r => ⟨(s.of r.commit).code, r.listed⟩

/-- The choices of the server, each with what it does here. Another value is a server with one thing wrong, for the controls. -/
structure Rules where
  /-- what is stored of the rows of a run -/
  stores : Going → List Row → List Row := fun _ rows => rows
  /-- does an entry bind the candidate? -/
  binds : Sources → State → Nat → Ledger.Entry → Bool := fun s st commit e => !settled (st.acks s) (s.of commit).tree e
  /-- did the candidate part from it? -/
  drops : Reading → Row → Bool := Reading.drops
  /-- what this commit is counted against. Here the commit has no say -/
  base : State → Nat → Option Nat := fun st _ => st.baseline
  /-- which keys count? -/
  compares : (Key → Bool) → Man → Man → List Key := lostKeys
  /-- in which phase are records admitted? -/
  hears : Phase → Bool := (· == .running)
  /-- from which phase is a commit merged or released? -/
  accepts : Phase → Bool := (· == .passed)
  /-- do both tools have to read the same manifest in the files? -/
  agree : Bool := true
  /-- does each old input that the ledger asks for now have to be in the run? -/
  replayed : Bool := true
  /-- is a run merged only once? -/
  once : Bool := true
  /-- does a release need the last tier, and a commit that was the baseline? -/
  lastTier : Bool := true
  wasBaseline : Bool := true

variable (rules : Rules)

/-- **The ledger.** -/
def ledger (s : Sources) (st : State) : List Row := st.runs.zipIdx.flatMap fun (g, n) => rules.stores g (g.rows s n)
def binding (s : Sources) (st : State) (commit : Nat) : List Row := (ledger rules s st).filter fun x => rules.binds s st commit x.entry
/-- The jobs that it asks for. -/
def replays (s : Sources) (st : State) (commit : Nat) : List Job :=
  (⟨(binding rules s st commit).map (·.entry), []⟩ : Book).replays (s.of commit).runner (s.of commit).limits (s.of commit).tree
/-- What a commit with this manifest loses of a baseline. -/
def State.lost (s : Sources) (st : State) (commit : Nat) (now : Man) (base : Option Nat) : List Key :=
  rules.compares (s.comparable.val commit ((base.map st.commit).getD commit)) (st.man s base) now

/-- What the owner reads: each key that got looser, or that cannot be compared, with the baseline; and the entries of the ledger. -/
structure Report where
  looser : List (Option Nat × Key)
  listed : List Row
deriving DecidableEq

/-- **The report of a run**, at any tier and of any commit, against the baseline as it is now. Its arguments are what the server keeps and
what the tool of the base read. -/
def report (s : Sources) (st : State) (n : Nat) (g : Going) : Report where
  looser := (st.lost rules s g.commit (g.man s n) (rules.base st g.commit)).map (rules.base st g.commit, ·)
  listed := (binding rules s st g.commit).filter fun x => rules.drops (s.of g.commit) x && !excused (s.of g.commit).old x.entry
/-- **The count.** -/
def Report.count (r : Report) : Nat := r.looser.length + distinct (r.listed.map (·.entry))
/-- What the owner has not read. An entry that was read is settled, so it is not on the list. -/
def unread (st : State) (commit : Nat) (r : Report) : Report :=
  { r with looser := r.looser.filter fun k => !st.reads.any fun x => x.commit == commit && x.looser.contains k }

/-- **What a merge and a release both ask of a run.** It came to its end and was green. Both tools read the same manifest in the files. Each
old input that the ledger asks for now was run. And its count, computed now, is 0, or the owner has read what is in it. -/
def acceptable (w : World) (st : State) (n : Nat) (g : Going) : Bool :=
  rules.accepts g.phase && (!rules.agree || w.says.val g.commit == (w.of g.commit).man) &&
    (!rules.replayed || (replays rules w.toSources st g.commit).all g.again.contains) &&
    (unread st g.commit (report rules w.toSources st n g)).count == 0
/-- A run is merged once. So what the owner read of one merge is not taken for the next. -/
def mergeable (w : World) (st : State) (n : Nat) (g : Going) : Bool :=
  !(rules.once && st.merged.contains n) && acceptable rules w st n g
/-- A release is a tag on a commit that was the baseline, after a run at the last tier. -/
def releasable (w : World) (st : State) (n : Nat) (g : Going) : Bool :=
  (!rules.lastTier || g.tier == .d) && (!rules.wasBaseline || (st.merged.map st.commit).contains g.commit) && !st.tagged.contains n &&
    acceptable rules w st n g

/-! ## The step -/

inductive Event where
  | start (commit : Nat) (tier : Tier)
  | admit (run : Nat) (found : Found)
  /-- a counterexample of the run is read back from what was written down, and run again -/
  | confirm (run : Nat) (claim : Claim) (input : Nat)
  /-- its last engine has ended, with these errors -/
  | complete (run : Nat) (errors : List Err)
  /-- its time is over, or the server finds it dead -/
  | stop (run : Nat)
  /-- its commit, which is the merged result, is accepted on the main line, and is the baseline from now on -/
  | merge (run : Nat)
  /-- its commit is tagged as a release. The baseline does not move -/
  | release (run : Nat)
  /-- the owner has read the report of this run -/
  | acknowledge (run : Nat)
deriving DecidableEq

def State.at (st : State) (n : Nat) (g : Going) : State := { st with runs := st.runs.set n g }

/-- **The step.** What is not allowed changes nothing. -/
def step (w : World) (st : State) : Event → State
  | .start c t => if t.server && w.serves c then
      { st with runs := st.runs ++ [{ commit := c, tier := t, again := replays rules w.toSources st c }] }
    else st
  | .admit n f => match st.runs[n]? with
    | some g => if rules.hears g.phase && (g.run w.toSources n).valid f then st.at n { g with found := g.found ++ [f] } else st
    | none => st
  | .confirm n c x => match st.runs[n]? with
    | some g => if rules.hears g.phase && (g.found.any fun f => f.record.job.claim == c && f.record.ev == .refuted x) &&
        (w.of g.commit).fails c x then st.at n { g with confirmed := (c, x) :: g.confirmed } else st
    | none => st
  | .complete n X => match st.runs[n]? with
    | some g => if g.phase == .running then
        let g := { g with errors := X }
        st.at n { g with phase := if (g.outcome w.toSources n).1 == .green then .passed else .failed }
      else st
    | none => st
  | .stop n => match st.runs[n]? with
    | some g => if g.phase == .running then st.at n { g with phase := .stopped } else st
    | none => st
  | .merge n => match st.runs[n]? with
    | some g => if mergeable rules w st n g then { st with merged := n :: st.merged } else st
    | none => st
  | .release n => match st.runs[n]? with
    | some g => if releasable rules w st n g then { st with tagged := n :: st.tagged } else st
    | none => st
  | .acknowledge n => match st.runs[n]? with
    | some g => if g.phase == .passed then
        let r := report rules w.toSources st n g
        let read := ⟨g.commit, r.looser, r.listed.map (·.entry)⟩
        if st.reads.contains read then st else { st with reads := read :: st.reads }
      else st
    | none => st

/-- The state after these events, from the first on. -/
def after (w : World) (events : List Event) : State := events.foldl (step rules w) {}

end Spec3.Server
