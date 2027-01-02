import Spec3.P12Cache
/-!
# Page 7: the server, as one machine

The server keeps what its runs reported. From that it computes what a commit is counted against, the verdict of a run with the entries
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

/-- Did the claim of the same tree fail again, when the server read the witness back from what it wrote down and ran it? -/
abbrev Fails := Claim → Nat → Bool

/-- A counterexample that did not fail again is kept as unresolved. -/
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

/-- What the repository says of a commit: its line, whether that is the main line, and the commits behind it. -/
structure Git where
  line : Nat
  main : Bool := true
  behind : List Nat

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

/-- Everything that the count may depend on, beside the state. The tool of the candidate is not in it. -/
structure Sources where
  git : By .server (Nat → Git)
  /-- the digests of the released versions of tauten -/
  tools : By .server (List Nat)
  read : By .base (Nat → Reading)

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

/-- A run goes on, or it came to its end and was green or not, or the server stopped it. A green one may be published. -/
inductive Phase where | running | passed | failed | stopped | published
deriving DecidableEq, Repr

structure Going where
  commit : Nat
  tier : Tier
  /-- what the ledger asked for when it began -/
  again : List Job
  /-- what it was to be counted against when it began -/
  bases : List Nat
  found : List Found := []
  errors : List Err := []
  phase : Phase := .running
deriving DecidableEq

/-- The owner acknowledged a report: of which commit, which keys changed against which base, and which entries were listed. -/
structure Read where
  commit : Nat
  looser : List (Option Nat × Key)
  listed : List Ledger.Entry
deriving DecidableEq

/-- **All that the server keeps.** The number of a run is its place in the list. The ledger, the releases and the bases are no part of
it, for each is a function of it. So they cannot disagree with the runs. -/
structure State where
  runs : List Going := []
  reads : List Read := []
  /-- the run that qualified the last commit of the main line -/
  main : Option Nat := none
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

def Failure.isRefuted : Failure → Bool
  | .refuted _ => true
  | _ => false

/-- **What a run has in the ledger.** While it goes on, its counterexamples; when it has ended in any way, all that it did not see met. -/
def Going.rows (s : Sources) (n : Nat) (g : Going) : List Row :=
  ((g.outcome s n).2.filter fun m => g.phase != .running || Failure.isRefuted m.failure).filterMap fun m =>
    ((s.of g.commit).tree.entry n (s.of g.commit).fails m.claim m.failure).map (Row.mk m.tier m.asked)

def State.released (st : State) : List Nat := (st.runs.filter (·.phase == .published)).map (·.commit)

/-- The **tips** of a set of releases: those that no other release in the set has behind it. -/
def tips (git : Nat → Git) (set : List Nat) : List Nat := set.filter fun r => !set.any fun r' => (git r').behind.contains r

/-- **What a commit is counted against**: the tips of the releases behind it; the tips of the line of each of those; the tips of the line
that it names; and the tips of all releases, where that line is new or no release is behind the commit. It is a choice from a set: when
something was published is not known here. -/
def bases (git : Nat → Git) (released : List Nat) (commit : Nat) : List Nat :=
  let line (l : Nat) := released.filter fun r => (git r).line == l
  let behind := tips git (released.filter (git commit).behind.contains)
  let chosen := behind ++ behind.flatMap (fun b => tips git (line (git b).line)) ++ tips git (line (git commit).line) ++
    if (line (git commit).line).isEmpty || behind.isEmpty then tips git released else []
  released.filter chosen.contains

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
  bases : (Nat → Git) → List Nat → Nat → List Nat := bases
  /-- are the bases computed again at publication? -/
  basesAgain : Bool := true
  /-- in which phase are records admitted? -/
  hears : Phase → Bool := (· == .running)
  /-- from which phase is a run published? -/
  publishes : Phase → Bool := (· == .passed)
  /-- is a commit released only once? -/
  once : Bool := true
  /-- is a commit refused that a release has behind it? -/
  onward : Bool := true

variable (rules : Rules)

/-- **The ledger.** -/
def ledger (s : Sources) (st : State) : List Row := st.runs.zipIdx.flatMap fun (g, n) => rules.stores g (g.rows s n)
def binding (s : Sources) (st : State) (commit : Nat) : List Row := (ledger rules s st).filter fun x => rules.binds s st commit x.entry
/-- The jobs that it asks for. -/
def replays (s : Sources) (st : State) (commit : Nat) : List Job :=
  (⟨(binding rules s st commit).map (·.entry), []⟩ : Book).replays (s.of commit).runner (s.of commit).limits (s.of commit).tree
def basesNow (s : Sources) (st : State) (commit : Nat) : List Nat := rules.bases s.git.val st.released commit

/-- The manifest that a release is stored with. -/
def State.manOf (st : State) (s : Sources) (commit : Nat) : Man :=
  ((st.runs.zipIdx.find? fun (g, _) => g.phase == .published && g.commit == commit).map fun (g, n) => g.man s n).getD []
/-- The manifests to compare with. Where there is no release it is the empty one. -/
def State.against (st : State) (s : Sources) (bases : List Nat) : List (Option Nat × Man) :=
  if bases.isEmpty then [(none, [])] else bases.map fun b => (some b, st.manOf s b)

/-- What the owner reads: each key that got looser, or that cannot be compared, with the base; and the entries of the ledger. -/
structure Report where
  looser : List (Option Nat × Key)
  listed : List Row
deriving DecidableEq

/-- **The report of a run against these bases.** Its arguments are what the server keeps and what the tool of the base read. -/
def report (s : Sources) (st : State) (n : Nat) (g : Going) (bases : List Nat) : Report where
  looser := (st.against s bases).flatMap fun (b, m) => (countedWith mark m (g.man s n)).map (b, ·)
  listed := (binding rules s st g.commit).filter fun x => rules.drops (s.of g.commit) x && !excused (s.of g.commit).old x.entry
/-- **The count.** -/
def Report.count (r : Report) : Nat := r.looser.length + distinct (r.listed.map (·.entry))
/-- What the owner has not read. An entry that was read is settled, so it is not on the list. -/
def unread (st : State) (commit : Nat) (r : Report) : Report :=
  { r with looser := r.looser.filter fun k => !st.reads.any fun x => x.commit == commit && x.looser.contains k }

/-- The number of a change against the main line: against the last commit that qualified there. Where the candidate does not have it
behind there is no number. -/
def againstMain (s : Sources) (st : State) (n : Nat) (g : Going) : Option Nat := match st.main with
  | none => some (counted [] (g.man s n))
  | some m => (st.runs[m]?).bind fun last =>
    if (s.git.val g.commit).behind.contains last.commit then some (counted (last.man s m) (g.man s n)) else none

/-- **May it be published?** It came to its end and was green, at the last tier. Its commit is no release yet, and no
release has it behind. Both tools read the same
manifest in the files. Its bases are still those that it began with. Each old input that the ledger asks for now was run. And its
count, computed now, is 0, or the owner has read what is in it. -/
def publishable (w : World) (st : State) (n : Nat) (g : Going) : Bool :=
  let now := basesNow rules w.toSources st g.commit
  rules.publishes g.phase && g.tier == .d && !(rules.once && st.released.contains g.commit) &&
    !(rules.onward && st.released.any fun r => (w.git.val r).behind.contains g.commit) &&
    w.says.val g.commit == (w.of g.commit).man && (!rules.basesAgain || g.bases == now) &&
    (replays rules w.toSources st g.commit).all g.again.contains &&
    (unread st g.commit (report rules w.toSources st n g (if rules.basesAgain then now else g.bases))).count == 0

/-! ## The step -/

inductive Event where
  | start (commit : Nat) (tier : Tier)
  | admit (run : Nat) (found : Found)
  /-- its last engine has ended, with these errors -/
  | complete (run : Nat) (errors : List Err)
  /-- its time is over, or the server finds it dead -/
  | stop (run : Nat)
  | publish (run : Nat)
  /-- the owner has read the report of this run -/
  | acknowledge (run : Nat)
deriving DecidableEq

def State.at (st : State) (n : Nat) (g : Going) : State := { st with runs := st.runs.set n g }

/-- **The step.** What is not allowed changes nothing. -/
def step (w : World) (st : State) : Event → State
  | .start c t => if t.server && w.serves c then
      { st with runs := st.runs ++ [{ commit := c, tier := t, again := replays rules w.toSources st c, bases := basesNow rules w.toSources st c }] }
    else st
  | .admit n f => match st.runs[n]? with
    | some g => if rules.hears g.phase && (g.run w.toSources n).valid f then st.at n { g with found := g.found ++ [f] } else st
    | none => st
  | .complete n X => match st.runs[n]? with
    | some g => if g.phase == .running then
        let g := { g with errors := X }
        let green := (g.outcome w.toSources n).1 == .green
        { st.at n { g with phase := if green then .passed else .failed } with
          main := if green && (w.git.val g.commit).main && (againstMain w.toSources st n g).isSome then some n else st.main }
      else st
    | none => st
  | .stop n => match st.runs[n]? with
    | some g => if g.phase == .running then st.at n { g with phase := .stopped } else st
    | none => st
  | .publish n => match st.runs[n]? with
    | some g => if publishable rules w st n g then st.at n { g with phase := .published } else st
    | none => st
  | .acknowledge n => match st.runs[n]? with
    | some g => if g.phase == .passed && g.tier == .d then
        let r := report rules w.toSources st n g (basesNow rules w.toSources st g.commit)
        let read := ⟨g.commit, r.looser, r.listed.map (·.entry)⟩
        if st.reads.contains read then st else { st with reads := read :: st.reads }
      else st
    | none => st

/-- The state after these events, from the first on. -/
def after (w : World) (events : List Event) : State := events.foldl (step rules w) {}

end Spec3.Server
