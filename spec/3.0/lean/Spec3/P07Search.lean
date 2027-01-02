import Spec3.P07Server
import Spec3.P07Oracle
import Std.Data.HashMap
/-!
# Page 7: the machine in a small world

The same step, tried. First the world: a few commits, and engines that answer as the code is. Then the traces: on the machine as it is, and
on machines that have one rule wrong. Last a search over all sequences of events, up to a length.

The commits of this world have a history and a line. No server of `P07Server` can read them: only the wrong ones here do, which are given the
list of commits.

Three traces are named `Release.Trace`, because the table of `../trace` cites them so.
-/
namespace Spec3.Server.Small
open Spec3.Judge hiding Cov
open Spec3.Judge.Tiers Spec3.Ledger Spec3.Server
open Spec3.Ratchet (Man Promise AtLeast counted countedWith mark toolPin)

/-! ## The world

Claim 1 is a law of one function. The law 10 is what the function is meant to do. The code 100 breaks it at the input 7, and the code 200
does not. The law 12 asks for less, and no input breaks it. Claim 0 is a budget, in every commit, and needs no engine. -/

/-- What is true in this world: which input breaks which law on which code. -/
def breaks (meaning _domain : Nat) (code : Option Nat) (witness : Nat) : Bool := meaning == 10 && code == some 100 && witness == 7

/-- A claim of a commit: its law, the code of its function, the engines that are asked, and the minimum before a merge, where it is
another than the one of the promise. -/
structure Point where
  claim : Claim := 1
  law : Nat
  code : Nat
  engines : List Nat := [100]
  /-- and those that only the last tier asks -/
  late : List Nat := []
  early : Option Min := none

structure Work where
  name : Nat
  behind : List Nat := []
  line : Nat := 1
  points : List Point := []
  pin : Nat := 1
  rest : Man := []
  /-- what the server reads back from a counterexample that it wrote down -/
  reads : Nat → Nat := id
  /-- can the tool that counts this commit compare that entry of a stored manifest? -/
  compares : Ratchet.Key → Bool := fun _ => true
  /-- what the tool of the candidate says beside the truth -/
  lies : Man := []

def covers (l : List Nat) (h : l ≠ [] := by simp) : Judge.Cov := .of l h
def need (k : Judge.Cov := covers [1, 2]) : Min := .need k Strength.sampled.admits (.of [])
def law (meaning : Nat) : Promise := ⟨meaning, 1, 1, need, (0, 0, 0)⟩
def budget : Promise := ⟨50, 1, 1, .structural, (0, 0, 0)⟩
def sampling (engine : Nat := 100) : Task := ⟨engine, 0, 0, .evidence⟩

def Work.reading (w : Work) : Reading where
  stated := w.points.map (fun p => (p.claim, law p.law)) ++ [(0, budget)]
  early t c := match t, w.points.find? (·.claim == c) with
    | .c, some p => p.early.getD need
    | _, _ => .structural
  asks t c := match t, w.points.find? (·.claim == c) with
    | .c, some p => p.engines.map (sampling ·)
    | .d, some p => p.late.map (sampling ·)
    | _, _ => []
  rest := (toolPin, .fixed w.pin) :: w.rest
  code c := (w.points.find? (·.claim == c)).map (·.code)
  accepts _ _ := true
  fails c x := match w.points.find? (·.claim == c) with
    | some p => breaks p.law 1 (some p.code) (w.reads x)
    | none => false
  old e := match e.what.failure, w.points.find? (·.claim == e.what.claim) with
    | .refuted x, some p => some (!breaks e.what.promise.meaning 1 (some p.code) x)
    | _, _ => none
  key _ := 0
  grant _ := ⟨.all, Base.sampler, .of []⟩
  runner := 9
  limits := 0

/-- Any commit that is not in the list is an empty one. -/
def world (works : List Work) : World :=
  let of (n : Nat) : Work := (works.find? (·.name == n)).getD { name := n }
  { tools := ⟨[1, 2]⟩, read := ⟨fun n => (of n).reading⟩, comparable := ⟨fun n _ => (of n).compares⟩
    says := ⟨fun n => (of n).lies ++ (of n).reading.man⟩ }

/-- What an honest engine finds for a job on this commit. The sampler never draws 7. -/
def answer (r : Reading) (j : Job) : Judge.Ev := match j.task.purpose, r.tree.promise j.claim with
  | .replay x, some p => if breaks p.meaning p.domain (r.code j.claim) x then .refuted x else .held (covers [x]) Base.sampler (.of [])
  | .replay x, none => .refuted x
  | _, _ => .held (covers [1, 2]) Base.sampler (.of [])

/-! ## Scripts -/

variable (rules : Rules)

/-- An event, or a few that depend on the state. -/
inductive Act where
  | ev (e : Event)
  /-- every job without a record is answered by an honest engine -/
  | rest (run : Nat)
  /-- a run of this commit at tier d that starts, is answered and completes, and then the commit is merged and released; and with the report
  read before that -/
  | whole (commit : Nat)
  | read (commit : Nat)

def silent (w : World) (st : State) (n : Nat) : List Job := match st.runs[n]? with
  | some g => (g.run w.toSources n).plan.filter fun j => !g.found.any (·.record.job == j)
  | none => []
def honest (w : World) (st : State) (n : Nat) : List Event := match st.runs[n]? with
  | some g => (silent w st n).map fun j => .admit n ⟨⟨j, answer (w.of g.commit) j⟩, 0, n⟩
  | none => []
def play (w : World) (st : State) (events : List Event) : State := events.foldl (step rules w) st
def act (w : World) (st : State) : Act → State
  | .ev e => step rules w st e
  | .rest n => play rules w st (honest w st n)
  | .whole c => let n := st.runs.length; let st := step rules w st (.start c .d)
    play rules w (play rules w st (honest w st n)) [.complete n [], .merge n, .release n]
  | .read c => let n := st.runs.length; let st := step rules w st (.start c .d)
    play rules w (play rules w st (honest w st n)) [.complete n [], .acknowledge n, .merge n, .release n]
def script (w : World) (acts : List Act) : State := acts.foldl (act rules w) {}

/-- A run of this commit that draws 7 for claim 1. That is run again. The run goes on. -/
def draws (n c : Nat) : List Act := [.ev (.start c .d), .ev (.admit n ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, n⟩), .ev (.confirm n 1 7)]
/-- The same, answered for the rest, and at its end. -/
def red (n c : Nat) : List Act := draws n c ++ [.rest n, .ev (.complete n [])]

def wrong : Point := { law := 10, code := 100 }
def mend : Point := { law := 10, code := 200 }
def weak : Point := { law := 12, code := 100 }

/-- The phase of a run, and its count against what the baseline is now. -/
def now (w : World) (st : State) (n : Nat) : Option (Phase × Nat) := st.runs[n]?.map fun g =>
  (g.phase, (unread st g.commit (report rules w.toSources st n g)).count)

/-- The commits of a trace. Commit 1 has no law, and is merged and released first. -/
def commit (name : Nat) (behind : List Nat) (points : List Point) (line : Nat := 1) : Work := { name, behind, line, points }
def first : Work := commit 1 [] []
def after1 (works : List Work) (acts : List Act) : State := script rules (world (first :: works)) (.whole 1 :: acts)
/-- What is released on this server after these acts, and the baselines that there were; the first one first. -/
def releases (works : List Work) (acts : List Act) : List Nat := (after1 rules works acts).released.reverse
def baselines (works : List Work) (acts : List Act) : List Nat :=
  let st := after1 rules works acts; (st.merged.map st.commit).reverse
/-- The last run of this commit: its phase, and the count against what the baseline is now. -/
def last (works : List Work) (acts : List Act) (commit : Nat) : Option (Phase × Nat) :=
  let w := world (first :: works); let st := script rules w (.whole 1 :: acts)
  ((List.range st.runs.length).filter fun n => (st.runs[n]?).any (·.commit == commit)).getLast?.bind (now rules w st)

/-! ## The ledger

Each trace ends with a release on a server that has one rule wrong. The server of this page does not release, and it does not merge. -/

/-- **A red result is forgotten.** A commit adds a law that is false at the input 7. Its first run draws 7 and is red. Its
second run draws something else. Without a ledger it is released. Here the input 7 is run again. -/
theorem red_again : let none : Rules := { stores := fun _ _ => [] }
    let works := [commit 2 [1] [wrong]]
    let acts := red 1 2 ++ [.whole 2]
    releases none works acts = [1, 2] ∧ releases {} works acts = [1] ∧ last {} works acts 2 = some (.failed, 0) := by decide +kernel

/-- **A refuted law is removed.** A commit adds a law, and a run finds a counterexample. The next commit takes the law out
and leaves the code. The law was in no manifest that the server stored, so without a ledger the count is 0. -/
theorem refuted_law_removed : let none : Rules := { stores := fun _ _ => [] }
    let works := [commit 2 [1] [wrong], commit 3 [2, 1] []]
    let acts := red 1 2 ++ [.whole 3]
    releases none works acts = [1, 3] ∧ releases {} works acts = [1] ∧ last {} works acts 3 = some (.passed, 1) := by decide +kernel

/-- **A replay that passes settles nothing.** The code is mended on another branch, and the witness passes there. If that
settles the entry, the branch with the refuted code is released. -/
theorem sibling_settles : let server : Rules := { binds := fun _ st _ e => !(st.runs.any fun g => g.found.any fun f =>
      f.record == ⟨again 9 0 e.what.claim 7, .held (covers [7]) Base.sampler (.of [])⟩) }
    let works := [commit 2 [1] [wrong], commit 3 [1] [mend], commit 4 [3, 2, 1] [wrong]]
    let acts := red 1 2 ++ [.whole 3, .whole 4]
    releases server works acts = [1, 3, 4] ∧ releases {} works acts = [1, 3] := by decide +kernel

/-- **An acknowledgement is for the code that was read.** On one side of a merge the function is gone and its law too, and the
owner acknowledged that list. The refuted code comes in from the other side, under a law that asks for less. If the
acknowledgement settles the entry for every code, the merge is released. -/
theorem read_on_other_code : let server : Rules := { binds := fun _ st _ e => !st.reads.any (·.listed.contains e) }
    let works := [commit 2 [1] [wrong], commit 3 [1] [], commit 4 [3, 2, 1] [weak]]
    let acts := red 1 2 ++ [.read 3, .whole 4]
    releases server works acts = [1, 3, 4] ∧ releases {} works acts = [1, 3] ∧ last {} works acts 4 = some (.passed, 1) := by decide +kernel

/-- And where the owner acknowledged the list of a commit with the refuted code, it does not come back. -/
theorem read_on_this_code :
    releases {} [commit 2 [1] [wrong], commit 3 [2, 1] [weak], commit 4 [3, 2, 1] [weak]] (red 1 2 ++ [.read 3, .whole 4]) = [1, 3, 4] := by
  decide +kernel

/-- **An amended commit does not leave its entries behind.** The red commit is amended, or the branch is put on a new base.
The red commit is then no ancestor of the candidate. If only ancestors are asked, the refuted law is gone in silence. -/
theorem amended : let server : Rules := { binds := fun _ st c e => (st.runs[e.run]?).any fun g => g.commit == c }
    let works := [commit 2 [1] [wrong], commit 3 [1] []]
    let acts := red 1 2 ++ [.whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] := by decide +kernel

/-- **An entry binds wherever the base is.** A commit is refuted. Its child does not have the function: the owner acknowledges
that, and the child is released. The next commit brings the code back under a law that asks for less. Or the child mends the code
and is released, and the next commit brings the refuted code back with its law. The red commit is behind the base now. If
such entries do not bind, both are released. (Commit 2 is behind the commits 3 and 4, and that is all of the history that this trace needs.) -/
theorem behind_the_base : let server : Rules := { binds := fun s st c e => !settled (st.acks s) (s.of c).tree e && !((st.runs[e.run]?).any fun g =>
      (st.baseline.map st.commit).any fun b => b != 1 && g.commit == 2) }
    let works (child back : List Point) := [commit 2 [1] [wrong], commit 3 [2, 1] child, commit 4 [3, 2, 1] back]
    let acts := red 1 2 ++ [.read 3, .whole 4]
    releases server (works [] [weak]) acts = [1, 3, 4] ∧ releases {} (works [] [weak]) acts = [1, 3] ∧
    releases server (works [mend] [wrong]) acts = [1, 3, 4] ∧ releases {} (works [mend] [wrong]) acts = [1, 3] := by decide +kernel

/-- **A run that was stopped counts too.** It found the counterexample, and then its time was over. If only runs with a
verdict are kept, that counterexample is lost. -/
theorem stopped : let server : Rules := { stores := fun g rows => if g.phase == .stopped then [] else rows }
    let works := [commit 2 [1] [wrong], commit 3 [2, 1] []]
    let acts := draws 1 2 ++ [.ev (.stop 1), .whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] := by decide +kernel

/-- **The whole promise is compared.** The name is kept, the minimum is kept, and the law under that name asks for less. If
only the minimum is compared, the count is 0. -/
theorem promise_changed : let server : Rules := { drops := fun r x => match r.tree.promise x.entry.what.claim with
      | some p => !x.entry.what.promise.min.le p.min
      | none => true }
    let works := [commit 2 [1] [wrong], commit 3 [2, 1] [weak]]
    let acts := red 1 2 ++ [.whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] := by decide +kernel

/-- **"Weakened or incomparable", and not "differs".** A law was not met at its minimum. The next commit asks for more inputs, and
the one after that for fewer. If every other promise were listed, the first would be listed, though it drops nothing. -/
theorem strengthened : let e : Ledger.Entry := ⟨0, ⟨1, law 10, .of [100], some 200, .unmet⟩⟩
    let asks (k : Judge.Cov) : Tree := ⟨[(⟨.promise, 1⟩, .promise { law 10 with min := need k }), (⟨.tasks, 1⟩, .tasks (.of [100]))], fun _ => some 200, fun _ _ => true⟩
    let more := asks (covers [1, 2, 3])
    (more.promise 1 != some e.what.promise) = true ∧ (⟨[e], []⟩ : Book).listed (fun _ => none) more = [] ∧
      (⟨[e], []⟩ : Book).listed (fun _ => none) (asks (covers [1])) = [e] := by decide

/-- **What was not met for another reason is kept as well.** The run ended without an answer for claim 1, and the next commit
takes the claim out. If only counterexamples are kept, the count is 0. -/
theorem unmet_removed : let server : Rules := { stores := fun _ rows => rows.filter fun x => Failure.isRefuted x.entry.what.failure }
    let works := [commit 2 [1] [mend], commit 3 [2, 1] []]
    let acts := [.ev (.start 2 .d), .ev (.stop 1), .whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] := by decide +kernel

/-- **The tasks are kept and compared.** Two engines are asked about claim 1. One meets its minimum, and the other gives no
conclusion. The next commit takes that engine off the claim and keeps the promise. If the tasks are not compared, or if the
claim is not kept because its minimum was met, the count is 0. -/
theorem task_removed : let promiseOnly : Rules := { drops := fun r x => match r.tree.promise x.entry.what.claim with
      | some p => !decide (AtLeast (.promise p) (.promise x.entry.what.promise))
      | none => true }
    let notSatisfied : Rules := { stores := fun g rows => rows.filter fun x =>
      !(g.found.any fun f => f.record.job.claim == x.entry.what.claim && meets f.record.ev x.asked) }
    let two : Point := { mend with engines := [100, 101] }
    let works (next : Point) := [commit 2 [1] [two], commit 3 [2, 1] [next]]
    let acts := [.ev (.start 2 .d), .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .held (covers [1, 2]) Base.sampler (.of [])⟩, 0, 1⟩), .ev (.stop 1), .whole 3]
    releases promiseOnly (works mend) acts = [1, 3] ∧ releases notSatisfied (works mend) acts = [1, 3] ∧
    releases {} (works mend) acts = [1] ∧ releases {} (works two) acts = [1, 3] := by decide +kernel

/-- **A witness is written down so that it can be read back.** The input 7 is written as a text that another input has too, and
what is read back is 1. It does not break the law. A server that keeps 1 as the counterexample runs 1 again, and the same code
is released. Here the witness is run before the entry is made. It does not fail, the entry is unresolved, and the list has it. -/
theorem witness_by_its_text : let server : Rules := { stores := fun _ rows => rows.map fun x => match x.entry.what.failure with
      | .unresolved _ => { x with entry := { x.entry with what := { x.entry.what with failure := .refuted 1 } } }
      | _ => x }
    let works := [{ commit 2 [1] [wrong] with reads := fun _ => 1 }, commit 3 [2, 1] [wrong]]
    let acts := red 1 2 ++ [.whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] ∧ last {} works acts 3 = some (.passed, 1) := by decide +kernel

/-- **A counterexample hides no silent job.** Engine 100 refutes the claim and engine 101 gives no answer. The next commit mends
the code and takes engine 101 off. If only the counterexample is kept, the count is 0, for the mended code passes. -/
theorem silent_beside_refuted : let isFound (x : Row) := x.entry.what.failure == .refuted 7
    let server : Rules := { stores := fun _ rows => if rows.any isFound then rows.filter isFound else rows }
    let works (next : Point) := [commit 2 [1] [{ wrong with engines := [100, 101] }], commit 3 [2, 1] [next]]
    let acts := draws 1 2 ++ [.ev (.stop 1), .whole 3]
    releases server (works mend) acts = [1, 3] ∧ releases {} (works mend) acts = [1] ∧
    releases {} (works { mend with engines := [100, 101] }) acts = [1, 3] := by decide +kernel

/-- **A claim is known by its name, and not by a hash of its statement.** The same law is stated again in the next commit, and
a helper of it has another text: its hash is 11. If the hash is a part of the identity, the entry is about a claim that the
candidate does not have, and the witness is not run. -/
theorem identity_by_hash : let b : Book := ⟨[⟨0, ⟨1, law 10, .of [100], some 100, .refuted 7⟩⟩], []⟩
    b.replays 9 0 (commit 3 [] [{ wrong with law := 11 }]).reading.tree = [again 9 0 1 7] ∧
    b.replays 9 0 (commit 3 [] [{ wrong with claim := 1011, law := 11 }]).reading.tree = [] := by decide

/-- **What an earlier tier did not see met is kept with that tier.** The job of tier c shows one of its two inputs, and a job of
tier d shows both. The run is red for tier c. If the ledger has what tier d missed by itself, it has nothing, and the next
commit takes the law out. -/
theorem missed_at_an_earlier_tier : let server : Rules := { stores := fun _ rows => rows.filter (·.tier == .d) }
    let works := [commit 2 [1] [{ mend with late := [300] }], commit 3 [2, 1] []]
    let acts := [.ev (.start 2 .d), .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .held (covers [1]) Base.sampler (.of [])⟩, 0, 1⟩), .rest 1, .ev (.complete 1 []), .whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] ∧ last {} works acts 2 = some (.failed, 0) := by decide +kernel

/-- **And it is compared with what that tier asks.** The law was not met at the minimum of tier c. The next commit keeps the promise, and
asks for less at tier c. If only the promise is compared, the count is 0. -/
theorem asked_for_less : let server : Rules := { drops := fun r x => parted r.tree x.entry }
    let works := [commit 2 [1] [{ mend with late := [300] }], commit 3 [2, 1] [{ mend with late := [300], early := some (need (covers [1])) }]]
    let show1 (n : Nat) : Act := .ev (.admit n ⟨⟨⟨1, sampling⟩, .held (covers [1]) Base.sampler (.of [])⟩, 0, n⟩)
    let acts := [.ev (.start 2 .d), show1 1, .rest 1, .ev (.complete 1 []), .ev (.start 3 .d), show1 2, .rest 2, .ev (.complete 2 []), .ev (.merge 2), .ev (.release 2)]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] := by decide +kernel

/-- **The ordinary way out costs nothing.** The code is mended and the law stays: the witness is run and passes, and the commit is
released with a count of 0. And the code is mended and the law is changed as well: the witness passes under the old law. -/
theorem mended : let works (next : Point) := [commit 2 [1] [wrong], commit 3 [2, 1] [next]]
    let acts := red 1 2 ++ [.whole 3]
    releases {} (works mend) acts = [1, 3] ∧ releases {} (works { weak with code := 200 }) acts = [1, 3] := by decide +kernel

/-- **The price.** The law was wrong and the code was right: mending the law is counted. And a branch that never had the
function gets the entry of another branch on its list. That takes one acknowledgement. -/
theorem price : let works := [commit 2 [1] [wrong], commit 3 [2, 1] [weak], commit 4 [1] []]
    last {} works (red 1 2 ++ [.whole 3]) 3 = some (.passed, 1) ∧ last {} works (red 1 2 ++ [.whole 4]) 4 = some (.passed, 1) ∧
    releases {} works (red 1 2 ++ [.read 4]) = [1, 4] := by decide +kernel

/-- **Limit: the refuted code under a new name.** The function that was refuted gets a new name with a law that asks for less,
and the old name gets a function that passes. The count is 0. -/
theorem renamed : releases {} [commit 2 [1] [wrong], commit 3 [2, 1] [mend, { weak with claim := 3 }]] (red 1 2 ++ [.whole 3]) = [1, 3] := by
  decide +kernel

/-- **Limit: a law that no run of the server saw.** It is false, and it is taken out before the first run. Nothing is kept of
it, and the count is 0. -/
theorem never_run : releases {} [commit 2 [1] [wrong], commit 3 [2, 1] []] [.whole 3] = [1, 3] := by decide +kernel

/-- **Limit: a claim that was met in a red run.** The run is red for claim 2. Claim 1 is new and was met, and the next commit
takes it out. It is in no ledger and in no manifest of the base, and the count is 0. -/
theorem met_and_dropped : let more : Point := { claim := 2, law := 20, code := 300 }
    releases {} [commit 2 [1] [mend, more], commit 3 [2, 1] [more]]
      [.ev (.start 2 .d), .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .held (covers [1, 2]) Base.sampler (.of [])⟩, 0, 1⟩), .ev (.stop 1), .whole 3] = [1, 3] := by
  decide +kernel

/-! ## The baseline

Each of the wrong servers here picks for itself what a commit is counted against, or moves it by something else than a merge. All but the last
few were once the rule of this page, or a part of it. -/

def behindOf (works : List Work) (c : Nat) : List Nat := ((works.find? (·.name == c)).map (·.behind)).getD []
def lineOf (works : List Work) (c : Nat) : Nat := ((works.find? (·.name == c)).map (·.line)).getD 1
/-- The last one that was merged of those that the commit has behind it. -/
def lastBehind (works : List Work) (st : State) (c : Nat) : Option Nat := st.merged.find? fun m => (behindOf works c).contains (st.commit m)
/-- The last one that was merged of its line. -/
def lastOfLine (works : List Work) (st : State) (c : Nat) : Option Nat := st.merged.find? fun m => lineOf works (st.commit m) == lineOf works c
/-- The last run that was green, whether its commit was merged or not. -/
def lastGreen (st : State) (c : Nat) : Option Nat :=
  ((List.range st.runs.length).filter fun n => (st.runs[n]?).any fun g => g.phase == .passed && g.commit != c).getLast?

/-- **The line that a commit names is not asked.** Line 2 has a release that never had the law. Then line 1 adds the law. A commit that was
grown from line 1 takes it out and names line 2. Counted against the last release of that line it loses nothing. -/
theorem _root_.Spec3.Release.Trace.from_another_line :
    let works := [commit 2 [1] [mend], commit 3 [1] [] 2, commit 4 [2, 1] [] 2]
    let acts := [.whole 3, .whole 2, .whole 4]
    releases { base := lastOfLine works } works acts = [1, 3, 2, 4] ∧ releases {} works acts = [1, 3, 2] := by decide +kernel

/-- **A commit without a history has a baseline too.** It has nothing behind it, and names a new line. Without a baseline it loses nothing. -/
theorem first_of_a_line : let works := [commit 2 [1] [mend], commit 3 [] [] 2]
    releases { base := fun st c => (lastOfLine works st c).or (lastBehind works st c) } works [.whole 2, .whole 3] = [1, 2, 3] ∧
      releases {} works [.whole 2, .whole 3] = [1, 2] := by decide +kernel

/-- **What a commit has behind it is not asked.** Two commits grew from one release. The first adds the law and is released, and then the other
one, which never had it. If only what is behind it is asked, the law is gone. -/
theorem beside_a_release : let works := [commit 2 [1] [mend], commit 3 [1] []]
    releases { base := lastBehind works } works [.whole 2, .whole 3] = [1, 2, 3] ∧ releases {} works [.whole 2, .whole 3] = [1, 2] := by decide +kernel

/-- **A rebuilt release moves nothing.** Commit 3 has no law, and commit 2 adds it after that. Commit 3 is built once more, unchanged, and
is green. If the last green run is what the next commit is counted against, the law is gone. -/
theorem rebuilt_release : let works := [commit 2 [1] [mend], commit 3 [1] [], commit 4 [] []]
    let acts := [.whole 3, .whole 2, .whole 3, .whole 4]
    releases { base := lastGreen } works acts = [1, 3, 2, 4] ∧ releases {} works acts = [1, 3, 2] := by decide +kernel

/-- **The first of all is counted against the empty manifest.** It has a relaxation. Counted against each baseline that there is,
which is none, it loses nothing. -/
theorem first_of_all : let relaxed : Work := { first with rest := [(⟨.relaxation, 1⟩, .relaxation 1)] }
    let w := world [relaxed]
    ([] : List Man).all (fun b => counted b relaxed.reading.man == 0) = true ∧ (script {} w [.whole 1]).merged = [] ∧
      now {} w (script {} w [.whole 1]) 0 = some (.passed, 1) ∧ (script {} w [.read 1]).merged = [0] := by decide +kernel

/-- **Countermodel: a baseline that is none.** The baseline has the law, and the candidate has another. Against the empty tree the count is 0,
and against the baseline it is not. -/
theorem base_apart : let works := [commit 2 [1] [mend], commit 3 [2, 1] [weak]]
    counted (commit 9 [] []).reading.man (commit 3 [2, 1] [weak]).reading.man = 0 ∧
      releases {} works [.whole 2, .whole 3] = [1, 2] ∧ last {} works [.whole 2, .whole 3] 3 = some (.passed, 1) := by decide +kernel

/-- **An older commit is a baseline like any other.** Commit 2 adds the law. Commit 3 takes it out, and is merged first, so nothing is
counted. Commit 2 is merged after that, and the baseline has the law. The next one has not. Commit 3 has commit 2 behind it. So if the
commit that no other has behind it is the one to count against, that is commit 3, and the law is gone. -/
theorem older_released_late : let works := [commit 2 [1] [mend], commit 3 [2, 1] [], commit 4 [3, 2, 1] []]
    let tip (st : State) (_ : Nat) := st.merged.find? fun m => !st.merged.any fun m' => (behindOf works (st.commit m')).contains (st.commit m)
    let acts := [.whole 3, .whole 2, .whole 4]
    releases { base := tip } works acts = [1, 3, 2, 4] ∧ releases {} works acts = [1, 3, 2] := by decide +kernel

/-- **A commit that joins two lines** may not take the laxer one. The last release of line 1 has the law, and line 2 does not. The
commit has an older release of line 1 and the last one of line 2 behind it. It names line 2 and has no law. -/
theorem joins_two_lines : let works := [commit 2 [1] [] 2, commit 3 [1] [], commit 4 [1] [mend], commit 5 [3, 2, 1] [] 2]
    let either (st : State) (c : Nat) := st.merged.find? fun m => lineOf works (st.commit m) == lineOf works c || (behindOf works c).contains (st.commit m)
    let acts := [.whole 2, .whole 3, .whole 4, .whole 5]
    releases { base := either } works acts = [1, 2, 3, 4, 5] ∧ releases {} works acts = [1, 2, 3, 4] := by decide +kernel

/-- **It joins them for the second time.** Line 2 was joined once, and has a newer release with a new law since. -/
theorem joins_again : let works := [commit 2 [1] [], commit 3 [2, 1] [] 2, commit 4 [2, 1] [mend], commit 5 [3, 2, 1] [] 2]
    let acts := [.whole 2, .whole 3, .whole 4, .whole 5]
    releases { base := lastBehind works } works acts = [1, 2, 3, 4, 5] ∧ releases {} works acts = [1, 2, 3, 4] ∧
      last {} works acts 5 = some (.passed, 3) := by decide +kernel

/-- **It grew from a commit that was never merged.** That one had the law, and the commit takes it out and names a third line. Another line
has a release with the law. -/
theorem from_an_unmerged_parent : let works := [commit 2 [1] [] 3, commit 3 [1] [mend], commit 4 [3, 1] [mend] 2, commit 5 [3, 1] [] 3]
    let acts := [.whole 2, .whole 4, .whole 5]
    releases { base := lastBehind works } works acts = [1, 2, 4, 5] ∧ releases { base := lastOfLine works } works acts = [1, 2, 4, 5] ∧
      releases {} works acts = [1, 2, 4] ∧ last {} works acts 5 = some (.passed, 3) := by decide +kernel

/-- **A green run moves nothing**, at tier c, and at tier d if nobody read its report and nothing was merged. The next commit has no law
either. If it is counted against the last green run, the number is 0. -/
theorem green_moves_nothing : let works := [commit 2 [1] [mend], commit 3 [2, 1] [], commit 4 [3, 2, 1] []]
    let acts (t : Tier) : List Act := [.whole 2, .ev (.start 3 t), .rest 2, .ev (.complete 2 []), .ev (.start 4 .c), .rest 3, .ev (.complete 3 [])]
    (∀ t ∈ [Tier.c, .d], last { base := lastGreen } works (acts t) 4 = some (.passed, 0) ∧ last {} works (acts t) 4 = some (.passed, 3)) := by
  decide +kernel

/-- **A merge moves it, and not only a release.** A law is merged after a release, and the next commit takes it out before there is another. If
only releases are counted against, the number is 0. -/
theorem merged_since_the_release : let works := [commit 2 [1] [mend], commit 3 [2, 1] []]
    let acts : List Act := [.ev (.start 2 .c), .rest 1, .ev (.complete 1 []), .ev (.merge 1), .whole 3]
    releases { base := fun st _ => st.tagged.head? } works acts = [1, 3] ∧ releases {} works acts = [1] ∧ baselines {} works acts = [1, 2] ∧
      last {} works acts 3 = some (.passed, 3) := by decide +kernel

/-- **Each entry that the tool cannot compare counts, by its name.** A commit takes fifty pins out, and brings a tool that cannot compare one
of them with what was stored. If a manifest that cannot be read is one entry, the owner reads one line. -/
theorem fifty_at_once : let pins := (List.range 50).map fun n => (⟨.pin, 100 + n⟩, Ratchet.Entry.fixed 1)
    let works := [{ commit 2 [1] [] with rest := pins }, { commit 3 [2, 1] [] with compares := fun k => !decide (100 ≤ k.subject) }]
    let server : Rules := { compares := fun can b c => if b.all fun e => can e.1 then lostKeys can b c else [toolPin] }
    last server works [.whole 2, .whole 3] 3 = some (.passed, 1) ∧ last {} works [.whole 2, .whole 3] 3 = some (.passed, 50) := by decide +kernel
/-- And one that it cannot compare counts where nothing was changed. -/
theorem not_compared : let pin := (⟨.pin, 100⟩, Ratchet.Entry.fixed 1)
    let works := [{ commit 2 [1] [] with rest := [pin] }, { commit 3 [2, 1] [] with rest := [pin], compares := fun k => k.subject != 100 }]
    last { compares := fun _ => countedWith mark } works [.whole 2, .whole 3] 3 = some (.passed, 0) ∧
      last {} works [.whole 2, .whole 3] 3 = some (.passed, 1) := by decide +kernel

/-- **A push past the server moves nothing.** Commit 2 adds the law and is merged. Commit 3 takes it out, and is pushed to the main line
with no run. Commit 4 grows from it and changes nothing. Its number has all that the main line lost since commit 2. -/
theorem pushed_past_the_server : let works := [commit 2 [1] [mend], commit 3 [2, 1] [], commit 4 [3, 2, 1] []]
    let mainLine (st : State) (c : Nat) := st.merged.find? fun m => 3 == st.commit m || (behindOf works c).contains 3 && 1 == st.commit m
    last { base := mainLine } works [.whole 2, .whole 4] 4 = some (.passed, 0) ∧ baselines {} works [.whole 2, .whole 4] = [1, 2] ∧
      last {} works [.whole 2, .whole 4] 4 = some (.passed, 3) := by decide +kernel

/-- **Limit: a fix for an older commit reads all that came since.** Commit 2 adds a law, and is merged. A fix of commit 1 has never had it. Its
number has the law, and the owner reads that before it is released. Then it is the baseline, and to bring the law back costs nothing. -/
theorem fix_of_an_older_commit : let works := [commit 2 [1] [mend], commit 3 [1] [], commit 4 [2, 1] [mend]]
    last {} works [.whole 2, .whole 3] 3 = some (.passed, 3) ∧ releases {} works [.whole 2, .read 3, .whole 4] = [1, 2, 3, 4] := by decide +kernel

/-- **What was shown, at two tiers.** Engine 300 is asked at tier d only, and shows more points than the one of tier c. Commit 3 is commit 2
with another name. Merged at tier c and run at tier d, or both at one tier, the count is 0. Merged at tier d and run at tier c it is 1: what
was shown for the law got less, though no promise did. -/
theorem shown_at_two_tiers : let more : Point := { mend with late := [300] }
    let works := [commit 2 [1] [more], commit 3 [2, 1] [more]]
    let run (n c : Nat) (t : Tier) : List Act := [.ev (.start c t)] ++
      (if t == .d then [.ev (.admit n ⟨⟨⟨1, sampling 300⟩, .held (covers [1, 2, 3]) Base.sampler (.of [])⟩, 0, n⟩)] else []) ++
      [.rest n, .ev (.complete n [])]
    let count (base now : Tier) := last {} works (run 1 2 base ++ [.ev (.merge 1)] ++ run 2 3 now) 3
    count .c .c = some (.passed, 0) ∧ count .c .d = some (.passed, 0) ∧ count .d .d = some (.passed, 0) ∧ count .d .c = some (.passed, 1) := by
  decide +kernel

/-! ### Three histories that the server accepts, and that it should not accept unread. They are open -/

/-- **Open: an acknowledgement fits another run of the same commit.** The baseline shows the law without an assumption, and commit 3 shows it
under the assumption 1. The owner reads that, and nothing is merged. Then another run of commit 3 shows less, and it is merged: one at tier d
under the assumption 2, or one at tier c that shows nothing. For what is stored of a list is the key, and not the entry that was read. -/
theorem read_fits_another_run :
    let p : Point := { mend with engines := [], late := [100], early := some .structural }
    let w0 := world [first, commit 2 [1] [p], commit 3 [2, 1] [p]]
    let of (n : Nat) : Reading := if n == 1 then w0.of 1 else { w0.of n with
      stated := [(1, { law 10 with min := .need (covers [1, 2]) Strength.sampled.admits (.of [1, 2]) }), (0, budget)] }
    let w : World := { w0 with read := ⟨of⟩, says := ⟨fun n => (of n).man⟩ }
    let shows (n c : Nat) (under : List Nat) : List Act := [.ev (.start c .d), .ev (.admit n ⟨⟨⟨1, sampling⟩, .held (covers [1, 2]) Base.sampler (.of under)⟩, 0, n⟩),
      .rest n, .ev (.complete n [])]
    let before := [.whole 1] ++ shows 1 2 [] ++ [.ev (.merge 1)] ++ shows 2 3 [1]
    let after (run : List Act) := script {} w (before ++ [.ev (.acknowledge 2)] ++ run ++ [.ev (.merge 3)])
    now {} w (script {} w before) 2 = some (.passed, 1) ∧
      (after (shows 3 3 [2])).merged = [3, 1, 0] ∧ (after (shows 3 3 [2])).reads.length = 1 ∧
      (after [.ev (.start 3 .c), .rest 3, .ev (.complete 3 [])]).merged = [3, 1, 0] := by decide +kernel

/-- **Open: the first merge is free for the policy.** Nobody reads that its floor is waived, that a strength admits every engine, or that a tier
may take a million seconds. None of these relaxes by being there, so against the empty manifest the count is 0. -/
theorem first_merge_is_free : let loose : Work := { first with
      rest := [(⟨.floor, 1⟩, .floor .waived), (⟨.admits, 1⟩, .admits (.of [0, 1, 2, 3, 4, 5])), (⟨.seconds, 1⟩, .seconds 1000000)] }
    let st := script {} (world [loose]) [.whole 1]
    now {} (world [loose]) st 0 = some (.passed, 0) ∧ st.merged = [0] ∧ st.reads = [] := by decide +kernel

/-- **Open: what a fix of an older commit takes out stays out.** Commit 2 has fifty laws, and is merged. Commit 3 is a fix without them: 150 keys,
which the owner reads. Commit 4 has grown from commit 2 and has lost the laws too. It is merged at a count of 0, and nobody reads more. That no
loss is silent holds all the same, for the loss was read with commit 3. -/
theorem lost_for_good : let laws := (List.range 50).map fun n => { mend with claim := n + 1 }
    let works := [commit 2 [1] laws, commit 3 [1] [], commit 4 [2, 1] []]
    let st := after1 {} works [.whole 2, .read 3, .whole 4]
    last {} works [.whole 2, .whole 3] 3 = some (.passed, 150) ∧ st.merged = [3, 2, 1, 0] ∧ st.reads.length = 1 ∧
      last {} works [.whole 2, .read 3, .whole 4] 4 = some (.passed, 0) := by decide +kernel

/-- **A counterexample that was not run again is not known to be one.** A run finds the input 7 and is stopped before it was run again. The next
commit has the mended code, and the input passes there. A server that writes it down as confirmed has nothing to show. Here the owner reads it. -/
theorem stopped_before_the_replay : let server : Rules := { stores := fun _ rows => rows.map fun x => match x.entry.what.failure with
      | .unresolved y => { x with entry := { x.entry with what := { x.entry.what with failure := .refuted y } } }
      | _ => x }
    let works := [commit 2 [1] [wrong], commit 3 [2, 1] [mend]]
    let acts := [.ev (.start 2 .d), .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, 1⟩), .ev (.stop 1), .whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] ∧ last {} works acts 3 = some (.passed, 1) := by decide +kernel

/-! ## Merge and release -/

/-- **The baseline is looked up again.** Two commits grew from one that was merged. The run of the second began before the first, which adds
the law, was merged. A server that counts against the baseline of that moment merges it. -/
theorem bases_moved : let server : Rules := { base := fun st c => st.merged.find? (· < st.runs.findIdx (·.commit == c)) }
    let works := [commit 2 [1] [mend], commit 3 [1] []]
    let acts := [.ev (.start 3 .d), .ev (.complete 1 []), .whole 2, .ev (.merge 1), .ev (.release 1)]
    releases server works acts = [1, 2, 3] ∧ releases {} works acts = [1, 2] := by decide +kernel

/-- **An entry that was added since the run began is looked at.** While the run of a commit goes on, another run refutes the code that
both have. The commit has a law that asks for less. -/
theorem _root_.Spec3.Release.Trace.entry_added :
    let server : Rules := { binds := fun _ st c e => e.run < st.runs.findIdx (·.commit == c) }
    let works := [commit 2 [1] [weak], commit 3 [1] [wrong]]
    let acts := [.ev (.start 2 .d), .rest 1, .ev (.complete 1 [])] ++ draws 2 3 ++ [.ev (.merge 1), .ev (.release 1)]
    releases server works acts = [1, 2] ∧ releases {} works acts = [1] := by decide +kernel

/-- **And only one that the run would list or run again.** Meanwhile a run of another commit has no answer for a claim that
this candidate keeps. If every entry that binds stops a merge, that failure stops one that it says nothing about. -/
theorem entry_about_something_else : let server : Rules := { drops := fun _ _ => true }
    let works := [commit 2 [1] [mend], commit 3 [1] [mend]]
    let acts := [.ev (.start 2 .d), .rest 1, .ev (.complete 1 []), .ev (.start 3 .d), .ev (.stop 2), .ev (.merge 1), .ev (.release 1)]
    releases server works acts = [1] ∧ releases {} works acts = [1, 2] := by decide +kernel

/-- **The entry is made when the record is admitted.** A run has refuted the code and goes on. Another run begins after that, and its
commit is released. If entries are made when a run stops, it knows nothing of it. -/
theorem entry_at_the_end : let server : Rules := { stores := fun g rows => if g.phase == .running then [] else rows }
    let works := [commit 2 [1] [weak], commit 3 [1] [wrong]]
    releases server works (draws 1 3 ++ [.whole 2]) = [1, 2] ∧ releases {} works (draws 1 3 ++ [.whole 2]) = [1] := by decide +kernel

/-- **The server ends every run.** A run dies with no answer about the new claim, and the next commit takes the claim out. If a
dead run leaves nothing but what it had reported, the count is 0. -/
theorem run_that_died : let server : Rules := { stores := fun g rows => if g.phase == .stopped then rows.filter fun x => Failure.isRefuted x.entry.what.failure else rows }
    let works := [commit 2 [1] [mend], commit 3 [2, 1] []]
    let acts := [.ev (.start 2 .d), .ev (.stop 1), .whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] := by decide +kernel

/-- **The check and the merge are one step.** The commit of a run might be merged. Then a record is admitted that refutes its code, and it
may not be. A server that checks first and merges later goes by the first answer. -/
theorem check_then_publish : let w := world [first, commit 2 [1] [weak], commit 3 [1] [wrong]]
    let checked := script {} w [.whole 1, .ev (.start 2 .d), .rest 1, .ev (.complete 1 []), .ev (.start 3 .d)]
    let later := script {} w ([.whole 1, .ev (.start 2 .d), .rest 1, .ev (.complete 1 [])] ++ draws 2 3)
    (checked.runs[1]?).any (mergeable {} w checked 1) = true ∧ (later.runs[1]?).any (mergeable {} w later 1) = false := by decide +kernel

/-- **Only a run that came to its end and was green is accepted, and hears nothing after that.** A run is stopped; a run that is not
answered is asked for its release; a run is merged twice. A server that does not look at the phase releases the first two, and one
that hears a stopped run completes it. -/
theorem phases_matter : let any : Rules := { accepts := fun _ => true, hears := fun _ => true }
    let twice : Rules := { once := false }
    let works := [commit 2 [1] [mend]]
    let dead : List Act := [.ev (.start 2 .d), .ev (.stop 1), .rest 1, .ev (.complete 1 []), .ev (.merge 1), .ev (.release 1)]
    let early : List Act := [.ev (.start 2 .d), .ev (.merge 1), .ev (.release 1)]
    let again : List Act := [.whole 2, .ev (.merge 1), .ev (.release 1)]
    releases any works dead = [1, 2] ∧ releases {} works dead = [1] ∧ releases any works early = [1, 2] ∧ releases {} works early = [1] ∧
      baselines twice works again = [1, 2, 2] ∧ baselines {} works again = [1, 2] ∧ releases {} works again = [1, 2] := by decide +kernel

/-- **Records freeze at completion.** A run ended without an answer about the new claim. Its engine answers after that. If the record is
admitted, the run did see the claim met, its entry is gone from the ledger, and the next commit takes the claim out. Here a record that comes
after the end changes nothing. -/
theorem admitted_after_the_end : let server : Rules := { hears := fun _ => true }
    let works := [commit 2 [1] [mend], commit 3 [2, 1] []]
    let late : Event := .admit 1 ⟨⟨⟨1, sampling⟩, .held (covers [1, 2]) Base.sampler (.of [])⟩, 0, 1⟩
    let acts : List Act := [.ev (.start 2 .d), .ev (.complete 1 []), .ev late, .whole 3]
    let w := world (first :: works)
    let ended := script {} w [.whole 1, .ev (.start 2 .d), .ev (.complete 1 [])]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] ∧ step {} w ended late = ended := by decide +kernel

/-- **Limit: a run that has said nothing yet.** A run of the broken code goes on, and has not reported the record that it will. The commit
with the same code and the law that asks for less is released before. When the record comes, it binds the next candidate. -/
theorem still_running : let works := [commit 2 [1] [weak], commit 3 [1] [wrong], commit 4 [2, 1] [weak]]
    let acts : List Act := [.ev (.start 3 .d), .whole 2, .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, 1⟩), .whole 4]
    releases {} works acts = [1, 2] := by decide +kernel

/-- **Countermodel: the repository says where a change started.** Commit 1 has no law and commit 2 adds one; both were merged. The
candidate has no law. Its author writes its history again, so that it seems to start from commit 1. Counted against that, it loses nothing.
Counted against the baseline the number is 3 with either history: the promise, its tasks, and what was shown. -/
theorem _root_.Spec3.Release.Trace.history_rewritten : let works := [commit 2 [1] [mend], commit 3 [1] [], commit 4 [2, 1] []]
    let server : Rules := { base := lastBehind works }
    let acts (c : Nat) : List Act := [.whole 2, .ev (.start c .c), .ev (.complete 2 [])]
    last server works (acts 3) 3 = some (.passed, 0) ∧ last server works (acts 4) 4 = some (.passed, 3) ∧
    last {} works (acts 3) 3 = some (.passed, 3) ∧ last {} works (acts 4) 4 = some (.passed, 3) := by decide +kernel

/-! ## The search

What must never be, asked of each step that is taken. It is asked of the runs, the baselines and the acknowledgements themselves: of no
function that a rule can change. What no baseline may lose is the sentence of `P07Oracle`. -/

/-- The owner read a report with this entry, of a commit in which the function had the code that failed. -/
def wasRead (w : World) (st : State) (run : Nat) (m : Missed) (code : Option Nat) : Bool := st.reads.any fun r =>
  (w.of r.commit).code m.claim == code && r.listed.any fun e => e.run == run && e.what.claim == m.claim

/-- What the owner read about the commit of a baseline. -/
def readAbout (st : State) : Option Nat → List (Option Nat × Ratchet.Key)
  | none => []
  | some n => (st.reads.filter (·.commit == st.commit n)).flatMap (·.looser)
def history (st : State) : List (Option Nat) := st.merged.map some ++ [none]
/-- The keys that this run loses in silence, of any baseline that there was. -/
def silentLosses (w : World) (st : State) (n : Nat) (g : Going) : List Ratchet.Key :=
  Oracle.allHidden (st.man w.toSources) (readAbout st) (g.man w.toSources n) [] (history st)

/-- What is wrong when the commit of a run is merged or released. -/
def badAccept (w : World) (st : State) (n : Nat) (g : Going) : Bool :=
  let r := w.of g.commit
  let R := (g.run w.toSources n).admit g.found
  let missed := st.runs.zipIdx.flatMap fun (h, q) => (h.outcome w.toSources q).2.map (h, q, ·)
  let read := st.reads.filter (·.commit == g.commit)
  -- it did not come to a green end, or the tools read two manifests
  (g.phase != .passed || (g.outcome w.toSources n).1 != .green || w.says.val g.commit != r.man) ||
  -- a run refuted the same code under this name, and the owner did not read it
  (missed.any fun (h, q, m) => Failure.isRefuted m.failure && r.code m.claim == (w.of h.commit).code m.claim &&
    !wasRead w st q m (r.code m.claim)) ||
  -- a run found a counterexample that nobody ran again, and the owner did not read it
  (missed.any fun (h, q, m) => (match m.failure with | .refuted y => !h.agreed m.claim y | _ => false) &&
    !(st.reads.any fun x => x.listed.any fun e => e.run == q && e.what.claim == m.claim)) ||
  -- an ended run did not see a claim met at its minimum, and it is neither read nor met by this run at that minimum
  (missed.any fun (h, q, m) => h.phase != .running && !Failure.isRefuted m.failure && m.tier.le g.tier &&
    !(st.reads.any fun x => x.listed.any fun e => e.run == q && e.what.claim == m.claim) && !sat R (m.claim, m.asked)) ||
  -- it loses something of a baseline, and the owner did not read that about this commit, against the last baseline
  ((silentLosses w st n g).any fun k => !read.any fun x => x.looser.contains (st.merged.head?, k)) ||
  -- the tool cannot compare an entry of the baseline, and the owner did not read its name
  (st.man w.toSources st.merged.head?).any fun e => !w.comparable.val g.commit ((st.merged.head?.map st.commit).getD g.commit) e.1 &&
    !read.any fun x => x.looser.contains (st.merged.head?, e.1)

/-- What is wrong with a step: a bad merge or release; a run is merged twice, or a release is no commit that was a baseline at the last
tier; a run that had ended is another, or is gone; a run has an end that its verdict does not give; or the number of a run hides a loss. -/
def bad (w : World) (st st' : State) : Bool :=
  (st'.merged != st.merged && (st'.merged.eraseDups != st'.merged || st'.merged.head?.any fun n => (st.runs[n]?).any (badAccept w st n))) ||
  (st'.tagged != st.tagged && st'.tagged.head?.any fun n => (st.runs[n]?).any fun g => badAccept w st n g || g.tier != .d ||
    !st.merged.any fun m => st.commit m == g.commit) ||
  (st.runs.zipIdx.any fun (g, n) => match st'.runs[n]? with
    | none => true
    | some g' => (g.phase != .running && g' != g) ||
      (g'.phase == .passed && (g'.outcome w.toSources n).1 != .green) || (g'.phase == .failed && (g'.outcome w.toSources n).1 == .green) ||
      (g'.phase != g.phase && g'.phase == .passed && (silentLosses w st' n g').any fun k => !(report rules w.toSources st' n g').looser.any (·.2 == k)))

/-- The events that are tried in a state. A new run of each commit at these tiers, up to this number of runs. For each run, whatever
its phase: its next record, as an honest engine gives it and, where the code breaks the law, with the input 7; that this is run again;
its end; a stop; an acknowledgement; its merge; and its release. An event that changes nothing is not followed. -/
def moves (w : World) (tiers : List Tier) (commits : List Nat) (most : Nat) (st : State) : List Event :=
  (if st.runs.length < most then commits.flatMap fun c => tiers.map (Event.start c) else []) ++
  (st.runs.zipIdx.flatMap fun (g, n) =>
    let next := (silent w st n).head?.toList
    (next.flatMap fun j => ((if (w.of g.commit).fails j.claim 7 && j.task.purpose == Purpose.evidence then [Judge.Ev.refuted 7] else []) ++
      [answer (w.of g.commit) j]).map fun e => Event.admit n ⟨⟨j, e⟩, 0, n⟩) ++
    (if (g.found.any fun f => f.record.ev == .refuted 7) && g.confirmed.isEmpty then [.confirm n 1 7] else []) ++
    [.complete n [], .stop n, .acknowledge n, .merge n, .release n])

structure Searched where
  /-- how many states were reached, each counted once -/
  states : Nat
  /-- how many steps were tried that changed something -/
  steps : Nat
  /-- is there no state left from which a longer sequence could go on? -/
  all : Bool
  /-- the first events that end in a step that must not be -/
  trace : Option (List Event)
deriving DecidableEq

/-- A hash only finds a state that was seen. The states themselves are compared. -/
def seenKey (st : State) : UInt64 := hash (st.merged, st.tagged,
  st.runs.map fun g => (g.commit, g.tier == .d, g.again.length, g.confirmed.length, g.found.map (·.record.ev.label == Label.refuted),
    (match g.phase with | .running => 0 | .passed => 1 | .failed => 2 | .stopped => 3)),
  st.reads.map fun r => (r.commit, r.looser.length, r.listed.map (·.run)))

/-- **The search**: from this state, every sequence of at most `depth` of these events. -/
def search (w : World) (tiers : List Tier) (commits : List Nat) (most : Nat) (from_ : State) (depth : Nat) : Searched := Id.run do
  let mut seen : Std.HashMap UInt64 (List State) := {}
  let mut level := [(from_, ([] : List Event))]
  seen := seen.insert (seenKey from_) [from_]
  let mut states := 1
  let mut steps := 0
  for _ in [0:depth] do
    let mut next := []
    for (st, past) in level do
      for e in moves w tiers commits most st do
        let st' := step rules w st e
        if st' == st then continue
        steps := steps + 1
        if bad rules w st st' then return ⟨states, steps, false, some (e :: past).reverse⟩
        let k := seenKey st'
        let same := seen.getD k []
        if same.contains st' then continue
        seen := seen.insert k (st' :: same)
        states := states + 1
        next := (st', e :: past) :: next
    level := next
  return ⟨states, steps, level.isEmpty, none⟩

/-- A first baseline without the law; a commit that adds it with code that breaks it; and then one that takes it out, one that asks for less,
and one that mends the code. -/
def triedWorks : List Work := [first, commit 2 [1] [wrong], commit 3 [2, 1] [], commit 4 [1] [weak], commit 5 [2, 1] [mend]]
def tried : World := world triedWorks

/-! Two small worlds for what this one cannot show. In the first, the law was never broken: each commit has it or has it not. In the second a
commit keeps all, and the tool that counts it cannot compare one entry; and of another commit the two tools read two manifests. -/
def kept : List Work := [first, commit 2 [1] [mend], commit 3 [2, 1] [], commit 4 [1] []]
def unreadable : List Work := [first, { commit 2 [1] [] with rest := [(⟨.pin, 100⟩, .fixed 1)] },
  { commit 3 [2, 1] [] with rest := [(⟨.pin, 100⟩, .fixed 1)], compares := fun k => k.subject != 100 }, { commit 4 [1] [] with lies := [(⟨.pin, 100⟩, .fixed 1)] }]
/-- From here every search starts: the first commit is merged and released. -/
def startOf (works : List Work) : State := script {} (world works) [.whole 1]
/-! **The bounds.** With two runs at tier d beside the first, every sequence of events is tried in the worlds without broken code, of any length:
after 10032 and 14412 states there is nothing new. With broken code, and with runs at either tier, every sequence of seven events. In
none of these steps is anything wrong. -/
#guard search {} (world kept) [.d] [2, 3, 4] 3 (startOf kept) 30 == ⟨10032, 17607, true, none⟩
#guard search {} (world unreadable) [.d] [2, 3, 4] 3 (startOf unreadable) 30 == ⟨14412, 22976, true, none⟩
#guard (search {} tried [.d] [2, 3, 4, 5] 3 (startOf triedWorks) 7).trace.isNone
#guard (search {} (world kept) [.c, .d] [2, 3, 4] 3 (startOf kept) 7).trace.isNone

/-- **Servers with one thing wrong**: each field of `Rules`, and each rule that once picked what to count against. With each is the world in
which it is looked for. -/
def wrongRules : List (String × List Work × Rules) := [
  ("nothing is stored", triedWorks, { stores := fun _ _ => [] }),
  ("not of a stopped run", triedWorks, { stores := fun g rows => if g.phase == .stopped then [] else rows }),
  ("not while the run goes on", triedWorks, { stores := fun g rows => if g.phase == .running then [] else rows }),
  ("not run again, and written down as confirmed", triedWorks, { stores := fun _ rows => rows.map fun x => match x.entry.what.failure with
      | .unresolved y => { x with entry := { x.entry with what := { x.entry.what with failure := .refuted y } } }
      | _ => x }),
  ("nothing binds", triedWorks, { binds := fun _ _ _ _ => false }),
  ("binds its own commit", triedWorks, { binds := fun _ st c e => (st.runs[e.run]?).any fun g => g.commit == c }),
  ("the minimum alone is compared", triedWorks, { drops := fun r x => match r.tree.promise x.entry.what.claim with
      | some p => !x.entry.what.promise.min.le p.min
      | none => true }),
  ("a list of nothing", triedWorks, { drops := fun _ _ => false }),
  ("no baseline", kept, { base := fun _ _ => none }),
  ("the last one behind the commit", kept, { base := lastBehind kept }),
  ("the last green run", kept, { base := lastGreen }),
  ("the last release", kept, { base := fun st _ => st.tagged.head? }),
  ("the first baseline", kept, { base := fun st _ => st.merged.getLast? }),
  ("the promise is not compared", kept, { compares := fun can b c => (lostKeys can b c).filter (·.kind != .promise) }),
  ("what cannot be compared does not count", unreadable, { compares := fun _ => countedWith mark }),
  ("a record is heard after the end", triedWorks, { hears := fun _ => true }),
  ("any phase", triedWorks, { accepts := fun _ => true }),
  ("the tools need not agree", unreadable, { agree := false }),
  ("owed inputs need not be run", triedWorks, { replayed := false }),
  ("a run is merged twice", kept, { once := false }),
  ("a release at any tier", kept, { lastTier := false }),
  ("a release of any commit", triedWorks, { wasBaseline := false })]
/-- The servers on which the search ends without a trace. -/
def survivors (depth : Nat) : List String := wrongRules.filterMap fun (name, works, rules) =>
  let tiers := if name == "a release at any tier" then [Tier.c, .d] else [.d]
  if (search rules (world works) tiers ((works.map (·.name)).filter (· != 1)) 3 (startOf works) depth).trace.isSome then none else some name
/-! And the search can find something: on each of these servers it ends with a trace of at most seven events, with two runs beside the first. One
needs a third: a green run that is not merged, between the baseline and the run that is counted. It starts with two commits merged. -/
#guard survivors 7 == ["the last green run"]
#guard (search { base := lastGreen } (world kept) [.d] [3, 4] 4 (script {} (world kept) [.whole 1, .whole 2]) 5).trace.isSome

end Spec3.Server.Small
