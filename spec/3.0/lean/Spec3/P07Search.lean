import Spec3.P07Server
import Std.Data.HashMap
/-!
# Page 7: the machine in a small world

The same step, tried. First the world: a few commits, and engines that answer as the code is. Then the traces: on the machine as it is, and
on machines that have one rule wrong. Last a search over all sequences of events, up to a length.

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
  { git := ⟨fun n => ⟨(of n).line, (of n).line == 1, (of n).behind⟩⟩, tools := ⟨[1, 2]⟩
    read := ⟨fun n => (of n).reading⟩, says := ⟨fun n => (of n).reading.man⟩ }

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
  /-- a run of this commit that starts, is answered, completes and is published; and with the report read before that -/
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
    play rules w (play rules w st (honest w st n)) [.complete n [], .publish n]
  | .read c => let n := st.runs.length; let st := step rules w st (.start c .d)
    play rules w (play rules w st (honest w st n)) [.complete n [], .acknowledge n, .publish n]
def script (w : World) (acts : List Act) : State := acts.foldl (act rules w) {}

/-- A run of this commit that draws 7 for claim 1. It goes on. -/
def draws (n c : Nat) : List Act := [.ev (.start c .d), .ev (.admit n ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, n⟩)]
/-- The same, answered for the rest, and at its end. -/
def red (n c : Nat) : List Act := draws n c ++ [.rest n, .ev (.complete n [])]

def wrong : Point := { law := 10, code := 100 }
def mend : Point := { law := 10, code := 200 }
def weak : Point := { law := 12, code := 100 }

/-- The phase of a run, and its count against what its bases are now. -/
def now (w : World) (st : State) (n : Nat) : Option (Phase × Nat) := st.runs[n]?.map fun g =>
  (g.phase, (unread st g.commit (report rules w.toSources st n g (basesNow rules w.toSources st g.commit))).count)


/-- The commits of a trace. Commit 1 has no law, and is the first release. -/
def commit (name : Nat) (behind : List Nat) (points : List Point) (line : Nat := 1) : Work := { name, behind, line, points }
def first : Work := commit 1 [] []
/-- What is released on this server after these acts. -/
def releases (works : List Work) (acts : List Act) : List Nat := (script rules (world (first :: works)) (.whole 1 :: acts)).released
/-- The last run of this commit: its phase, and the count against what its bases are now. -/
def last (works : List Work) (acts : List Act) (commit : Nat) : Option (Phase × Nat) :=
  let w := world (first :: works); let st := script rules w (.whole 1 :: acts)
  ((List.range st.runs.length).filter fun n => (st.runs[n]?).any (·.commit == commit)).getLast?.bind (now rules w st)

/-! ## The ledger

Each trace ends with a release on a server that has one rule wrong. The server of this page does not release. -/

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
theorem amended : let server : Rules := { binds := fun s st c e => (st.runs[e.run]?).any fun g => g.commit == c || (s.git.val c).behind.contains g.commit }
    let works := [commit 2 [1] [wrong], commit 3 [1] []]
    let acts := red 1 2 ++ [.whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] := by decide +kernel

/-- **An entry binds wherever the base is.** A commit is refuted. Its child does not have the function: the owner acknowledges
that, and the child is released. The next commit brings the code back under a law that asks for less. Or the child mends the code
and is released, and the next commit brings the refuted code back with its law. The red commit is behind the base now. If
such entries do not bind, both are released. -/
theorem behind_the_base : let server : Rules := { binds := fun s st c e => !settled (st.acks s) (s.of c).tree e && !((st.runs[e.run]?).any fun g =>
      (bases s.git.val st.released c).any fun b => (s.git.val b).behind.contains g.commit) }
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
    let acts := [.ev (.start 2 .d), show1 1, .rest 1, .ev (.complete 1 []), .ev (.start 3 .d), show1 2, .rest 2, .ev (.complete 2 []), .ev (.publish 2)]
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

/-! ## The bases -/

/-- **The releases behind a commit are bases too.** Line 2 has a release that never had the law. A commit that was grown from line 1,
where the law is, takes it out and is released on line 2. Counted against the releases of its line alone it loses nothing. -/
theorem _root_.Spec3.Release.Trace.from_another_line :
    let server : Rules := { bases := fun git all c =>
      (all.filter fun r => (git r).line == (git c).line).filter fun r => !(all.any fun r' => (git r').behind.contains r) }
    let works := [commit 2 [1] [mend], commit 3 [1] [] 2, commit 4 [2, 1] [] 2]
    let acts := [.whole 2, .whole 3, .read 3, .whole 4]
    releases server works acts = [1, 2, 3, 4] ∧ releases {} works acts = [1, 2, 3] := by decide +kernel

/-- **The first release of a line has a base.** The commit has no release behind it. Without one it loses nothing. -/
theorem first_of_a_line : let server : Rules := { bases := fun git all c => if all.any (fun r => (git r).line == (git c).line) then bases git all c else
      (all.filter fun r => (git c).behind.contains r) }
    let works := [commit 2 [1] [mend], commit 3 [] [] 2]
    releases server works [.whole 2, .whole 3] = [1, 2, 3] ∧ releases {} works [.whole 2, .whole 3] = [1, 2] := by decide +kernel

/-- **The releases of the line are bases too.** Two commits grew from one release. The first adds the law and is released, and
then the other one, which never had it. Only the release behind it is asked, and the line loses the law. -/
theorem beside_a_release : let server : Rules := { bases := fun git all c => all.filter fun r => (git c).behind.contains r }
    let works := [commit 2 [1] [mend], commit 3 [1] []]
    releases server works [.whole 2, .whole 3] = [1, 2, 3] ∧ releases {} works [.whole 2, .whole 3] = [1, 2] := by decide +kernel

/-- The bases as they were: the latest release of the line, or else the latest of all, and the releases behind the commit. The last in
the list is the one that was published last. -/
def byTime (git : Nat → Git) (all : List Nat) (c : Nat) : List Nat :=
  ((all.filter fun r => (git r).line == (git c).line).getLast?.or all.getLast?).toList ++ all.filter fun r => (git c).behind.contains r

/-- **A rebuilt release moves nothing.** Commit 2 adds the law on line 1, and commit 3 is a release of line 2 that never had it. Line 3
begins without the law. It was counted against the release that was published last. So to release commit 3 again, unchanged, took
the law out of what line 3 is counted against. -/
theorem rebuilt_release : let old : Rules := { bases := byTime, once := false, basesAgain := false }
    let works := [commit 2 [1] [mend], commit 3 [1] [] 2, commit 4 [] [] 3]
    byTime (world works).git.val [1, 3, 2] 4 = [2] ∧ byTime (world works).git.val [1, 3, 2, 3] 4 = [3] ∧
    (∀ released ∈ [[1, 3, 2], [1, 3, 2, 3], [3, 2, 1]], (bases (world works).git.val released 4).contains 2) ∧
    releases old works [.whole 3, .whole 3] = [1, 3, 3] ∧ releases {} works [.whole 3, .whole 3] = [1, 3] ∧
    releases {} works [.whole 3, .whole 2, .whole 3, .whole 4] = [1, 3, 2] := by decide +kernel

/-- **The first release of all is counted against the empty manifest.** It has a relaxation. Counted against each release that there is,
which is none, it loses nothing. -/
theorem first_of_all : let relaxed : Work := { first with rest := [(⟨.relaxation, 1⟩, .relaxation 1)] }
    let w := world [relaxed]
    ([] : List Man).all (fun b => counted b relaxed.reading.man == 0) = true ∧ (script {} w [.whole 1]).released = [] ∧
      now {} w (script {} w [.whole 1]) 0 = some (.passed, 1) ∧ (script {} w [.read 1]).released = [1] := by decide +kernel

/-- **Countermodel: a base that is none.** The one release has the law, and the candidate has another. The theorem about publication took the
manifest to compare with apart from the releases. Against the empty tree the count is 0, and against the release it is not. -/
theorem base_apart : let works := [commit 2 [1] [mend], commit 3 [2, 1] [weak]]
    counted (commit 9 [] []).reading.man (commit 3 [2, 1] [weak]).reading.man = 0 ∧
      releases {} works [.whole 2, .whole 3] = [1, 2] ∧ last {} works [.whole 2, .whole 3] 3 = some (.passed, 1) := by decide +kernel

/-- **An older commit is not released late.** Commit 2 adds the law, and is not released. Commit 3 takes it out, and is: no release had it, so
nothing is counted. If commit 2 is released after that, a release has the law. The next one has not, and it is counted against commit 3
alone, for that has commit 2 behind it. So the line loses the law, and no list says so. -/
theorem older_released_late : let server : Rules := { onward := false }
    let works := [commit 2 [1] [mend], commit 3 [2, 1] [], commit 4 [3, 2, 1] []]
    let acts := [.whole 3, .whole 2, .whole 4]
    releases server works acts = [1, 3, 2, 4] ∧ releases {} works acts = [1, 3, 4] := by decide +kernel

/-- The bases without the tips of the lines of the releases behind the commit. -/
def withoutTheirLines (git : Nat → Git) (all : List Nat) (c : Nat) : List Nat :=
  let line := all.filter fun r => (git r).line == (git c).line
  let behind := tips git (all.filter (git c).behind.contains)
  all.filter (tips git line ++ behind ++ if line.isEmpty || behind.isEmpty then tips git all else []).contains

/-- **A commit that joins two lines** is counted against both, and may not take the laxer one. The last release of line 1 has the
law, and line 2 does not. The commit has an older release of line 1 and the last one of line 2 behind it. It names line 2 and has no law. -/
theorem joins_two_lines : let server : Rules := { bases := withoutTheirLines }
    let works := [commit 2 [1] [] 2, commit 3 [1] [], commit 4 [1] [mend], commit 5 [3, 2, 1] [] 2]
    let acts := [.whole 2, .whole 3, .whole 4, .whole 5]
    releases server works acts = [1, 2, 3, 4, 5] ∧ releases {} works acts = [1, 2, 3, 4] := by decide +kernel

/-! ## Publication -/

/-- **The bases are looked up again.** Two commits grew from one release. The run of the second began before the first, which adds the
law, was released. -/
theorem bases_moved : let server : Rules := { basesAgain := false }
    let works := [commit 2 [1] [mend], commit 3 [1] []]
    let acts := [.ev (.start 3 .d), .ev (.complete 1 []), .whole 2, .ev (.publish 1)]
    releases server works acts = [1, 3, 2] ∧ releases {} works acts = [1, 2] := by decide +kernel

/-- **An entry that was added since the run began is looked at.** While the run of a commit goes on, another run refutes the code that
both have. The commit has a law that asks for less. -/
theorem _root_.Spec3.Release.Trace.entry_added :
    let server : Rules := { binds := fun _ st c e => e.run < st.runs.findIdx (·.commit == c) }
    let works := [commit 2 [1] [weak], commit 3 [1] [wrong]]
    let acts := [.ev (.start 2 .d), .rest 1, .ev (.complete 1 [])] ++ draws 2 3 ++ [.ev (.publish 1)]
    releases server works acts = [1, 2] ∧ releases {} works acts = [1] := by decide +kernel

/-- **And only one that the run would list or run again.** Meanwhile a run of another commit has no answer for a claim that
this candidate keeps. If every entry that binds stops a publication, that failure stops a release that it says nothing about. -/
theorem entry_about_something_else : let server : Rules := { drops := fun _ _ => true }
    let works := [commit 2 [1] [mend], commit 3 [1] [mend]]
    let acts := [.ev (.start 2 .d), .rest 1, .ev (.complete 1 []), .ev (.start 3 .d), .ev (.stop 2), .ev (.publish 1)]
    releases server works acts = [1] ∧ releases {} works acts = [1, 2] := by decide +kernel

/-- **The entry is made when the record is admitted.** A run has refuted the code and goes on. Another run begins after that, and is
published. If entries are made when a run stops, it knows nothing of it. -/
theorem entry_at_the_end : let server : Rules := { stores := fun g rows => if g.phase == .running then [] else rows }
    let works := [commit 2 [1] [weak], commit 3 [1] [wrong]]
    releases server works (draws 1 3 ++ [.whole 2]) = [1, 2] ∧ releases {} works (draws 1 3 ++ [.whole 2]) = [1] := by decide +kernel

/-- **The server ends every run.** A run dies with no answer about the new claim, and the next commit takes the claim out. If a
dead run leaves nothing but what it had reported, the count is 0. -/
theorem run_that_died : let server : Rules := { stores := fun g rows => if g.phase == .stopped then rows.filter fun x => Failure.isRefuted x.entry.what.failure else rows }
    let works := [commit 2 [1] [mend], commit 3 [2, 1] []]
    let acts := [.ev (.start 2 .d), .ev (.stop 1), .whole 3]
    releases server works acts = [1, 3] ∧ releases {} works acts = [1] := by decide +kernel

/-- **The check and the publication are one step.** A run might be published. Then a record is admitted that refutes its code, and it
may not be. A server that checks first and publishes later goes by the first answer. -/
theorem check_then_publish : let w := world [first, commit 2 [1] [weak], commit 3 [1] [wrong]]
    let checked := script {} w [.whole 1, .ev (.start 2 .d), .rest 1, .ev (.complete 1 []), .ev (.start 3 .d)]
    let later := script {} w ([.whole 1, .ev (.start 2 .d), .rest 1, .ev (.complete 1 [])] ++ draws 2 3)
    (checked.runs[1]?).any (publishable {} w checked 1) = true ∧ (later.runs[1]?).any (publishable {} w later 1) = false := by decide +kernel

/-- **Only a run that came to its end and was green is published, and hears nothing after that.** A run is stopped; a run that is not
answered is asked for its release; a commit is released twice. A server that does not look at the phase releases all three, and one
that hears a stopped run completes it. -/
theorem phases_matter : let any : Rules := { publishes := fun _ => true, hears := fun _ => true }
    let twice : Rules := { once := false, basesAgain := false }
    let works := [commit 2 [1] [mend]]
    let dead : List Act := [.ev (.start 2 .d), .ev (.stop 1), .rest 1, .ev (.complete 1 []), .ev (.publish 1)]
    let early : List Act := [.ev (.start 2 .d), .ev (.publish 1)]
    releases any works dead = [1, 2] ∧ releases {} works dead = [1] ∧ releases any works early = [1, 2] ∧ releases {} works early = [1] ∧
      releases twice works [.whole 2, .whole 2, .ev (.publish 1)] = [1, 2, 2] ∧ releases {} works [.whole 2, .whole 2, .ev (.publish 1)] = [1, 2] := by
  decide +kernel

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

/-- The comparison as it was: against the commit that the change started from, as the repository shows it. -/
def whereItStarted (w : World) (commit : Nat) : Option Nat :=
  (w.git.val commit).behind.head?.map fun b => counted (w.of b).man (w.of commit).man

/-- **Countermodel: the repository says where a change started.** Commit 1 has no law and commit 2 adds one; both are qualified on the
main line. The candidate has no law. Its author writes its history again, so that it seems to start from commit 1. Counted against that,
it loses nothing. Against the last commit that qualified there is no number. With the true history the number is 3: the promise, its
tasks, and what was shown. -/
theorem _root_.Spec3.Release.Trace.history_rewritten : let works := [first, commit 2 [1] [mend], commit 3 [1] [], commit 4 [2, 1] []]
    let st (c : Nat) := script {} (world works) [.whole 1, .whole 2, .ev (.start c .c), .ev (.complete 2 [])]
    let number (c : Nat) := ((st c).runs[2]?).bind (againstMain (world works).toSources { st c with main := some 1 } 2)
    whereItStarted (world works) 3 = some 0 ∧ number 3 = none ∧ (st 3).main = some 1 ∧ number 4 = some 3 ∧ (st 4).main = some 2 := by decide +kernel

/-! ## The search

What must never be, asked of each step that is taken. It is asked of the runs, the releases and the acknowledgements themselves: of no
function that a rule can change. -/

/-- The owner read a report with this entry, of a commit in which the function had the code that failed. -/
def wasRead (w : World) (st : State) (run : Nat) (m : Missed) (code : Option Nat) : Bool := st.reads.any fun r =>
  (w.of r.commit).code m.claim == code && r.listed.any fun e => e.run == run && e.what.claim == m.claim

/-- What is wrong with a release, when it is made. -/
def badRelease (w : World) (st : State) (n : Nat) (g : Going) : Bool :=
  let r := w.of g.commit
  let R := (g.run w.toSources n).admit g.found
  let missed := st.runs.zipIdx.flatMap fun (h, q) => (h.outcome w.toSources q).2.map (h, q, ·)
  -- it did not come to a green end at the last tier, or its commit is a release or behind one
  (g.phase != .passed || g.tier != .d || (g.outcome w.toSources n).1 != .green || st.released.contains g.commit ||
    st.released.any fun r => (w.git.val r).behind.contains g.commit) ||
  -- a run refuted the same code under this name, and the owner did not read it
  (missed.any fun (h, q, m) => Failure.isRefuted m.failure && r.code m.claim == (w.of h.commit).code m.claim &&
    !wasRead w st q m (r.code m.claim)) ||
  -- an ended run did not see a claim met at its minimum, and it is neither read nor met by this run at that minimum
  (missed.any fun (h, q, m) => h.phase != .running && !Failure.isRefuted m.failure &&
    !(st.reads.any fun x => x.listed.any fun e => e.run == q && e.what.claim == m.claim) && !sat R (m.claim, m.asked)) ||
  -- it is looser than a release that it has to keep up with, and the owner did not read that. Such a release is behind it or in its line, or is
  -- any, where the line is new or nothing is behind; and no other such release has it behind. Where there is none it is the empty manifest
  (let git := w.git.val
    let any := !(st.released.any fun r => (git r).line == (git g.commit).line) || !st.released.any (git g.commit).behind.contains
    let all := st.released.filter fun r => any || (git r).line == (git g.commit).line || (git g.commit).behind.contains r
    let last := all.filter fun r => all.all fun r' => !(git r').behind.contains r
    (if last.isEmpty then [(none, [])] else last.map fun r => (some r, st.manOf w.toSources r)).any fun (b, m) =>
      (countedWith mark m (g.man w.toSources n)).any fun k => !st.reads.any fun x => x.commit == g.commit && x.looser.contains (b, k))

/-- What is wrong with a step. Beside a bad release: a run that had ended has other records or another end, or is gone; or a run has an
end that its verdict does not give. -/
def bad (w : World) (st st' : State) : Bool := st.runs.zipIdx.any (fun (g, n) => match st'.runs[n]? with
  | none => true
  | some g' => (g'.phase == .published && g.phase != .published && badRelease w st n g) ||
    (g.phase != .running && { g' with phase := g.phase } != g) ||
    (g.phase != .running && g'.phase != g.phase && !(g.phase == .passed && g'.phase == .published)) ||
    (g'.phase == .passed && (g'.outcome w.toSources n).1 != .green) || (g'.phase == .failed && (g'.outcome w.toSources n).1 == .green)) ||
  st'.runs.length < st.runs.length

/-- The events that are tried in a state. A new run of each commit at the last tier, up to this number of runs. For each run, whatever
its phase: its next record, as an honest engine gives it and, where the code breaks the law, with the input 7; its end; a stop;
its release; and an acknowledgement. An event that changes nothing is not followed. -/
def moves (w : World) (commits : List Nat) (most : Nat) (st : State) : List Event :=
  (if st.runs.length < most then commits.map (Event.start · .d) else []) ++
  (st.runs.zipIdx.flatMap fun (g, n) =>
    let next := (silent w st n).head?.toList
    (next.flatMap fun j => ((if (w.of g.commit).fails j.claim 7 && j.task.purpose == Purpose.evidence then [Judge.Ev.refuted 7] else []) ++
      [answer (w.of g.commit) j]).map fun e => Event.admit n ⟨⟨j, e⟩, 0, n⟩) ++
    [.complete n [], .stop n, .publish n, .acknowledge n])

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
def seenKey (st : State) : UInt64 := hash (st.main,
  st.runs.map fun g => (g.commit, g.bases, g.again.length, g.found.map (·.record.ev.label == Label.refuted),
    (match g.phase with | .running => 0 | .passed => 1 | .failed => 2 | .stopped => 3 | .published => 4)),
  st.reads.map fun r => (r.commit, r.looser.length, r.listed.map (·.run)))

/-- **The search**: from this state, every sequence of at most `depth` of these events. -/
def search (w : World) (commits : List Nat) (most : Nat) (from_ : State) (depth : Nat) : Searched := Id.run do
  let mut seen : Std.HashMap UInt64 (List State) := {}
  let mut level := [(from_, ([] : List Event))]
  seen := seen.insert (seenKey from_) [from_]
  let mut states := 1
  let mut steps := 0
  for _ in [0:depth] do
    let mut next := []
    for (st, past) in level do
      for e in moves w commits most st do
        let st' := step rules w st e
        if st' == st then continue
        steps := steps + 1
        if bad w st st' then return ⟨states, steps, false, some (e :: past).reverse⟩
        let k := seenKey st'
        let same := seen.getD k []
        if same.contains st' then continue
        seen := seen.insert k (st' :: same)
        states := states + 1
        next := (st', e :: past) :: next
    level := next
  return ⟨states, steps, level.isEmpty, none⟩

/-- A first release without the law; a commit that adds it with code that breaks it; and then one that takes it out, one that asks for less,
one that mends the code, and one that begins a new line. -/
def tried : World := world [first, commit 2 [1] [wrong], commit 3 [2, 1] [], commit 4 [1] [weak], commit 5 [2, 1] [mend], commit 6 [] [] 2]
def one : State := script {} tried [.whole 1]
/-! **The bounds.** With two runs beside the first release every sequence of events is tried, of any length: after 2839 states there is
nothing new. With three runs, every sequence of six events: 18293 states. In none of these steps is anything wrong. -/
#guard search {} tried [2, 3, 4, 5, 6] 3 one 25 == ⟨2839, 4138, true, none⟩
#guard search {} tried [2, 3, 4, 5, 6] 4 one 6 == ⟨18293, 37306, false, none⟩

/-- Servers with one thing wrong. -/
def wrongRules : List Rules := [
  { stores := fun _ _ => [] },
  { stores := fun g rows => if g.phase == .stopped then [] else rows },
  { stores := fun g rows => if g.phase == .running then [] else rows },
  { hears := fun _ => true },
  { publishes := fun _ => true },
  { once := false, basesAgain := false },
  { onward := false },
  { basesAgain := false },
  { bases := fun git all c => all.filter (git c).behind.contains }]

/-! And the search can find something: on each of these servers it ends with a trace of at most nine events. -/
#guard wrongRules.all fun rules => (search rules tried [2, 3, 4, 5, 6] 3 one 9).trace.isSome

end Spec3.Server.Small
