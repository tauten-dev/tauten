import Spec3.P07Ledger
/-!
# Page 7: when a qualification may be published

A qualification starts, comes to its end, and is published: three events, and other runs go on between them. The bases that it is
counted against, and the condition under which it may be published, come first. Then what that condition gives. Then traces of a
small server, as it is here and with one clause left out at a time.
-/
namespace Spec3.Release
open Spec3.Judge hiding Cov
open Spec3.Ratchet (Man counted)
open Spec3.Ledger

/-! ## The bases -/

/-- A published commit: its name, the line that it was released on, the commits behind it, and its stored manifest. -/
structure Released where
  commit : Nat
  line : Nat
  behind : List Nat
  man : Man
deriving DecidableEq

/-- The latest release of a line; for the first release of a line, the latest release of all. The newest is the first in the
list. -/
def latest (all : List Released) (line : Nat) : Option Released := (all.find? (·.line == line)).or all.head?

/-- The releases behind a commit that have no other release between them and it. -/
def nearest (all : List Released) (behind : List Nat) : List Released := all.filter fun r =>
  behind.contains r.commit && !all.any fun between => behind.contains between.commit && between.behind.contains r.commit

/-- **What a qualification is counted against.** -/
def bases (all : List Released) (line : Nat) (behind : List Nat) : List Released :=
  (latest all line).toList ++ nearest all behind

/-! ## The count against the main line -/

/-- **The count of a change against the main line.** `main` is what the server keeps of the commits of that line that it qualified, the
newest first. The base is the last of them, and the candidate must have it behind: otherwise there is no number. For the first commit
of a product there is no base. -/
def againstMain (main : List Released) (behind : List Nat) (candidate : Man) : Option Nat := match main with
  | [] => some (counted [] candidate)
  | last :: _ => if behind.contains last.commit then some (counted last.man candidate) else none

/-- **The history of the candidate does not choose the base.** A number is the count against the last commit of the main line that was
qualified, whatever else the candidate has behind it. -/
theorem against_the_last {last : Released} {main : List Released} {behind : List Nat} {candidate : Man} {n : Nat}
    (h : againstMain (last :: main) behind candidate = some n) : last.commit ∈ behind ∧ n = counted last.man candidate := by
  simp only [againstMain] at h
  by_cases hc : behind.contains last.commit = true
  · rw [ite_eq_left hc] at h; exact ⟨List.contains_iff_mem.1 hc, (Option.some.inj h).symm⟩
  · rw [ite_eq_right hc] at h; cases h

/-- The comparison as it was: against the commit that the change started from, as the repository shows it. -/
def whereItStarted (main : List Released) (behind : List Nat) (candidate : Man) : Option Nat :=
  (main.find? fun r => behind.contains r.commit).map fun r => counted r.man candidate

/-! ## The condition -/

/-- The run would put this entry on its list, or run its witness again. -/
def touches (b : Book) (old : Old) (t : Tree) (e : Entry) : Bool := !settled b.acks t e &&
  ((parted t e && !excused old e) || match e.what.failure with
    | .refuted w => (t.promise e.what.claim).isSome && t.accepts e.what.claim w
    | _ => false)

/-- **May it be published?** The ledger and the bases as the run began, and as they are now. The bases are the same, and no entry was
added that the run would list or whose witness it would run again. -/
def current (began now : Book) (old : Old) (t : Tree) (basesThen basesNow : List Released) : Bool :=
  basesThen == basesNow && now.entries.all fun e => began.entries.contains e || !touches now old t e

theorem mem_binding {b : Book} {t : Tree} {e : Entry} : e ∈ b.binding t ↔ e ∈ b.entries ∧ settled b.acks t e = false := by
  simp [Book.binding]

theorem settled_later {acks acks' : List Ack} (h : acks ⊆ acks') {t : Tree} {e : Entry} (l : settled acks' t e = false) :
    settled acks t e = false := by
  rw [← Bool.not_eq_true, settled_iff] at *
  exact fun ⟨a, ha, r⟩ => l ⟨a, h ha, r⟩

/-- **What was read at the start still says everything at publication.** Acknowledgements may have been added. Every entry that is on
the list now was on it when the run began, and every witness that the ledger asks for now was run. -/
theorem nothing_new {began now : Book} {old : Old} {t : Tree} {B B' : List Released} (ok : current began now old t B B' = true)
    (acks : began.acks ⊆ now.acks) :
    B = B' ∧ now.listed old t ⊆ began.listed old t ∧
      ∀ runner limits, now.replays runner limits t ⊆ began.replays runner limits t := by
  simp only [current, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    Bool.not_eq_true'] at ok
  obtain ⟨hB, ok⟩ := ok
  refine ⟨hB, fun e he => ?_, fun runner limits j hj => ?_⟩
  · obtain ⟨hb, hl⟩ := List.mem_filter.1 he
    obtain ⟨hm, hs⟩ := mem_binding.1 hb
    refine List.mem_filter.2 ⟨mem_binding.2 ⟨?_, settled_later acks hs⟩, hl⟩
    rcases ok e hm with h | h
    · exact h
    · exfalso; simp only [touches, hs, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at h
      rw [h.1] at hl; cases hl
  · obtain ⟨e, hb, w, hw, ⟨p, hp⟩, ha, rfl⟩ := replays_exact.1 hj
    obtain ⟨hm, hs⟩ := mem_binding.1 hb
    refine replays_exact.2 ⟨e, mem_binding.2 ⟨?_, settled_later acks hs⟩, w, hw, ⟨p, hp⟩, ha, rfl⟩
    rcases ok e hm with h | h
    · exact h
    · exfalso; simp [touches, hs, hw, hp, ha] at h

/-- **A publication is as good as a run that began at that moment.** A run was green with the ledger that it read when it began, and
its count was 0. It may be published now. Then its count against the same base is 0 with the ledger of now. And for each
counterexample of this ledger, those added since the run began too, the code that it refuted is not published under the same
name, unless the owner acknowledged the list of a commit with that code. -/
theorem published {breaks : Breaks} {began now : Book} {old : Old} {t : Tree} {R : List Record} {B B' : List Released}
    (ok : current began now old t B B' = true) (acks : began.acks ⊆ now.acks) (right : Right breaks now old t R)
    {tasks obs runner limits X} (green : judge obs (plan tasks obs (began.replays runner limits t)) R X = .green)
    (owed : ∀ c p, t.promise c = some p → ∃ m, (c, m) ∈ obs) {base : Man} (zero : count began old base t = 0) :
    count now old base t = 0 ∧ ∀ e ∈ now.entries, ∀ w, e.what.failure = .refuted w ∨ e.what.failure = .unresolved w →
      t.code e.what.claim = e.what.code → ∃ a ∈ now.acks, e ∈ a.list ∧ a.code e.what.claim = e.what.code := by
  obtain ⟨_, hl, hr⟩ := nothing_new ok acks
  have hz : count now old base t = 0 := by
    obtain ⟨h1, h2⟩ := count_zero.1 zero
    exact count_zero.2 ⟨h1, List.subset_nil.1 (h2 ▸ hl)⟩
  refine ⟨hz, fun e he w hw same => refuted_code right (tasks := tasks) (runner := runner) (limits := limits) (X := X) ?_ owed hz he hw same⟩
  have g := (judge_spec _ _ _ _).1 green
  refine (judge_spec _ _ _ _).2 ⟨g.noError, fun j hj => g.allConcluded j ?_, g.oneConclusion, g.somethingAsked, g.allSatisfied⟩
  rcases mem_plan.1 hj with h | h
  · exact mem_plan.2 (.inl h)
  · exact mem_plan.2 (.inr (hr runner limits h))

/-! ## A small server -/
namespace Trace
open Spec3.Ledger.Trace

/-- A commit on the line that it is meant for. -/
structure Work where
  commit : Commit
  line : Nat
  points : List Point

/-- What happens at the server. The run `n` is of one commit. -/
inductive Event where
  /-- it reads the ledger and the releases, and makes its plan -/
  | start (n : Nat) (w : Work)
  /-- a record of it is admitted -/
  | admit (n : Nat) (r : Record)
  /-- every job that is left is answered as an honest engine answers -/
  | rest (n : Nat)
  /-- it will report nothing more: it came to its end, or it is dead -/
  | stop (n : Nat)
  /-- it is asked whether it may be published, and nothing else happens; only a server that checks apart from publishing has this -/
  | check (n : Nat)
  | publish (n : Nat)

structure Going where
  n : Nat
  work : Work
  book : Book
  bases : List Released
  records : List Record := []
  stopped : Bool := false
  checked : Bool := false

structure State where
  book : Book := ⟨[], []⟩
  released : List Released := []
  runs : List Going := []

/-- A server, by its clauses. The defaults are the server of this page. -/
structure Server where
  bases : List Released → Nat → List Nat → List Released := Release.bases
  /-- are the bases looked up again at publication? -/
  basesAgain : Bool := true
  /-- which entries that were added stop a publication -/
  stops : Book → Old → Tree → Entry → Bool := touches
  /-- is an entry made when its record is admitted? Otherwise when the run stops -/
  atOnce : Bool := true
  /-- does it enter what was not met when a run stops that did not come to its verdict? -/
  ends : Bool := true
  /-- are the check and the publication one step? -/
  oneStep : Bool := true

def Going.plan (g : Going) : Plan := jobs g.work.points ++ g.book.replays 9 0 (tree g.work.points)
def Going.kept (g : Going) : List Entry :=
  let r : Ran := ⟨g.work.commit, none, g.work.points, g.records, id⟩
  Ledger.kept g.n (tree g.work.points) r.fails (owed g.work.points) (jobs g.work.points) g.records
def found (e : Entry) : Bool := match e.what.failure with | .refuted _ | .unresolved _ => true | _ => false

/-- Is the run green with a count of 0 against each of its bases, and is it current? -/
def Server.passes (s : Server) (st : State) (g : Going) : Bool :=
  let t := tree g.work.points
  judge (owed g.work.points) g.plan g.records [] == .green &&
  g.bases.all (fun b => counted b.man t.man == 0) && (g.book.listed (old t) t).isEmpty &&
  (!s.basesAgain || g.bases == s.bases st.released g.work.line g.work.commit.behind) &&
  st.book.entries.all fun e => g.book.entries.contains e || !s.stops st.book (old t) t e

def State.at (st : State) (n : Nat) (f : Going → Going) : State := { st with runs := st.runs.map fun g => if g.n == n then f g else g }
def State.enter (st : State) (es : List Entry) : State :=
  { st with book := ⟨es.filter (!st.book.entries.contains ·) ++ st.book.entries, st.book.acks⟩ }

def Server.step (s : Server) (st : State) : Event → State
  | .start n w => { st with runs := ⟨n, w, st.book, s.bases st.released w.line w.commit.behind, [], false, false⟩ :: st.runs }
  | .admit n r =>
    let st := st.at n fun g => { g with records := r :: g.records }
    if s.atOnce then st.enter ((st.runs.filter (·.n == n)).flatMap fun g => g.kept.filter found) else st
  | .rest n => st.at n fun g => { g with records := g.records ++
      ((g.plan.filter fun j => !g.records.any (·.job == j)).map (answer (tree g.work.points))) }
  | .stop n =>
    let st := st.at n fun g => { g with stopped := true }
    if s.ends then st.enter ((st.runs.filter (·.n == n)).flatMap Going.kept) else st
  | .check n => st.at n fun g => { g with checked := s.passes st g }
  | .publish n => (st.runs.filter (·.n == n)).foldl (init := st) fun st g =>
      if if s.oneStep then s.passes st g else g.checked then
        { st with released := ⟨g.work.commit.name, g.work.line, g.work.commit.behind, (tree g.work.points).man⟩ :: st.released }
      else st

/-- The names of the released commits after these events, the newest first. -/
def Server.releases (s : Server) (events : List Event) : List Nat := (events.foldl s.step {}).released.map (·.commit)

def here : Server := {}
/-- A run that starts, is answered and is published, with nothing between. -/
def whole (n : Nat) (w : Work) : List Event := [.start n w, .rest n, .stop n, .publish n]

def begin : Work := ⟨first, 1, []⟩
/-- It adds the law and a function that keeps it. -/
def adds : Work := ⟨second, 1, [mend]⟩
/-- After it, and without either. -/
def drops (line : Nat) : Work := ⟨third, line, []⟩
/-- Beside it, and without either. -/
def beside (line : Nat) : Work := ⟨sibling, line, []⟩
/-- It has the function that breaks the law, with the law; and with one that asks for less. -/
def breaksIt : Work := ⟨⟨7, [1]⟩, 1, [wrong]⟩
def asksLess : Work := ⟨⟨8, [1]⟩, 1, [weak]⟩
def refutation : Record := ⟨⟨1, sampling⟩, .refuted 7⟩

/-- **The releases behind a commit are bases too.** Line 2 has a release that never had the law. A commit that was grown from line 1,
where the law is, takes it out and is released on line 2. Counted against the latest release of its line alone it loses nothing. -/
theorem from_another_line : let server : Server := { bases := fun all line _ => (latest all line).toList }
    let events := whole 1 begin ++ whole 2 (beside 2) ++ whole 3 adds ++ whole 4 (drops 2)
    server.releases events = [4, 2, 3, 1] ∧ here.releases events = [2, 3, 1] := by decide

/-- **The first release of a line has a base.** The commit has no release behind it. Without one it loses nothing. -/
theorem first_of_a_line : let server : Server := { bases := fun all line behind => (all.find? (·.line == line)).toList ++ nearest all behind }
    let fresh : Work := ⟨⟨9, []⟩, 2, []⟩
    let events := whole 1 adds ++ whole 2 fresh
    server.releases events = [9, 2] ∧ here.releases events = [2] := by decide

/-- **The latest release of the line is a base too.** Two commits grew from one release. The first adds the law and is released, and
then the other one, which never had it. Only the release behind it is asked, and the line loses the law. -/
theorem beside_a_release : let server : Server := { bases := fun all _ behind => nearest all behind }
    let events := whole 1 begin ++ whole 2 adds ++ whole 3 (beside 1)
    server.releases events = [3, 2, 1] ∧ here.releases events = [2, 1] := by decide

/-- **The bases are looked up again.** The same two commits, and the run of the second began before the first was released. -/
theorem bases_moved : let server : Server := { basesAgain := false }
    let events := whole 1 begin ++ [.start 3 (beside 1), .rest 3, .stop 3] ++ whole 2 adds ++ [.publish 3]
    server.releases events = [3, 2, 1] ∧ here.releases events = [2, 1] := by decide

/-- **An entry that was added since the run began is looked at.** While the run of a commit goes on, another run refutes the code that
both have. The commit has a law that asks for less. -/
theorem entry_added : let server : Server := { stops := fun _ _ _ _ => false }
    let events := whole 1 begin ++ [.start 2 asksLess, .rest 2, .stop 2, .start 3 breaksIt, .admit 3 refutation, .publish 2]
    server.releases events = [8, 1] ∧ here.releases events = [1] := by decide

/-- **And only one that the run would list or run again.** Meanwhile a run of another commit has no answer for a claim that
this candidate has as it was. If every entry that binds stops a publication, that failure stops a release that it says nothing about. -/
theorem entry_about_something_else : let server : Server := { stops := fun b _ t e => !settled b.acks t e }
    let events := whole 1 begin ++ [.start 2 adds, .rest 2, .stop 2, .start 3 (beside 1), .stop 3, .publish 2]
    server.releases events = [1] ∧ here.releases events = [2, 1] := by decide

/-- **The entry is made when the record is admitted.** A run has refuted the code and goes on. Another run begins after that, and is
published. If entries are made when a run stops, it knows nothing of it. -/
theorem entry_at_the_end : let server : Server := { atOnce := false }
    let events := whole 1 begin ++ [.start 3 breaksIt, .admit 3 refutation] ++ whole 2 asksLess
    server.releases events = [8, 1] ∧ here.releases events = [1] := by decide

/-- **The server ends every run.** A run dies with no answer about the new claim, and the next commit takes the claim out. If a
dead run leaves nothing, the count is 0. -/
theorem run_that_died : let server : Server := { ends := false }
    let events := whole 1 begin ++ [.start 2 adds, .stop 2] ++ whole 4 (drops 1)
    server.releases events = [4, 1] ∧ here.releases events = [1] := by decide

/-- **The check and the publication are one step.** A record is admitted between them. -/
theorem check_then_publish : let server : Server := { oneStep := false }
    let events (between : List Event) := whole 1 begin ++ [.check 1, .publish 1, .start 2 asksLess, .rest 2, .stop 2, .start 3 breaksIt,
      .check 2] ++ between ++ [.publish 2]
    server.releases (events [.admit 3 refutation]) = [8, 1] ∧ here.releases (events [.admit 3 refutation]) = [1] ∧
      here.releases (events []) = [8, 1] := by decide

/-- **Limit: a run that has said nothing yet.** A run of the broken code goes on, and has not reported the record that it will. The commit
with the same code and the law that asks for less is released before. When the record comes, it binds the next candidate. -/
theorem still_running :
    here.releases (whole 1 begin ++ [.start 3 breaksIt] ++ whole 2 asksLess ++ [.admit 3 refutation]) = [8, 1] ∧
      here.releases (whole 1 begin ++ [.start 3 breaksIt] ++ whole 2 asksLess ++ [.admit 3 refutation] ++
        whole 4 { asksLess with commit := ⟨10, [8, 1]⟩ }) = [8, 1] := by decide

/-- **Countermodel: the repository says where a change started.** Commit 1 has no law and commit 2 adds one; both are qualified on the
main line. The candidate has no law. Its author writes its history again, so that it seems to start from commit 1. Counted against that,
it loses nothing. With the last commit as the only base there is no number, and with the true history the number is 2: the promise and its tasks. -/
theorem history_rewritten : let none : Released := ⟨1, 1, [], (tree []).man⟩
    let law : Released := ⟨2, 1, [1], (tree [mend]).man⟩
    whereItStarted [law, none] [1] (tree []).man = some 0 ∧ againstMain [law, none] [1] (tree []).man = .none ∧
      againstMain [law, none] [2, 1] (tree []).man = some 2 := by decide

end Trace
end Spec3.Release
