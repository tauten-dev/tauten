import Spec3.P07Search
/-!
The Lean side of the comparison of behaviour (`behaviour.py`). It gives events to the machine of `P07Server`, and prints the worlds, the
events and what the machine made of each: the baselines, the releases, the phases, the ledger, the old inputs, and the report with its count.

The traces are those of `P07Search`, and some about what those do not reach. Then the search over the same small world, all of it
or a part, with the events that are refused.
-/
namespace Spec3.Server.Dump
open Spec3.Judge hiding Cov
open Spec3.Judge.Tiers Spec3.Ledger Spec3.Server Spec3.Server.Small
open Spec3.Ratchet (Man Promise AtLeast Key toolPin)

/-! ## Words -/
def words (l : List Nat) : String := ",".intercalate (l.map toString)
def cov : Judge.Cov → String | .all => "all" | .only s _ => words s.items
def evidence : Judge.Ev → String | .refuted w => s!"R:{w}" | .held k b a => s!"H:{cov k}:{b}:{words a.items}"
def minimum : Min → String | .waived => "W" | .structural => "S" | .need k b a => s!"N:{cov k}:{words b.items}:{words a.items}"
def promise (p : Promise) : String := s!"{p.meaning}/{p.domain}/{p.generator}/{minimum p.min}/{p.bounds.1}/{p.bounds.2.1}/{p.bounds.2.2}"
def task (k : Task) : String := s!"{k.issuer}.{k.draw}.{k.config}." ++ match k.purpose with | .evidence => "E" | .fresh => "F" | .replay w => s!"{w}"
def tier : Tier → String | .a => "TierA" | .b => "TierB" | .c => "TierC" | .d => "TierD"
def failure : Failure → String
  | .refuted w => s!"IsRefuted:{w}" | .unresolved w => s!"IsUnresolved:{w}" | .unanswered k => s!"IsUnanswered:{task k}" | .unmet => "IsUnmet"
def kind : Ratchet.Kind → String
  | .promise => "KPromise" | .tasks => "KTasks" | .shown => "KShown" | .relaxation => "KRelaxation" | .pin => "KFixed" | _ => "not copied"
def phase : Phase → String | .running => "Running" | .passed => "Passed" | .failed => "Failed" | .stopped => "Stopped"
def truth (b : Bool) : String := if b then "1" else "0"
def event : Event → String
  | .start c t => s!"Start {c} {tier t}"
  | .admit n f => s!"Admit {n} {f.record.job.claim} {task f.record.job.task} {evidence f.record.ev} {truth (f.key == 0)} {truth (f.nonce == n)}"
  | .complete n X => s!"Complete {n} {truth !X.isEmpty}"
  | .confirm n c x => s!"Confirm {n} {c} {x}" | .merge n => s!"Merge {n}" | .release n => s!"Release {n}"
  | .stop n => s!"Stop {n}" | .acknowledge n => s!"Acknowledge {n}"

/-! ## Worlds -/
def inputs : List Nat := [1, 2, 3, 7]
def showWorld (works : List Work) (w : World) (commits : List Nat) : List String :=
  let promises := (commits.flatMap fun n => (w.of n).stated).eraseDups
  [s!"tools {words w.tools.val}"] ++ commits.flatMap fun n =>
    let r := w.of n
    [s!"commit {n} {truth (w.says.val n == r.man)} {words (behindOf works n)}"] ++
    (((commits.flatMap fun m => (w.of m).man ++ (r.stated.map fun s => (⟨.shown, s.1⟩, Ratchet.Entry.fixed 0))).map (·.1)).eraseDups.filterMap fun k =>
      if w.comparable.val n 0 k then none else some s!"unread {n} {kind k.kind} {k.subject}") ++
    (r.stated.flatMap fun (c, p) => [s!"promise {n} {c} {promise p}", s!"early {n} {c} {minimum (r.min .c c)}"] ++
      ([Tier.a, .b, .c, .d].flatMap fun t => (r.asks t c).map fun k => s!"asks {n} {tier t} {c} {task k}") ++
      (r.code c).toList.map (s!"code {n} {c} {·}") ++ inputs.filterMap fun x => if r.fails c x then some s!"fails {n} {c} {x}" else none) ++
    ((promises.map (·.1)).eraseDups.flatMap fun c => inputs.filterMap fun x => if r.accepts c x then some s!"accepts {n} {c} {x}" else none) ++
    (r.rest.map fun (k, e) => match e with
      | .fixed h => s!"fixed {n} {kind k.kind} {k.subject} {h}" | .relaxation h => s!"relaxed {n} {kind k.kind} {k.subject} {h}" | _ => "not copied") ++
    promises.flatMap fun (c, p) => inputs.filterMap fun x =>
      if r.old ⟨0, ⟨c, p, .of [], none, .refuted x⟩⟩ == some true then some s!"old {n} {c} {promise p} {x}" else none

/-! ## What the machine made of an event -/
def target (st : State) : Event → Nat
  | .start .. => st.runs.length - 1 | .admit n _ | .confirm n .. | .complete n _ | .stop n | .merge n | .release n | .acknowledge n => n
def observe (rules : Rules) (w : World) (st : State) (e : Event) : List String :=
  let s := w.toSources
  let key := fun (x : Option Nat × Key) => s!"{(x.1.map toString).getD "Empty"},{kind x.2.kind},{x.2.subject}"
  let entry := fun (x : Ledger.Entry) => s!"{x.run},{x.what.claim},{failure x.what.failure}"
  let row (x : Row) := s!"{x.entry.run} {tier x.tier} {x.entry.what.claim} {failure x.entry.what.failure}"
  st.merged.map (s!"merged {·}") ++ st.baseline.toList.map (s!"baseline {·}") ++ st.tagged.map (s!"tagged {·}") ++
  (st.reads.map fun x => s!"read {x.commit} {";".intercalate (x.looser.map key)} {";".intercalate (x.listed.map entry)}") ++
  (st.runs.zipIdx.flatMap fun (g, n) => [s!"on {n} {g.commit}", s!"tier {n} {tier g.tier}", s!"phase {n} {phase g.phase}"] ++
    g.again.map (fun j => s!"again {n} {j.claim} {task j.task}") ++ (g.found.map fun f => s!"record {n} {f.record.job.claim} {task f.record.job.task} {evidence f.record.ev}") ++
    (g.confirmed.map fun (c, x) => s!"confirmed {n} {c} {x}") ++ if g.errors.isEmpty then [] else [s!"erred {n}"]) ++
  (ledger rules s st).map (s!"ledger {row ·}") ++
  match st.runs[target st e]? with
  | none => []
  | some g =>
    let r := unread st g.commit (report rules s st (target st e) g)
    (r.looser.map fun (b, k) => s!"looser {(b.map toString).getD "Empty"} {kind k.kind} {k.subject}") ++ r.listed.map (s!"listed {row ·}") ++
      [s!"count {r.count}"]

/-! ## Servers with one thing wrong -/
def bindsUnless (f : Sources → State → Nat → Ledger.Entry → Bool) : Sources → State → Nat → Ledger.Entry → Bool := fun s st c e => !f s st c e
/-- The greatest of these runs. The relational copy knows their numbers, and not the order of the merges. -/
def greatest (l : List Nat) : Option Nat := l.foldl (fun m n => some (max n (m.getD 0))) none
def servers (works : List Work) : List (String × Rules) := [
  ("", {}),
  ("stores=StoresNone", { stores := fun _ _ => [] }),
  ("stores=NotStopped", { stores := fun g rows => if g.phase == .stopped then [] else rows }),
  ("stores=NotRunning", { stores := fun g rows => if g.phase == .running then [] else rows }),
  ("stores=RefutedOnly", { stores := fun _ rows => rows.filter fun x => Failure.isRefuted x.entry.what.failure }),
  ("stores=StoppedRefutedOnly", { stores := fun g rows => if g.phase == .stopped then rows.filter fun x => Failure.isRefuted x.entry.what.failure else rows }),
  ("stores=LastTierOnly", { stores := fun _ rows => rows.filter (·.tier == .d) }),
  ("stores=RefutedHides", { stores := fun _ rows => if rows.any (fun x => Failure.isRefuted x.entry.what.failure) then rows.filter (fun x => Failure.isRefuted x.entry.what.failure) else rows }),
  ("stores=NotSatisfied", { stores := fun g rows => rows.filter fun x => !(g.found.any fun f => f.record.job.claim == x.entry.what.claim && meets f.record.ev x.asked) }),
  ("binds=UntilItPasses", { binds := bindsUnless fun _ st _ e => st.runs.any fun g => g.found.any fun f => f.record.job.claim == e.what.claim &&
      (match f.record.job.task.purpose, f.record.ev, e.what.failure with | .replay x, .held .., .refuted y => x == y | _, _, _ => false) }),
  ("binds=UntilAnyRead", { binds := bindsUnless fun _ st _ e => st.reads.any (·.listed.contains e) }),
  ("binds=AncestorsOnly", { binds := fun _ st c e => (st.runs[e.run]?).any fun g => g.commit == c || (behindOf works c).contains g.commit }),
  ("binds=NotBehindABase", { binds := fun s st c e => !settled (st.acks s) (s.of c).tree e && !((st.runs[e.run]?).any fun g =>
      (st.baseline.map st.commit).any fun b => (behindOf works b).contains g.commit) }),
  ("binds=EarlierOnly", { binds := fun _ st c e => e.run < st.runs.findIdx (·.commit == c) }),
  ("drops=MinimumLess", { drops := fun r x => match r.tree.promise x.entry.what.claim with
      | some p => !x.entry.what.promise.min.le p.min | none => true }),
  ("drops=PromiseLess", { drops := fun r x => match r.tree.promise x.entry.what.claim with
      | some p => !decide (AtLeast (.promise p) (.promise x.entry.what.promise)) | none => true }),
  ("drops=PartedOnly", { drops := fun r x => parted r.tree x.entry }),
  ("drops=Always", { drops := fun _ _ => true }),
  ("counts=LastBehind", { base := fun st c => greatest (st.merged.filter fun m => (behindOf works c).contains (st.commit m)) }),
  ("counts=LastGreen", { base := lastGreen }),
  ("counts=LastReleased", { base := fun st _ => greatest st.tagged }),
  ("byName=", { compares := fun _ => Ratchet.countedWith Ratchet.mark }),
  ("hears=Phase", { hears := fun _ => true }),
  ("accepts_=Phase", { accepts := fun _ => true }),
  ("hears=Phase accepts_=Phase", { hears := fun _ => true, accepts := fun _ => true }),
  ("agree=", { agree := false }),
  ("replayed_=", { replayed := false }),
  ("onlyOnce=", { once := false }),
  ("lastTier=", { lastTier := false }),
  ("wasBaseline=", { wasBaseline := false })]

/-! ## Traces: the worlds and acts of `P07Search`, and the servers that each is given to -/
structure Trace where
  name : String
  works : List Work
  acts : List Act
  servers : List String := []
  change : World → World := id

/-- Another reading of one commit. -/
def reread (commit : Nat) (f : Reading → Reading) (w : World) : World :=
  let read n := if n == commit then f (w.of n) else w.of n
  { w with read := ⟨read⟩, says := ⟨fun n => (read n).man⟩ }

def shows (n : Nat) (cover : List Nat) (h : cover ≠ [] := by simp) : Act :=
  .ev (.admit n ⟨⟨⟨1, sampling⟩, .held (covers cover h) Base.sampler (.of [])⟩, 0, n⟩)
def begins (c : Nat) (t : Tier := .d) : Act := .ev (.start c t)
def finishes (n : Nat) (X : List Err := []) : Act := .ev (.complete n X)
def relaxed (k : Nat) : Man := [(⟨.relaxation, 1⟩, .relaxation k)]
def late : Point := { mend with late := [300] }
def two : Point := { mend with engines := [100, 101] }

/-- Commits 2 and 3 owe claim 1 at one input. -/
def asksOne (w : World) : World :=
  [2, 3].foldl (fun w c => reread c (fun r => { r with stated := [(1, { law 12 with min := need (covers [1]) }), (0, budget)], early := fun t c => if t == .c && c == 1 then need (covers [1]) else .structural }) w) w

def traces : List Trace := [
  ⟨"red_again", [commit 2 [1] [wrong]], red 1 2 ++ [.whole 2], ["stores=StoresNone"], id⟩,
  ⟨"refuted_law_removed", [commit 2 [1] [wrong], commit 3 [2, 1] []], red 1 2 ++ [.whole 3], ["stores=StoresNone", "binds=AncestorsOnly"], id⟩,
  ⟨"sibling_settles", [commit 2 [1] [wrong], commit 3 [1] [mend], commit 4 [3, 2, 1] [wrong]], red 1 2 ++ [.whole 3, .whole 4], ["binds=UntilItPasses"], id⟩,
  ⟨"read_on_other_code", [commit 2 [1] [wrong], commit 3 [1] [], commit 4 [3, 2, 1] [weak]], red 1 2 ++ [.read 3, .whole 4], ["binds=UntilAnyRead"], id⟩,
  ⟨"read_on_this_code", [commit 2 [1] [wrong], commit 3 [2, 1] [weak], commit 4 [3, 2, 1] [weak]], red 1 2 ++ [.read 3, .whole 4], [], id⟩,
  ⟨"amended", [commit 2 [1] [wrong], commit 3 [1] []], red 1 2 ++ [.whole 3], ["binds=AncestorsOnly"], id⟩,
  ⟨"behind_the_base", [commit 2 [1] [wrong], commit 3 [2, 1] [], commit 4 [3, 2, 1] [weak]], red 1 2 ++ [.read 3, .whole 4], ["binds=NotBehindABase"], id⟩,
  ⟨"behind_the_base_mended", [commit 2 [1] [wrong], commit 3 [2, 1] [mend], commit 4 [3, 2, 1] [wrong]], red 1 2 ++ [.read 3, .whole 4], ["binds=NotBehindABase"], id⟩,
  ⟨"stopped", [commit 2 [1] [wrong], commit 3 [2, 1] []], draws 1 2 ++ [.ev (.stop 1), .whole 3], ["stores=NotStopped"], id⟩,
  ⟨"promise_changed", [commit 2 [1] [wrong], commit 3 [2, 1] [weak]], red 1 2 ++ [.whole 3], ["drops=MinimumLess"], id⟩,
  ⟨"unmet_removed", [commit 2 [1] [mend], commit 3 [2, 1] []], [begins 2, .ev (.stop 1), .whole 3], ["stores=RefutedOnly", "stores=StoppedRefutedOnly"], id⟩,
  ⟨"task_removed", [commit 2 [1] [two], commit 3 [2, 1] [mend]], [begins 2, shows 1 [1, 2], .ev (.stop 1), .whole 3], ["drops=PromiseLess", "stores=NotSatisfied"], id⟩,
  ⟨"task_kept", [commit 2 [1] [two], commit 3 [2, 1] [two]], [begins 2, shows 1 [1, 2], .ev (.stop 1), .whole 3], [], id⟩,
  ⟨"witness_by_its_text", [{ commit 2 [1] [wrong] with reads := fun _ => 1 }, commit 3 [2, 1] [wrong]], red 1 2 ++ [.whole 3, .read 3], [], id⟩,
  ⟨"silent_beside_refuted", [commit 2 [1] [{ wrong with engines := [100, 101] }], commit 3 [2, 1] [mend]], draws 1 2 ++ [.ev (.stop 1), .whole 3], ["stores=RefutedHides"], id⟩,
  ⟨"missed_at_an_earlier_tier", [commit 2 [1] [late], commit 3 [2, 1] []], [begins 2, shows 1 [1], .rest 1, finishes 1, .whole 3], ["stores=LastTierOnly"], id⟩,
  ⟨"asked_for_less", [commit 2 [1] [late], commit 3 [2, 1] [{ late with early := some (need (covers [1])) }]],
    [begins 2, shows 1 [1], .rest 1, finishes 1, begins 3, shows 2 [1], .rest 2, finishes 2, .ev (.merge 2), .ev (.release 2)], ["drops=PartedOnly"], id⟩,
  ⟨"mended", [commit 2 [1] [wrong], commit 3 [2, 1] [mend]], red 1 2 ++ [.whole 3], [], id⟩,
  ⟨"mended_and_weaker", [commit 2 [1] [wrong], commit 3 [2, 1] [{ weak with code := 200 }]], red 1 2 ++ [.whole 3], [], id⟩,
  ⟨"price", [commit 2 [1] [wrong], commit 4 [1] []], red 1 2 ++ [.whole 4, .read 4], [], id⟩,
  ⟨"renamed", [commit 2 [1] [wrong], commit 3 [2, 1] [mend, { weak with claim := 3 }]], red 1 2 ++ [.whole 3], [], id⟩,
  ⟨"never_run", [commit 2 [1] [wrong], commit 3 [2, 1] []], [.whole 3], [], id⟩,
  ⟨"met_and_dropped", [commit 2 [1] [mend, { claim := 2, law := 20, code := 300 }], commit 3 [2, 1] [{ claim := 2, law := 20, code := 300 }]],
    [begins 2, shows 1 [1, 2], .ev (.stop 1), .whole 3], [], id⟩,
  ⟨"beside_a_release", [commit 2 [1] [mend], commit 3 [1] []], [.whole 2, .whole 3], ["counts=LastBehind"], id⟩,
  ⟨"rebuilt_release", [commit 2 [1] [mend], commit 3 [1] [], commit 4 [] []], [.whole 3, .whole 2, .whole 3, .whole 4], ["counts=LastGreen", "onlyOnce="], id⟩,
  ⟨"first_of_all", [{ first with rest := relaxed 1 }], [.read 1], [], id⟩,
  ⟨"older_released_late", [commit 2 [1] [mend], commit 3 [2, 1] [], commit 4 [3, 2, 1] []], [.whole 3, .whole 2, .whole 4, .read 4], [], id⟩,
  ⟨"joins_again", [commit 2 [1] [], commit 3 [2, 1] [], commit 4 [2, 1] [mend], commit 5 [3, 2, 1] []], [.whole 2, .whole 3, .whole 4, .whole 5], ["counts=LastBehind"], id⟩,
  ⟨"bases_moved", [commit 2 [1] [mend], commit 3 [1] []], [begins 3, finishes 1, .whole 2, .ev (.merge 1), .ev (.release 1)], [], id⟩,
  ⟨"green_moves_nothing", [commit 2 [1] [mend], commit 3 [2, 1] []], [.whole 2, begins 3 .c, finishes 2, begins 3 .c, finishes 3, .ev (.merge 3)], ["counts=LastGreen"], id⟩,
  ⟨"merged_since_the_release", [commit 2 [1] [mend], commit 3 [2, 1] []], [begins 2 .c, .rest 1, finishes 1, .ev (.release 1), .ev (.merge 1), .ev (.release 1), .whole 3, .read 3],
    ["counts=LastReleased", "lastTier="], id⟩,
  ⟨"released_later", [commit 2 [1] [mend], commit 3 [2, 1] [mend]], [begins 2, .rest 1, finishes 1, .ev (.release 1), .ev (.merge 1), .ev (.merge 1), .ev (.release 1), .ev (.release 1),
    begins 2, .rest 2, finishes 2, .ev (.release 2), begins 3, .rest 3, finishes 3, .ev (.merge 3), .ev (.merge 1), .ev (.merge 2)], ["wasBaseline=", "onlyOnce="], id⟩,
  ⟨"not_compared", [{ commit 2 [1] [mend] with rest := relaxed 1 ++ [(⟨.pin, 5⟩, .fixed 1)] }, { commit 3 [2, 1] [mend] with rest := relaxed 1 ++ [(⟨.pin, 5⟩, .fixed 1)], compares := fun _ => false },
      { commit 4 [2, 1] [] with compares := fun k => k.kind != .pin }], [.read 2, .whole 3, .read 3, .whole 4, .read 4], ["byName="], id⟩,
  ⟨"stopped_before_the_replay", [commit 2 [1] [wrong], commit 3 [2, 1] [mend]], [begins 2, .ev (.confirm 1 1 7), .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, 1⟩), .ev (.confirm 1 1 3), .ev (.confirm 9 1 7),
    .ev (.stop 1), .ev (.confirm 1 1 7), .whole 3, .read 3], ["hears=Phase"], id⟩,
  ⟨"entry_added", [commit 2 [1] [weak], commit 3 [1] [wrong]], [begins 2, .rest 1, finishes 1] ++ draws 2 3 ++ [.ev (.merge 1), .ev (.release 1)], ["binds=EarlierOnly"], id⟩,
  ⟨"entry_about_something_else", [commit 2 [1] [mend], commit 3 [1] [mend]], [begins 2, .rest 1, finishes 1, begins 3, .ev (.stop 2), .ev (.merge 1), .ev (.release 1)], ["drops=Always"], id⟩,
  ⟨"entry_at_the_end", [commit 2 [1] [weak], commit 3 [1] [wrong]], draws 1 3 ++ [.whole 2], ["stores=NotRunning"], id⟩,
  ⟨"dead", [commit 2 [1] [mend]], [begins 2, .ev (.stop 1), .rest 1, finishes 1, .ev (.merge 1), .ev (.release 1)], ["hears=Phase accepts_=Phase", "hears=Phase", "accepts_=Phase"], id⟩,
  ⟨"published_early", [commit 2 [1] [mend]], [begins 2, .ev (.merge 1), .ev (.release 1)], ["accepts_=Phase"], id⟩,
  ⟨"twice", [commit 2 [1] [mend]], [.whole 2, .whole 2, .ev (.merge 1), .ev (.release 1)], ["onlyOnce="], id⟩,
  ⟨"admitted_after_the_end", [commit 2 [1] [mend], commit 3 [2, 1] []], [begins 2, finishes 1, shows 1 [1, 2], .whole 3], ["hears=Phase"], id⟩,
  ⟨"still_running", [commit 2 [1] [weak], commit 3 [1] [wrong], commit 4 [2, 1] [weak]],
    [begins 3, .whole 2, .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, 1⟩), .whole 4], [], id⟩,
  -- what these do not reach
  ⟨"tier_c", [commit 2 [1] [wrong], commit 3 [2, 1] [late], commit 4 [3, 2, 1] []], [begins 2 .c, .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, 1⟩), .ev (.stop 1),
    begins 3 .c, .rest 2, finishes 2, .ev (.merge 2), .ev (.release 2), .ev (.acknowledge 2), .whole 4, begins 1 .c, finishes 4], [], id⟩,
  ⟨"tier_b", [commit 2 [1] [wrong]], [begins 2 .b, .whole 2], [], id⟩,
  ⟨"not_admitted", [commit 2 [1] [mend]], [begins 2, .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .held (covers [1, 2]) Base.sampler (.of [])⟩, 5, 1⟩),
    .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .held (covers [1, 2]) Base.sampler (.of [])⟩, 0, 0⟩), .ev (.admit 1 ⟨⟨⟨1, sampling⟩, .held (covers [1, 2]) Base.verifier (.of [])⟩, 0, 1⟩),
    .ev (.admit 1 ⟨⟨⟨1, sampling 101⟩, .held (covers [1, 2]) Base.sampler (.of [])⟩, 0, 1⟩), .ev (.admit 7 ⟨⟨⟨1, sampling⟩, .refuted 7⟩, 0, 7⟩), finishes 1], [], id⟩,
  ⟨"from_the_cache", [commit 2 [1] [wrong], commit 3 [2, 1] [mend]], red 1 2 ++ [begins 3 .c, .ev (.admit 2 ⟨⟨⟨1, sampling⟩, .held (covers [1, 2]) Base.sampler (.of [])⟩, 0, 0⟩),
    .ev (.admit 2 ⟨⟨Ledger.again 9 0 1 7, .held (covers [7]) Base.sampler (.of [])⟩, 0, 0⟩), .ev (.admit 2 ⟨⟨Ledger.again 9 0 1 7, .held (covers [7]) Base.sampler (.of [])⟩, 0, 2⟩), finishes 2], [], id⟩,
  ⟨"two_answers", [commit 2 [1] [mend], commit 3 [2, 1] []], [begins 2, shows 1 [1, 2], shows 1 [1], finishes 1, .whole 3], [], id⟩,
  ⟨"with_an_error", [commit 2 [1] [mend]], [begins 2, .rest 1, finishes 1 [1], .ev (.merge 1), .ev (.release 1), .ev (.acknowledge 1)], [], id⟩,
  ⟨"two_witnesses", [commit 2 [1] [{ wrong with engines := [100, 101] }], commit 3 [2, 1] [weak]], draws 1 2 ++ [.ev (.admit 1 ⟨⟨⟨1, sampling 101⟩, .refuted 3⟩, 0, 1⟩),
    finishes 1, .whole 3, .read 3], [], id⟩,
  ⟨"said_twice", [commit 2 [1] [wrong], commit 3 [2, 1] [weak]], red 1 2 ++ red 2 2 ++ [.whole 3], [], id⟩,
  ⟨"input_not_accepted", [commit 2 [1] [wrong], commit 3 [2, 1] [wrong]], red 1 2 ++ [.whole 3, .read 3], [], reread 3 fun r => { r with accepts := fun _ w => w != 7 }⟩,
  ⟨"not_released_tool", [{ commit 2 [1] [mend] with pin := 7 }, { commit 3 [1] [mend] with pin := 2 }], [.whole 2, .whole 3, .read 3], [], id⟩,
  ⟨"tools_disagree", [commit 2 [1] [mend]], [.whole 2, .read 2], ["agree="], fun w => { w with says := ⟨fun n => if n == 2 then [] else w.says.val n⟩ }⟩,
  ⟨"relaxations", [{ commit 2 [1] [] with rest := relaxed 1 }, { commit 3 [2, 1] [] with rest := relaxed 2 }, commit 4 [3, 2, 1] []], [.whole 2, .read 2, .whole 3, .read 3, .whole 4], [], id⟩,
  ⟨"waived", [commit 2 [1] [wrong], commit 3 [2, 1] [wrong], commit 4 [3, 2, 1] [wrong]], [.whole 3, .read 3] ++ red 3 2 ++ [.whole 3, .whole 4, .read 4], [],
    reread 3 fun r => { r with stated := [(1, { law 10 with min := .waived }), (0, budget)], early := fun _ c => if c == 1 then .waived else .structural }⟩,
  ⟨"nothing_asked", [commit 2 [1] []], [.whole 2], [], reread 2 fun r => { r with stated := [(0, { budget with min := .waived })], early := fun _ _ => .waived }⟩,
  ⟨"met_at_tier_c_alone", [commit 2 [1] [{ late with early := some (need (covers [1])) }], commit 3 [2, 1] []], [begins 2, shows 1 [1],
    .ev (.admit 1 ⟨⟨⟨1, sampling 300⟩, .held (covers [1]) Base.sampler (.of [])⟩, 0, 1⟩), finishes 1, .whole 3], [], id⟩,
  ⟨"task_moved", [commit 2 [1] [two], commit 3 [2, 1] [{ mend with late := [101] }]], [begins 2, shows 1 [1, 2], .ev (.stop 1), .whole 3], [], id⟩,
  ⟨"task_moved_after", [commit 2 [1] [two], commit 3 [2, 1] [{ mend with late := [101] }]], [.whole 2, .whole 3], [], id⟩,
  ⟨"stronger_run_not_released", [commit 2 [1] [weak], commit 3 [2, 1] [weak]], [begins 2, shows 1 [1, 2], .ev (.stop 1), begins 2, shows 2 [1], finishes 2, .ev (.merge 2), .ev (.release 2),
    begins 3, shows 3 [1], finishes 3, .ev (.merge 3), .ev (.release 3)], [], asksOne⟩,
  ⟨"silent_on_two_codes", [commit 2 [1] [mend], commit 3 [2, 1] [{ mend with code := 201 }], commit 4 [3, 2, 1] []], [begins 2, .ev (.stop 1), begins 3, .ev (.stop 2), .whole 4], [], id⟩,
  ⟨"silent_under_two_laws", [commit 2 [1] [mend], commit 3 [2, 1] [{ weak with code := 200 }], commit 4 [3, 2, 1] []], [begins 2, .ev (.stop 1), begins 3, .ev (.stop 2), .whole 4], [], id⟩,
  ⟨"bases_moved_nothing_lost", [commit 2 [1] [mend], commit 3 [1] [mend]], [begins 3, .rest 1, finishes 1, .whole 2, .ev (.merge 1), .ev (.release 1)], [], id⟩,
  ⟨"read_for_another_commit", [commit 2 [1] [mend], commit 3 [2, 1] [], commit 4 [2, 1] []], [.whole 2, begins 3, .rest 2, finishes 2, .ev (.acknowledge 2), begins 4, .rest 3, finishes 3,
    .ev (.merge 3)], [], id⟩,
  ⟨"merged_out_of_order", [commit 2 [1] [mend, { mend with claim := 2 }], commit 3 [1] [mend], commit 4 [2, 1] [mend]], [begins 2, .rest 1, finishes 1, begins 3, .rest 2, finishes 2,
    .ev (.merge 2), .ev (.merge 1), begins 4, .rest 3, finishes 3, .ev (.merge 3)], [], id⟩,
  ⟨"new_not_compared", [commit 2 [1] [mend], { commit 3 [2, 1] [mend] with rest := [(⟨.pin, 5⟩, .fixed 1)], compares := fun _ => false }], [.whole 2, .whole 3], [], id⟩,
  ⟨"witness_added", [commit 2 [1] [mend], commit 3 [1] [wrong]], [begins 2, .rest 1, finishes 1] ++ draws 2 3 ++ [.ev (.merge 1), .ev (.release 1)], ["replayed_="], id⟩,
  ⟨"shown_less", [commit 2 [1] [{ weak with early := some (need (covers [1])) }], commit 3 [2, 1] [weak]], [begins 2, shows 1 [1, 2], finishes 1, .ev (.merge 1), .ev (.release 1), begins 3, shows 2 [1, 2],
    .ev (.acknowledge 2), finishes 2, .ev (.merge 2), .ev (.release 2)], [], reread 2 fun r => { r with stated := [(1, { law 12 with min := need (covers [1]) }), (0, budget)] }⟩,
  ⟨"shown_less_twice", [commit 2 [1] [weak], commit 3 [2, 1] [weak]], [.whole 2, begins 3, shows 2 [1], finishes 2, .ev (.merge 2), .ev (.release 2), .ev (.acknowledge 2), .ev (.merge 2), .ev (.release 2)], [],
    asksOne⟩]

/-! ## The dump -/
instance : Inhabited State := ⟨{}⟩
def Trace.all (t : Trace) : List Work := if t.works.any (·.name == 1) then t.works else first :: t.works
def worldOf (t : Trace) : World := t.change (world t.all)
/-- The events of an act in a state. -/
def eventsOf (rules : Rules) (w : World) (st : State) : Act → List Event
  | .ev e => [e]
  | .rest n => honest w st n
  | .whole c => let n := st.runs.length; .start c .d :: honest w (step rules w st (.start c .d)) n ++ [.complete n [], .merge n, .release n]
  | .read c => let n := st.runs.length; .start c .d :: honest w (step rules w st (.start c .d)) n ++ [.complete n [], .acknowledge n, .merge n, .release n]

def showTrace (t : Trace) (server : String) : List String := Id.run do
  let some (_, rules) := (servers t.all).find? (·.1 == server) | return [s!"no server {server}"]
  let w := worldOf t
  let commits := (1 :: t.works.map (·.name)).eraseDups
  let mut out := [s!"tree {t.name} {server}"] ++ showWorld t.all w commits ++ ["state 0 -"]
  let mut st : State := {}
  let mut n := 0
  for a in (if t.works.any (·.name == 1) then t.acts else .whole 1 :: t.acts) do
    for e in eventsOf rules w st a do
      st := step rules w st e
      out := out ++ [s!"state {n + 1} {n}", s!"event {event e}"] ++ observe rules w st e
      n := n + 1
  return out

/-- A part of the search: of all the steps that it tries, with those that change nothing, each `stride`th, and the steps before it. -/
def showSearch (name : String) (works : List Work) (tiers : List Tier) (commits : List Nat) (most depth stride : Nat) : IO Unit := do
  let w := world works
  let mut nodes : Array (Option Nat × Option Event × State) := #[(none, none, {})]
  for e in eventsOf {} w {} (.whole 1) do
    nodes := nodes.push (some (nodes.size - 1), some e, step {} w nodes.back!.2.2 e)
  let mut seen : Std.HashMap UInt64 (List State) := {}
  let mut level := [nodes.size - 1]
  let first := nodes.size
  for _ in [0:depth] do
    let mut next := []
    for i in level do
      let st := nodes[i]!.2.2
      for e in moves w tiers commits most st do
        let st' := step {} w st e
        nodes := nodes.push (some i, some e, st')
        if st' == st then continue
        let k := seenKey st'
        let same := seen.getD k []
        if same.contains st' then continue
        seen := seen.insert k (st' :: same)
        next := (nodes.size - 1) :: next
    level := next
  let mut kept := Array.replicate nodes.size false
  for i in [0:nodes.size] do
    if i < first || i % stride == 0 then
      let mut at_ := some i
      while at_.any (!kept[·]!) do
        kept := kept.set! at_.get! true
        at_ := nodes[at_.get!]!.1
  (s!"tree {name}" :: showWorld works w (1 :: commits)).forM IO.println
  for i in [0:nodes.size] do
    if kept[i]! then
      let (p, e, st) := nodes[i]!
      IO.println s!"state {i} {(p.map toString).getD "-"}"
      if let some e := e then (s!"event {event e}" :: observe {} w st e).forM IO.println
  IO.println s!"steps {nodes.size}"

end Spec3.Server.Dump
open Spec3.Server.Dump Spec3.Server.Small
/-- `lean --run Behaviour.lean N`: all traces, and of the search with two runs beside the first release each `N`th step, or none for 0. -/
def main (args : List String) : IO Unit := do
  for t in traces do for server in "" :: t.servers do (showTrace t server).forM IO.println
  let stride := (args.head?.bind (·.toNat?)).getD 0
  if stride > 0 then showSearch "search" triedWorks [.d] [2, 3, 4, 5] 3 7 stride
