import Spec3.P07Oracle
import Spec3.P07Search
/-!
Five histories on the server as it stands. In each a number, or the ledger, hides something: `hides` and `unheard` are not empty.
-/
namespace Spec3.Server.Small
open Spec3.Judge hiding Cov
open Spec3.Judge.Tiers Spec3.Ledger Spec3.Server
open Spec3.Ratchet (Key countedWith mark counted)
def shownOf (w : World) (st : State) (n : Nat) : Oracle.Shown := match st.runs[n]? with
  | some g => ((report {} w.toSources st n g (basesNow {} w.toSources st g.commit)).looser ++ st.reads.flatMap (·.looser)).map fun (b, k) => (b, some k)
  | none => []
def manOfRun (w : World) (st : State) (n : Nat) := (st.runs[n]?.map (·.man w.toSources n)).getD []
/-- the keys of each release whose loss the number of run `n` hides -/
def hides (w : World) (st : State) (n : Nat) (shown : Oracle.Shown) : List (Nat × Key) :=
  st.released.flatMap fun r => (Oracle.hidden (st.manOf w.toSources) (manOfRun w st n) shown r).map (r, ·)
def mainShown (w : World) (st : State) (n : Nat) : Oracle.Shown := match st.main.bind (st.runs[·]?), st.runs[n]? with
  | some last, some g => (countedWith mark (last.man w.toSources (st.main.getD 0)) (g.man w.toSources n)).map fun k => (some last.commit, some k)
  | _, _ => []

-- (a)
def wA := world [first, commit 2 [1] [], commit 3 [2, 1] [] 2, commit 4 [2, 1] [mend], commit 5 [3, 2, 1] [] 2]
def sA := script {} wA [.whole 1, .whole 2, .whole 3, .whole 4, .whole 5]
theorem second_join : bases wA.git.val [1, 2, 3, 4] 5 = [3] ∧ sA.released = [1, 2, 3, 4, 5] ∧ sA.reads = [] := by decide +kernel
#guard !(hides wA sA 4 (shownOf wA { sA with runs := sA.runs.take 4 ++ (sA.runs.drop 4).map ({ · with phase := .passed }) } 4)).isEmpty
-- (b)
def wB := world [first, commit 2 [1] [] 3, commit 3 [1] [mend], commit 4 [3, 1] [mend] 2, commit 5 [3, 1] [] 3]
def sB := script {} wB [.whole 1, .whole 2, .whole 4, .whole 5]
theorem from_an_unreleased_parent : bases wB.git.val [1, 2, 4] 5 = [1, 2] ∧ sB.released = [1, 2, 4, 5] ∧ sB.reads = [] := by decide +kernel
#guard !(hides wB sB 3 (shownOf wB { sB with runs := sB.runs.take 3 ++ (sB.runs.drop 3).map ({ · with phase := .passed }) } 3)).isEmpty
-- (c), (d)
def wC := world [first, commit 2 [1] [mend], commit 3 [2, 1] [], commit 4 [3, 2, 1] []]
theorem main_moved (t : Tier) (h : t = .c ∨ t = .d) : let st := script {} wC [.whole 1, .whole 2, .ev (.start 3 t), .rest 2, .ev (.complete 2 []), .ev (.start 4 t)]
    st.main = some 2 ∧ st.released = [1, 2] ∧ st.reads = [] ∧ (st.runs[3]?.bind (againstMain wC.toSources st 3)) = some 0 := by
  rcases h with rfl | rfl <;> decide +kernel
#guard let st := script {} wC [.whole 1, .whole 2, .ev (.start 3 .c), .rest 2, .ev (.complete 2 []), .ev (.start 4 .c)]; !(hides wC st 3 (mainShown wC st 3)).isEmpty
#guard let st := script {} wC [.whole 1, .whole 2, .ev (.start 3 .d), .rest 2, .ev (.complete 2 []), .ev (.start 4 .d)]; !(hides wC st 3 (mainShown wC st 3)).isEmpty
-- (e)
def wE := world [first, commit 2 [1] [wrong], commit 3 [2, 1] [mend]]
def sE := script {} wE ([.whole 1] ++ draws 1 2 ++ [.ev (.stop 1), .whole 3])
theorem stopped_before_replay : sE.released = [1, 3] ∧ sE.reads = [] ∧ (ledger {} wE.toSources sE).all (fun x => match x.entry.what.failure with | .unresolved _ => false | _ => true) = true := by decide +kernel
/-- counterexamples that a run has and that nobody ran again, and that the owner has not read -/
def unheard (st : State) : List (Nat × Nat × Nat) := st.runs.zipIdx.flatMap fun (g, n) => g.found.filterMap fun f => match f.record.ev with
  | .refuted y => if st.reads.any (·.listed.any fun e => e.run == n && e.what.claim == f.record.job.claim) then none else some (n, f.record.job.claim, y)
  | _ => none
#guard unheard sE == [(1, 1, 7)]
end Spec3.Server.Small
