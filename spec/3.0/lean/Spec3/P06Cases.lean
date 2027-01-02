import Spec3.P06Wrong
import Shape
/-!
# Page 6: cases in which the hypotheses of its theorems hold, and what its definitions reject

`case% t covering E` is the statement that there is a case for `t` with `E`, and one in which its conclusion fails.
-/
namespace Spec3.Judge
namespace Case

/-- The inputs 1, then 1 and 2, then 1 to 3. -/
def k1 : Cov := .of [1] (by simp)
def k2 : Cov := .of [1, 2] (by simp)
def k3 : Cov := .of [1, 2, 3] (by simp)
/-- A sampler showed it on these. -/
def saw (k : Cov) : Ev := .held k Base.sampler (.of [])
/-- It is owed on these, from any engine. -/
def need (k : Cov) : Min := .need k Strength.sampled.admits (.of [])
/-- The jobs of a sampler and of a verifier about claim 0. -/
def job : Job := ⟨0, ⟨100, 0, 0, .evidence⟩⟩
def second : Job := ⟨0, ⟨200, 0, 0, .evidence⟩⟩
def shown (k : Cov) : Record := ⟨job, saw k⟩
def failed : Record := ⟨job, .refuted 7⟩
/-- Claim 0 is owed on one input. Claim 1 is a budget. -/
def obs : List Ob := [(0, need k1), (1, .structural)]
theorem obs_green : judge obs [job] [shown k1] [] = .green := by decide
def tasks (_ : Claim) (_ : Min) : List Task := [job.task]
/-- One run with this job, in which the sampler may show two inputs. -/
def run : Run := ⟨9, false, [job], fun _ => 0, fun _ => ⟨k2, Base.sampler, .of []⟩⟩
/-- The same with a job that the ledger asks for. -/
def rerun : Job := ⟨0, ⟨100, 0, 0, .replay 7⟩⟩
end Case
open Case

instance (k : Cov) (x : Nat) : Decidable (k.Has x) := by unfold Cov.Has; split <;> infer_instance

/-! ## Coverage, evidence and minimums -/

theorem covLe_iff.case : case% covLe_iff covering a ≠ b ∧ b.Has 2 := ⟨⟨k1, k2, 1, by decide, by decide, by decide⟩, k1, k2, 3, by decide⟩
theorem covLe_trans.case : case% covLe_trans covering a ≠ b ∧ b ≠ c :=
  ⟨⟨k1, k2, k3, by decide, by decide, by decide⟩, k2, k1, k1, by decide⟩
/-- One set written in two orders. -/
theorem covLe_antisymm.case : case% covLe_antisymm covering ∃ x, a.Has x ∧ ¬ a.Has 0 :=
  ⟨⟨k2, .of [2, 1] (by simp), by decide, by decide, 1, by decide, by decide⟩, k1, k2, by decide⟩
/-- The property of being below 3, on two inputs, of which the smaller coverage has one. -/
theorem covLe_sound.case : case% covLe_sound covering a ≠ b ∧ ¬ φ 3 :=
  ⟨⟨k1, k2, by decide, fun x => x < 3, fun x h => by
      have : x ∈ [1, 2] := h
      simp at this; omega, 1, by decide, ⟨1, by decide, trivial⟩, by decide, by decide⟩,
    k1, k2, fun _ => False, 1, id⟩
theorem sampled_more.case : case% sampled_more covering sampled draw n ≠ sampled draw n' :=
  ⟨⟨id, 0, 1, by decide, by decide⟩, id, 1, 0, by decide⟩
/-- One representative of each size. -/
theorem explored_more.case : case% explored_more covering explored size parts shape b D ≠ explored size parts shape b' D' := by
  refine ⟨⟨id, fun _ => [1], [1, 2], 1, 2, .of [1], .of [1], ?_, ?_, by decide, by decide, ?_⟩, id, fun _ => [1], [1, 2], 2, 1, .of [1], .of [1], ?_, ?_, ?_⟩ <;> decide
theorem evLe_held_iff.case : case% evLe_held_iff covering k ≠ k' :=
  ⟨⟨k1, k2, Base.sampler, Base.sampler, .of [], .of [], 1, by decide, by decide⟩, k1, k2, Base.sampler, Base.sampler, .of [], .of [], 3, by decide⟩
/-- Two inputs are shown, and one of them is owed. -/
theorem meets_iff.case : case% meets_iff covering k.Has 2 ∧ ¬ km.Has 2 := by
  let am := Strength.sampled.admits
  have h : saw k2 = .held k2 Base.sampler (.of []) ∧ need k1 = .need k1 am (.of []) ∧ (∀ x, k1.Has x → k2.Has x) ∧ Base.sampler ∈ am ∧ FSet.of [] ⊆ FSet.of [] :=
    ⟨rfl, rfl, covLe_iff.1 (by decide), by decide, fun _ h => h⟩
  exact ⟨⟨saw k2, need k1, k2, ⟨_, _, _, _, _, h⟩, _, ⟨_, _, _, _, h⟩, _, ⟨_, _, _, h⟩, k1, ⟨_, _, h⟩, _, ⟨_, h⟩, _, h, 1, by decide, by decide, by decide⟩,
    saw k1, need k1, k1, Base.sampler, .of [], k1, .of [], .of [], 3, by decide⟩
theorem evLe_trans.case : case% evLe_trans covering a ≠ b ∧ b ≠ c :=
  ⟨⟨saw k1, saw k2, saw k3, by decide, by decide, by decide⟩, saw k2, saw k1, saw k1, by decide⟩
theorem evLe_antisymm.case : case% evLe_antisymm covering meets a (need k2) = true :=
  ⟨⟨saw k2, saw (.of [2, 1] (by simp)), by decide, by decide, by decide⟩, saw k1, saw k2, by decide⟩
theorem minLe_need_iff.case : case% minLe_need_iff covering k ≠ k' :=
  ⟨⟨k1, k2, .of [], .of [], .of [], .of [], 1, by decide, by decide⟩, k1, k2, .of [], .of [], .of [], .of [], 3, by decide⟩
theorem minLe_trans.case : case% minLe_trans covering a ≠ b ∧ b ≠ c :=
  ⟨⟨need k1, need k2, need k3, by decide, by decide, by decide⟩, need k2, need k1, need k1, by decide⟩
theorem minLe_antisymm.case : case% minLe_antisymm covering meets (saw k2) a = true ∧ meets (saw k1) a = false :=
  ⟨⟨need k2, need (.of [2, 1] (by simp)), by decide, by decide, by decide⟩, need k1, need k2, by decide⟩
/-- The later sample has one input more than the earlier one, which was enough. -/
theorem meets_mono.case : case% meets_mono covering e ≠ e' :=
  ⟨⟨saw k1, saw k2, need k1, by decide, by decide, by decide⟩, saw k1, saw k1, need k2, by decide⟩
theorem meets_anti.case : case% meets_anti covering Min.need k b a ≠ m' :=
  ⟨⟨saw k2, k1, Strength.sampled.admits, .of [], need k2, by decide, by decide, by decide⟩,
    saw k1, k2, Strength.sampled.admits, .of [], need k1, by decide⟩
/-- A verifier that covered two inputs, where all are owed from a verifier. -/
theorem bounded_misses_all.case : case% bounded_misses_all covering b ∈ bm ∧ meets (.held .all b a) (.need .all bm am) = true :=
  ⟨⟨k2, by decide, Base.verifier, .of [], Strength.verified.admits, .of [], by decide, by decide⟩,
    .all, Base.verifier, .of [], Strength.verified.admits, .of [], by decide⟩

/-- An answer of the kernel for all inputs, which is enough at every strength. A sampler is no explorer, and it does not cover three inputs
with two. -/
def Case.proof : Ev := .held .all Base.kernel (.of [])
theorem strengths_nested.case : case% strengths_nested covering k = .all ∧ e = proof :=
  ⟨⟨proof, .all, .of [], by decide, rfl, rfl⟩, saw k1, k1, .of [], by decide⟩
theorem strengths_nested.case2 : case% strengths_nested at 2 covering k = .all ∧ e = proof :=
  ⟨⟨proof, .all, .of [], by decide, rfl, rfl⟩, saw k1, k1, .of [], by decide⟩
theorem strengths_nested.case3 : case% strengths_nested at 3 covering k = .all ∧ e = proof :=
  ⟨⟨proof, .all, .of [], by decide, rfl, rfl⟩, saw k2, k3, .of [], by decide⟩

/-! ## The plan, and what may be believed -/

/-- A claim more, and a job that the ledger asks for. -/
theorem plan_mono.case : case% plan_mono covering plan tasks obs again ≠ [] ∧ ¬ plan tasks obs' again' ⊆ plan tasks obs again :=
  ⟨⟨tasks, [(0, need k1)], [(0, need k1), (2, need k1)], [], [second], by decide, by decide, by decide, by decide⟩,
    tasks, [(0, need k1)], [], [], [], by decide⟩
theorem plan_nil.case : case% plan_nil covering obs ≠ [] ∧ tasks 0 (need k1) ≠ [] :=
  ⟨⟨tasks, [(0, .waived), (1, .structural)], fun c m h => by
      simp at h; rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp, ⟨0, .waived, by decide, trivial⟩, by decide, by decide⟩, tasks, [(0, need k1)], by decide⟩
/-- The one claim about function 1 is waived. -/
theorem unchecked_exact.case : case% unchecked_exact covering f ∈ unchecked functions about obs :=
  ⟨⟨[1, 2], id, [(1, .waived), (2, .structural)], 1, 1, .waived, by decide, rfl, by decide⟩, [1, 2], id, [], 2, 2, .structural, by decide⟩
theorem admitted_is_owed.case : case% admitted_is_owed covering run.admit found ≠ [] ∧ again ≠ [] :=
  ⟨⟨{ run with plan := [job, rerun] }, tasks, [(0, need k1)], [rerun], [⟨shown k2, 0, 9⟩], shown k2, by decide, fun j hj => by
      cases List.mem_singleton.1 hj; exact ⟨need k1, by decide⟩, by decide, ⟨rerun, by decide, trivial⟩, by decide, by decide⟩, by
    exact ⟨run, tasks, [], [], [], shown k1, by simp⟩⟩
theorem admitted_meets.case : case% admitted_meets covering (run.grant r.job).ev ≠ r.ev :=
  ⟨⟨run, [⟨shown k1, 0, 9⟩], shown k1, need k1, by decide, by decide, by decide⟩, run, [], shown k3, need k3, by decide⟩

/-! ## The judge -/

theorem green_leaves_nothing.case : case% green_leaves_nothing covering J ≠ [] ∧ ∃ c, (c, need k1) ∈ obs :=
  ⟨⟨obs, [job], [shown k1], [], obs_green, by decide, 0, by decide⟩, obs, [job], [failed], [], by decide⟩
theorem spec_unique.case : case% spec_unique covering v obs [job] [shown k1] [] = .green ∧ v obs [job] [failed] [] = .red :=
  ⟨⟨judge, judge, judge_spec, judge_spec, by decide, by decide⟩, judge, fun _ _ _ _ => .red, fun h => by
    have := congrFun (congrFun (congrFun (congrFun h obs) [job]) [shown k1]) []
    rw [obs_green] at this; cases this⟩
/-- One input more was shown, and a second engine has answered. A claim that nobody owes is refuted in both. -/
theorem V1.case : case% V1 covering R ≠ R' ∧ J ≠ [] := by
  let other : Record := ⟨⟨5, ⟨100, 0, 0, .evidence⟩⟩, .refuted 7⟩
  refine ⟨⟨obs, [job], [shown k1, other], [shown k2, ⟨second, saw k1⟩, other], [], ?_, ?_, by decide, by decide, by decide,
      ⟨shown k1, by decide, fun c ⟨_, _, h⟩ => (nomatch h), trivial⟩, ⟨other, by decide, 5, ⟨rfl, 7, rfl⟩, trivial⟩, ⟨job, by decide, trivial⟩,
      ⟨shown k2, by decide, shown k2, by decide, rfl, trivial⟩, by decide, by decide⟩,
    obs, [job], [], [failed], [], by decide⟩
  · intro r hr hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl
    · exact ⟨shown k2, by decide, rfl, by decide⟩
    · exact absurd ⟨rfl, 7, rfl⟩ (hn 5)
  · intro r hr c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl
    · obtain ⟨_, _, h⟩ := hc; cases h
    · obtain ⟨_, _, h⟩ := hc; cases h
    · exact ⟨other, by decide, hc⟩
/-- Two inputs were owed by two engines, and then one by one. -/
theorem V2.case : case% V2 covering obs ≠ obs' ∧ J ≠ J' := by
  refine ⟨⟨obs, [(0, need k2), (1, .structural)], [job], [job, second], [shown k2, ⟨second, saw k2⟩], [],
    ⟨0, need k1, by decide, by decide⟩, ?_, by decide, by decide, ⟨0, need k1, by decide, trivial⟩, by decide, by decide⟩, obs, [], [job], [], [], [], by decide⟩
  intro c m h
  simp only [Case.obs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨need k2, by decide, by decide⟩
  · exact ⟨.structural, by decide, by decide⟩
/-- A claim is waived, though something was shown for it. -/
theorem V3.case : case% V3 covering obs ≠ [] ∧ R ≠ [] :=
  ⟨⟨[(0, .waived)], [job], [shown k1], [], by simp, ⟨0, .waived, by decide, trivial⟩, by decide, by decide⟩, obs, [job], [shown k1], [], by decide⟩
/-- Another claim was shown. -/
theorem V4.case : case% V4 covering R ≠ [] ∧ (∀ j ∈ J, ∃ r ∈ R, r.job = j) :=
  ⟨⟨[(0, need k1), (2, need k1)], [job], [shown k1], [], 2, k1, Strength.sampled.admits, .of [], by decide, by decide, ⟨shown k1, by decide, trivial⟩, by decide, by decide⟩,
    obs, [job], [shown k1], [], 0, k1, .of [], .of [], by decide⟩
/-- The verifier says that it held for all. -/
theorem V5.case : case% V5 covering ∃ r ∈ R, r.job.claim = c ∧ meets r.ev m = true :=
  ⟨⟨obs, [job, second], [failed, ⟨second, .held .all Base.verifier (.of [])⟩], [], 0, need k1, failed, by decide, by decide,
      ⟨rfl, 7, rfl⟩, ⟨second, .held .all Base.verifier (.of [])⟩, by decide, by decide, by decide⟩,
    obs, [job], [shown k1], [], 0, need k1, failed, by decide⟩
theorem V6.case : case% V6 covering obs ≠ [] ∧ J ≠ [] := ⟨⟨obs, [job], [shown k1], [1], by decide, by decide, by decide⟩, obs, [job], [shown k1], [], by decide⟩
/-- No error is no error in any order. With one the run is not green, and so there is no other case. -/
theorem V6.case2 : case% V6 at 2 covering obs ≠ [] ∧ X' = [] :=
  ⟨⟨obs, [job], [shown k1], [], [], by decide, by decide, by decide, rfl⟩, obs, [job], [], [], [], by decide⟩
theorem V7.case : case% V7 covering J ≠ [] ∧ R ≠ [] :=
  ⟨⟨obs, [job], [shown k1], [], (judge_spec _ _ _ _).1 obs_green, by decide, by decide⟩, obs, [job], [], [], by decide⟩
/-- One input was shown, and two are owed. -/
theorem V8.case : case% V8 covering ∃ r ∈ R, r.job.claim = c ∧ ∃ m, meets r.ev m = true :=
  ⟨⟨[(0, need k2)], [job], [shown k1], [], 0, k2, Strength.sampled.admits, .of [], by decide, fun r hr _ => by
      cases List.mem_singleton.1 hr; rw [← meets_iff]; decide, ⟨shown k1, by decide, rfl, trivial⟩, shown k1, by decide, rfl, need k1, by decide⟩,
    obs, [job], [shown k1], [], 0, k1, .of [], .of [], by decide⟩
/-- The sampler met the minimum, and the verifier gave no answer. -/
theorem V9.case : case% V9 covering ∀ o ∈ obs, sat R o = true :=
  ⟨⟨obs, [job, second], [shown k1], [], second, by decide, by decide, ⟨shown k1, by decide, trivial⟩, by decide⟩, obs, [job], [shown k1], [], job, by decide⟩
/-- The same engine showed one input, and then two. Either is enough. -/
theorem V10.case : case% V10 covering ∀ o ∈ obs, sat R o = true :=
  ⟨⟨obs, [job], [shown k1, shown k2], [], shown k1, shown k2, by decide, by decide, rfl, by decide, by decide⟩,
    obs, [job], [shown k1], [], failed, failed, by decide⟩

/-! ## What the definitions reject -/

/-- A coverage of every point is no coverage of two. -/
theorem everything_is_not_covered : ¬ k2.Has 3 := by decide
/-- Evidence that an engine failed on the claim is enough for nothing. -/
def Case.counterexample : Ev := .refuted 7
theorem failed_meets_nothing : ∀ m, ¬ Meets counterexample m := fun m h => by rw [← meets_iff] at h; cases m <;> cases h
/-- A record of another run, and one that says more than its job can show. -/
def stale : Found := ⟨shown k2, 0, 8⟩
def boastful : Found := ⟨shown k3, 0, 9⟩
theorem stale_and_boastful : ¬ Valid run stale ∧ ¬ Valid run boastful := by
  simp only [← valid_iff]; decide
/-- A run that did nothing. -/
def nothingDone : List Record := []
theorem nothing_is_not_green : ¬ Sat nothingDone 0 (need k1) ∧ ¬ Green obs [job] nothingDone [] := by
  simp only [← judge_spec obs, ← sat_iff]; decide

end Spec3.Judge
