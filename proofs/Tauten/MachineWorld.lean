import Tauten.Machine

/-!
# A partial extracted step against a world, through `rsys_inv_of_step`

A miniature for #60: a counter whose step can fail, a world that records
the last value written and may lose writes. The invariant "the world never
runs ahead of the machine" is proved with `rsys_inv_of_step`, without a
total model of the step. The examples below show it is not vacuous: a
success changes both state and world, a distinct input fails, and a world
whose adversary can corrupt the record reaches a configuration that breaks
the invariant. `counter_behind_spec` proves the same invariant through
`rsys_inv_of_spec`, against a world that delivers only accepted events.
-/

namespace Tauten.MachineWorld

open Aeneas Aeneas.Std Result Tauten.Machine

/-- Event `true` increments and writes the new value; `false` fails, as an
extracted function does on a refused input. -/
def counter : RMachine Nat Bool Nat where
  step s e := if e then ok (s + 1, s + 1) else fail .panic

/-- The world holds the last value written; the adversary may lose writes
(roll back to an older value). -/
def lossy : World Bool Nat Nat where
  deliver _ _ := True
  interpret _ c v' := v' = c
  adversary v v' := v' ≤ v

def start (x : Nat × Nat) : Prop := x = (0, 0)

/-- The world never runs ahead of the machine. -/
def Behind (x : Nat × Nat) : Prop := x.2 ≤ x.1

theorem counter_behind : ∀ x, RSysReachable counter lossy start x → Behind x := by
  apply rsys_inv_of_step counter lossy start Behind
  · intro x hx; simp [start] at hx; subst hx; simp [Behind]
  · intro s s' c v v' e _ _ hok hi
    cases e <;> simp [counter] at hok
    obtain ⟨rfl, rfl⟩ := hok
    simp [lossy] at hi; subst hi; simp [Behind]
  · intro s v v' hinv ha
    simp [lossy] at ha; simp [Behind] at *; omega

/-- A delivered success changes both the machine state and the world. -/
theorem counter_success_reachable : RSysReachable counter lossy start (1, 1) :=
  RSysReachable.step 0 1 1 0 1 true (RSysReachable.init _ rfl) trivial rfl rfl

/-- The refused input fails: it supplies no successful transition. -/
theorem counter_refuses : counter.step 0 false = fail .panic := rfl

/-- A world that delivers only the event the step accepts. -/
def accepting : World Bool Nat Nat where
  deliver _ e := e = true
  interpret _ c v' := v' = c
  adversary v v' := v' ≤ v

/-- The same invariant through `rsys_inv_of_spec` (#121), the per-step
obligation a triple. It holds because this world delivers only events the
step accepts: a triple also says the step does not fail, which `lossy`
(delivering `false`) would refute. -/
theorem counter_behind_spec :
    ∀ x, RSysReachable counter accepting start x → Behind x := by
  apply rsys_inv_of_spec counter accepting start Behind
  · intro x hx; simp [start] at hx; subst hx; simp [Behind]
  · intro s v e _ hd
    simp only [accepting] at hd
    subst hd
    simp only [counter, ↓reduceIte, WP.spec_ok]
    intro v' hi
    simp only [accepting] at hi
    subst hi
    simp [Behind]
  · intro s v v' hinv ha
    simp [accepting] at ha; simp [Behind] at *; omega

/-- A world whose adversary can write ahead of the machine. -/
def corrupting : World Bool Nat Nat where
  deliver _ _ := True
  interpret _ c v' := v' = c
  adversary v v' := v' = v + 1

/-- Against the corrupting world the invariant fails in a reachable
configuration, so `counter_behind` depends on the adversary premise. -/
theorem corrupting_breaks_behind :
    RSysReachable counter corrupting start (0, 1) ∧ ¬ Behind (0, 1) :=
  ⟨RSysReachable.adversary 0 0 1 (RSysReachable.init _ rfl) rfl, by simp [Behind]⟩

/-! ## Crashes that restart the machine (#122)

A publisher writes generation after generation. A write lands in a cache;
the host may write the cache back to disk at any time. A crash keeps the
durable record and any subset of the unsynced writes (here, the one cached
write or nothing), and the machine restarts at the generation on disk. The
durable record is always the newest generation published or the one before
(old or new), across every crash, proved by `rsys_crash_inv_of_spec`. The
examples show this depends on the crash relation: a crash that may tear the
record, or a restart rebuilt from the dropped write, reaches a
configuration that breaks it; and an invariant that holds without crashes
("the machine is at the newest generation published") fails after one. -/

/-- The disk a publisher writes to. `published` is a ghost: the newest
generation ever written. -/
structure Disk where
  durable : Nat
  cache : Option Nat
  published : Nat

/-- Each step publishes the next generation. -/
def publisher : RMachine Nat Unit Nat where
  step s _ := ok (s + 1, s + 1)

/-- The machine writes only once the previous write is durable; a write
goes to the cache; the host may write the cache back. -/
def disk : World Unit Nat Disk where
  deliver v _ := v.cache = none
  interpret v n v' := v' = { v with cache := some n, published := n }
  adversary v v' := ∃ n, v.cache = some n ∧ v' = { v with durable := n, cache := none }

/-- What may survive a crash: the cached write is lost, or it was written
back. -/
def survivors (v v' : Disk) : Prop :=
  v' = { v with cache := none } ∨
    ∃ n, v.cache = some n ∧ v' = { v with durable := n, cache := none }

/-- A crash keeps what survives, and the machine restarts at the generation
on disk. -/
def restartAtDurable : Crash Nat Disk := fun v s' v' => survivors v v' ∧ s' = v'.durable

def fresh (x : Nat × Disk) : Prop := x = (0, (Disk.mk 0 none 0))

/-- The durable record is the newest generation published, or the one
before. -/
def OldOrNew (x : Nat × Disk) : Prop :=
  x.2.published = x.2.durable ∨ x.2.published = x.2.durable + 1

/-- The inductive invariant: idle at the durable generation, or one write
in the cache. -/
def Publishing (x : Nat × Disk) : Prop :=
  (x.2.cache = none ∧ x.1 = x.2.durable ∧ OldOrNew x) ∨
    (x.2.cache = some x.1 ∧ x.2.published = x.1 ∧ x.2.durable + 1 = x.1)

theorem publishing_old_or_new (x : Nat × Disk) (h : Publishing x) : OldOrNew x := by
  rcases h with ⟨_, _, h⟩ | ⟨_, h1, h2⟩
  · exact h
  · right; omega

theorem publisher_publishing :
    ∀ x, RSysCrashReachable publisher disk restartAtDurable fresh x → Publishing x := by
  apply rsys_crash_inv_of_spec publisher disk restartAtDurable fresh Publishing
  · intro x hx; simp [fresh] at hx; subst hx; simp [Publishing, OldOrNew]
  · rintro s ⟨d, c, p⟩ e hinv hd
    simp only [disk] at hd
    subst hd
    simp only [publisher, WP.spec_ok]
    intro v' hi
    simp only [disk] at hi
    subst hi
    rcases hinv with ⟨_, h1, _⟩ | ⟨h1, _, _⟩
    · simp only at h1; subst h1; simp [Publishing]
    · simp at h1
  · rintro s ⟨d, c, p⟩ v' hinv ⟨n, hc, rfl⟩
    rcases hinv with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩
    · simp at h1 hc; simp [h1] at hc
    · simp only at h1 h2 hc; rw [h1] at hc; cases hc; subst h2
      simp [Publishing, OldOrNew]
  · rintro s s' ⟨d, c, p⟩ v' hinv ⟨hs | ⟨n, hc, rfl⟩, rfl⟩
    · subst hs
      rcases hinv with ⟨_, _, h⟩ | ⟨_, h2, h3⟩
      · simp [Publishing]; simpa [OldOrNew] using h
      · simp only at h2 h3; simp [Publishing, OldOrNew]; omega
    · rcases hinv with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩
      · simp at h1 hc; simp [h1] at hc
      · simp only at h1 h2 hc; rw [h1] at hc; cases hc; subst h2
        simp [Publishing, OldOrNew]

/-- Old or new holds in every configuration, across every crash. -/
theorem publisher_old_or_new :
    ∀ x, RSysCrashReachable publisher disk restartAtDurable fresh x → OldOrNew x :=
  fun x h => publishing_old_or_new x (publisher_publishing x h)

/-- A crash that may leave a torn record: neither generation. -/
def tearing : Crash Nat Disk := fun v s' v' =>
  v' = { v with durable := v.published + 1, cache := none } ∧ s' = v'.durable

theorem tearing_breaks_old_or_new :
    RSysCrashReachable publisher disk tearing fresh (1, (Disk.mk 1 none 0)) ∧
      ¬ OldOrNew (1, (Disk.mk 1 none 0)) :=
  ⟨RSysCrashReachable.restart 0 1 (Disk.mk 0 none 0) (Disk.mk 1 none 0)
      (RSysCrashReachable.init _ rfl) ⟨rfl, rfl⟩,
    by simp [OldOrNew]⟩

/-- A restart rebuilt from the write the crash dropped. -/
def restartFromCache : Crash Nat Disk := fun v s' v' =>
  v' = { v with cache := none } ∧ s' = v.cache.getD v.durable

theorem restart_from_cache_breaks_old_or_new :
    RSysCrashReachable publisher disk restartFromCache fresh (2, ⟨0, some 2, 2⟩) ∧
      ¬ OldOrNew (2, ⟨0, some 2, 2⟩) := by
  refine ⟨?_, by simp [OldOrNew]⟩
  have h1 : RSysCrashReachable publisher disk restartFromCache fresh (1, ⟨0, some 1, 1⟩) :=
    RSysCrashReachable.step 0 1 1 (Disk.mk 0 none 0) _ () (RSysCrashReachable.init _ rfl) rfl rfl rfl
  have h2 : RSysCrashReachable publisher disk restartFromCache fresh (1, ⟨0, none, 1⟩) :=
    RSysCrashReachable.restart 1 1 _ _ h1 ⟨rfl, rfl⟩
  exact RSysCrashReachable.step 1 2 2 _ _ () h2 rfl rfl rfl

/-- Without crashes the machine is always at the newest generation
published. -/
def AtNewest (x : Nat × Disk) : Prop := x.1 = x.2.published

theorem publisher_at_newest :
    ∀ x, RSysReachable publisher disk fresh x → AtNewest x := by
  apply rsys_inv_of_step publisher disk fresh AtNewest
  · intro x hx; simp [fresh] at hx; subst hx; simp [AtNewest]
  · intro s s' c v v' e _ _ hok hi
    simp [publisher] at hok
    obtain ⟨rfl, rfl⟩ := hok
    simp only [disk] at hi; subst hi; simp [AtNewest]
  · rintro s v v' hinv ⟨n, _, rfl⟩
    simpa [AtNewest] using hinv

/-- After a crash that drops the cached write, it is not: the restart
move is not vacuous. -/
theorem crash_breaks_at_newest :
    RSysCrashReachable publisher disk restartAtDurable fresh (0, ⟨0, none, 1⟩) ∧
      ¬ AtNewest (0, ⟨0, none, 1⟩) := by
  refine ⟨?_, by simp [AtNewest]⟩
  have h1 : RSysCrashReachable publisher disk restartAtDurable fresh (1, ⟨0, some 1, 1⟩) :=
    RSysCrashReachable.step 0 1 1 (Disk.mk 0 none 0) _ () (RSysCrashReachable.init _ rfl) rfl rfl rfl
  exact RSysCrashReachable.restart 1 0 _ _ h1 ⟨Or.inl rfl, rfl⟩

/-! ## Quiet runs under a measure (#117)

`countdown` adopts the counter the world delivers and lowers it; a zero
counter is refused (the step fails). Quiet runs from a synchronised
configuration take at most `remaining` steps (`countdown_bounded`), and one
that can go no further stopped at zero (`countdown_converges`). The examples
show the premises are not empty (`countdown_runs`), that quietness is
needed (`adversary_runs_on`: with the adversary resetting the counter, a
second delivered step follows though the measure was 1), and what
separates the two forms: `retrying` adds an event that changes nothing, so
some quiet run still finishes (`retrying_can_finish`) but no bound holds
(`retrying_unbounded`). -/

/-- Adopt the delivered counter and lower it; refuse zero. -/
def countdown : RMachine Nat Nat Nat where
  step _ e := if 0 < e then ok (e - 1, e - 1) else fail .panic

/-- The world holds the counter and delivers it; the command is its new
value; the adversary may reset it to anything. -/
def counting : World Nat Nat Nat where
  deliver v e := e = v
  interpret _ c v' := v' = c
  adversary _ _ := True

/-- The machine and the world agree on the counter. -/
def Synced (x : Nat × Nat) : Prop := x.1 = x.2

/-- What a quiet step lowers: the world's counter. -/
def remaining (x : Nat × Nat) : Nat := x.2

theorem countdown_step (x y : Nat × Nat) (h : QuietStep countdown counting x y) :
    0 < x.2 ∧ y = (x.2 - 1, x.2 - 1) := by
  obtain ⟨e, c, hd, hok, hi⟩ := h
  simp only [counting] at hd hi
  subst hd
  simp only [countdown] at hok
  split at hok
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hok)
    exact ⟨‹_›, Prod.ext h1.symm (hi.trans h2.symm)⟩
  · exact absurd hok fail_not_ok

theorem countdown_bounded :
    ∀ x, Synced x → ∀ n y, QuietSteps countdown counting n x y → n ≤ remaining x := by
  apply rsys_quiet_bounded countdown counting Synced remaining
  · intro x y _ h
    obtain ⟨_, rfl⟩ := countdown_step x y h
    rfl
  · intro x y _ h
    obtain ⟨hpos, rfl⟩ := countdown_step x y h
    show x.2 - 1 < x.2
    omega

theorem countdown_converges :
    ∀ x, Synced x → ∀ y, QuietReachable countdown counting x y →
      (¬ ∃ z, QuietStep countdown counting y z) → y.1 = 0 ∧ y.2 = 0 := by
  apply rsys_quiet_converges countdown counting Synced (fun y => y.2 = 0) (fun s => s = 0)
  · intro x y _ h
    obtain ⟨_, rfl⟩ := countdown_step x y h
    rfl
  · intro x hx hnt
    have hs : x.1 = x.2 := hx
    have hpos : 0 < x.2 := by omega
    refine ⟨(x.2 - 1, x.2 - 1), x.2, x.2 - 1, rfl, ?_, rfl⟩
    show (if 0 < x.2 then ok (x.2 - 1, x.2 - 1) else fail .panic) = _
    simp [hpos]
  · intro x hx ht
    have hs : x.1 = x.2 := hx
    show x.2 = 0
    omega

/-- The premises are not empty: a quiet run of positive length. -/
theorem countdown_runs : QuietSteps countdown counting 1 (1, 1) (0, 0) :=
  QuietSteps.step 0 _ _ _ (QuietSteps.refl _) ⟨1, 0, rfl, rfl, rfl⟩

/-- Quietness is needed: with the adversary resetting the counter after
the first step, a second delivered step follows from `(1, 1)`, whose
measure is 1. -/
theorem adversary_runs_on :
    RSysReachable countdown counting (· = (1, 1)) (0, 1) ∧
      QuietStep countdown counting (0, 1) (0, 0) :=
  ⟨RSysReachable.adversary 0 0 1
      (RSysReachable.step 1 0 0 1 0 1 (RSysReachable.init _ rfl) rfl rfl rfl) trivial,
    ⟨1, 0, rfl, rfl, rfl⟩⟩

/-- `countdown` with an event that changes nothing (a retry). -/
def retrying : RMachine Nat (Option Nat) Nat where
  step s e := match e with
    | none => ok (s, s)
    | some e => if 0 < e then ok (e - 1, e - 1) else fail .panic

/-- The world delivers the counter or a retry, and never interferes. -/
def retryWorld : World (Option Nat) Nat Nat where
  deliver v e := e = none ∨ e = some v
  interpret _ c v' := v' = c
  adversary _ _ := False

/-- Some quiet run reaches zero: always deliver the counter. -/
theorem retrying_can_finish :
    ∀ x, Synced x → ∃ y, QuietReachable retrying retryWorld x y ∧ y.1 = 0 ∧ y.2 = 0 := by
  apply rsys_quiet_can_finish retrying retryWorld Synced (fun y => y.2 = 0) (fun s => s = 0)
    remaining
  · rintro x y _ ⟨e, c, hd, hok, hi⟩
    simp only [retryWorld] at hd hi
    show y.1 = y.2
    rcases hd with rfl | rfl
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hok)
      omega
    · simp only [retrying] at hok
      split at hok
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hok)
        omega
      · exact absurd hok fail_not_ok
  · intro x hx hnt
    have hs : x.1 = x.2 := hx
    have hpos : 0 < x.2 := by omega
    refine ⟨(x.2 - 1, x.2 - 1), ⟨some x.2, x.2 - 1, Or.inr rfl, ?_, rfl⟩, ?_⟩
    · show (if 0 < x.2 then ok (x.2 - 1, x.2 - 1) else fail .panic) = _
      simp [hpos]
    · show x.2 - 1 < x.2
      omega
  · intro x hx ht
    have hs : x.1 = x.2 := hx
    show x.2 = 0
    omega

/-- But no bound holds: a quiet run of two retries from `(1, 1)`, whose
measure is 1. -/
theorem retrying_unbounded :
    QuietSteps retrying retryWorld 2 (1, 1) (1, 1) ∧ remaining (1, 1) < 2 := by
  have r : QuietStep retrying retryWorld (1, 1) (1, 1) := ⟨none, 1, Or.inl rfl, rfl, rfl⟩
  exact ⟨QuietSteps.step 1 _ _ _ (QuietSteps.step 0 _ _ _ (QuietSteps.refl _) r) r, by decide⟩

end Tauten.MachineWorld
