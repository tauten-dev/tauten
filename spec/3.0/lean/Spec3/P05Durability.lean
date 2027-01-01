/-!
# Page 5, sections 5.2 and 5.7: what a power loss keeps, and atomic publication

First the power rule of 5.2 in general, for changes that belong to any number of objects. Then the
publication of 5.7 in one directory with two names, `tmp` and `dst`.

Readings chosen here: a file is an inode, and a name points to one, so a rename moves a pointer and the
data stays where it is; `old` of a call is what a reader sees when the call starts.
-/
namespace Spec3.Durability

/-! ## The power rule -/

section Rule
variable {C O : Type} [DecidableEq O] (objs : C → List O)

/-- `m_i` shares an object with the earlier `m_j`. -/
def Shares (P : List C) (j i : Nat) : Prop :=
  j < i ∧ ∃ c c' o, P[j]? = some c ∧ P[i]? = some c' ∧ o ∈ objs c ∧ o ∈ objs c'

/-- "depends on", closed under chains. -/
inductive Depends (P : List C) : Nat → Nat → Prop where
  | one {j i} : Shares objs P j i → Depends P j i
  | chain {k j i} : Depends P k j → Shares objs P j i → Depends P k i

/-- `K` is down-closed: it contains everything its members depend on. -/
def DownClosed (P : List C) (keep : Nat → Bool) : Prop :=
  ∀ j i, Depends objs P j i → keep i = true → keep j = true

/-- The page's sentence in words: a dropped change drops every later change to one of its objects. -/
def PerObject (P : List C) (keep : Nat → Bool) : Prop :=
  ∀ j i, Shares objs P j i → keep j = false → keep i = false

/-- The sentence in words and the formula agree: closing under chains adds nothing. -/
theorem downClosed_iff_perObject {P : List C} {keep} : DownClosed objs P keep ↔ PerObject objs P keep := by
  constructor
  · intro h j i hs hj
    cases hi : keep i
    · rfl
    · rw [h j i (.one hs) hi] at hj; cases hj
  · intro h j i hd
    have one : ∀ j i, Shares objs P j i → keep i = true → keep j = true := by
      intro j i hs hi
      cases hj : keep j
      · rw [h j i hs hj] at hi; cases hi
      · rfl
    induction hd with
    | one hs => exact one _ _ hs
    | chain _ hs ih => exact fun hi => ih (one _ _ hs hi)

def pick : List C → (Nat → Bool) → List C
  | [], _ => []
  | c :: P, keep => if keep 0 then c :: pick P (fun n => keep (n + 1)) else pick P (fun n => keep (n + 1))

/-- Every list of changes a power loss can keep, computed. `B` holds the objects that lost a change. -/
def losses (B : List O) : List C → List (List C)
  | [] => [[]]
  | c :: P => (if (objs c).any (B.contains ·) then [] else (losses B P).map (c :: ·)) ++ losses (objs c ++ B) P

theorem losses_iff {P : List C} : ∀ {B K}, K ∈ losses objs B P ↔
    ∃ keep, (∀ i c, P[i]? = some c → keep i = true → ∀ o ∈ objs c, o ∉ B) ∧ PerObject objs P keep ∧
      K = pick P keep := by
  induction P with
  | nil => intro B K; simp [losses, pick, PerObject, Shares]
  | cons c P ih =>
    intro B K
    rw [losses, List.mem_append]
    constructor
    · rintro (h | h)
      · split at h
        · cases h
        · rename_i hc
          obtain ⟨K', hK, rfl⟩ := List.mem_map.1 h
          obtain ⟨keep, h1, h2, rfl⟩ := ih.1 hK
          simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq, not_exists, not_and] at hc
          refine ⟨fun n => match n with | 0 => true | n + 1 => keep n, ?_, ?_, rfl⟩
          · rintro (_ | i) c' hi hk
            · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact hc
            · exact h1 i c' (by simpa using hi) hk
          · rintro (_ | j) (_ | i) ⟨hlt, c1, c2, o, hj, hi, ho, ho'⟩ hk
            · omega
            · cases hk
            · omega
            · exact h2 j i ⟨by omega, c1, c2, o, by simpa using hj, by simpa using hi, ho, ho'⟩ hk
      · obtain ⟨keep, h1, h2, rfl⟩ := ih.1 h
        refine ⟨fun n => match n with | 0 => false | n + 1 => keep n, ?_, ?_, rfl⟩
        · rintro (_ | i) c' hi hk
          · cases hk
          · exact fun o ho hB => h1 i c' (by simpa using hi) hk o ho (List.mem_append_right _ hB)
        · rintro (_ | j) (_ | i) ⟨hlt, c1, c2, o, hj, hi, ho, ho'⟩ hk
          · omega
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
            cases hk' : keep i
            · exact hk'
            · exact absurd (List.mem_append_left _ ho) (h1 i c2 (by simpa using hi) hk' o ho')
          · omega
          · exact h2 j i ⟨by omega, c1, c2, o, by simpa using hj, by simpa using hi, ho, ho'⟩ hk
    · rintro ⟨keep, h1, h2, rfl⟩
      have tail : PerObject objs P (fun n => keep (n + 1)) := by
        rintro j i ⟨hlt, c1, c2, o, hj, hi, ho, ho'⟩ hk
        exact h2 (j + 1) (i + 1) ⟨by omega, c1, c2, o, by simpa using hj, by simpa using hi, ho, ho'⟩ hk
      cases h0 : keep 0
      · right
        rw [pick, h0]
        refine ih.2 ⟨_, ?_, tail, rfl⟩
        intro i c' hi hk o ho hB
        rcases List.mem_append.1 hB with hB | hB
        · rw [h2 0 (i + 1) ⟨by omega, c, c', o, rfl, by simpa using hi, hB, ho⟩ h0] at hk; cases hk
        · exact h1 (i + 1) c' (by simpa using hi) hk o ho hB
      · left
        rw [pick, h0]
        rw [ite_eq_right]
        · refine List.mem_map.2 ⟨_, ih.2 ⟨_, ?_, tail, rfl⟩, rfl⟩
          exact fun i c' hi hk => h1 (i + 1) c' (by simpa using hi) hk
        · simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq, not_exists, not_and]
          exact h1 0 c rfl h0

/-- `losses` computes exactly the page's `power(D, P)`: the down-closed subsets of `P`, in order. -/
theorem power_rule {P : List C} {K} : K ∈ losses objs [] P ↔
    ∃ keep, DownClosed objs P keep ∧ K = pick P keep := by
  rw [losses_iff]
  simp [downClosed_iff_perObject]

/-- Nothing lost is always possible, so what a reader sees can survive. -/
theorem all_kept (P : List C) : P ∈ losses objs [] P := by
  rw [losses_iff]
  refine ⟨fun _ => true, by simp, fun _ _ _ h => h, ?_⟩
  induction P with
  | nil => rfl
  | cons c P ih => rw [pick, ite_eq_left rfl, ← ih]

/-- Everything lost is always possible: `power` is never empty. -/
theorem none_kept (P : List C) : [] ∈ losses objs [] P := by
  rw [losses_iff]
  refine ⟨fun _ => false, by simp, fun _ _ _ _ => rfl, ?_⟩
  induction P with
  | nil => rfl
  | cons c P ih => rw [pick, ite_eq_right (by simp), ← ih]

end Rule

/-! ## One directory, two names -/

inductive Obj where | data (i : Nat) | dir
deriving DecidableEq

inductive Change where
  /-- one byte more in inode `i` -/
  | byte (i b : Nat)
  /-- `tmp` names the new inode `i` -/
  | create (i : Nat)
  /-- `dst` names what `tmp` named; `tmp` is gone -/
  | rename
deriving DecidableEq

def Change.obj : Change → Obj
  | .byte i _ => .data i
  | _ => .dir

def isObj (x : Obj) (c : Change) : Bool := c.obj == x

structure Disk where
  tmp : Option Nat
  dst : Option Nat
  data : Nat → List Nat

def app (d : Disk) : Change → Disk
  | .byte i b => { d with data := fun j => if j = i then d.data j ++ [b] else d.data j }
  | .create i => { d with tmp := some i }
  | .rename => { d with dst := d.tmp, tmp := none }

def apps (d : Disk) (P : List Change) : Disk := P.foldl app d

/-- What stands under `dst`: no file, or a content. -/
def read (d : Disk) : Option (List Nat) := d.dst.map d.data

/-- `w = (D, P)` -/
structure St where
  D : Disk
  P : List Change

/-- What a reader sees: `P` applied to `D`. -/
def St.view (st : St) : Option (List Nat) := read (apps st.D st.P)

def keeps (P : List Change) : List (List Change) := losses (fun c => [c.obj]) [] P

/-- Every content that can stand under `dst` after a power loss now. -/
def St.after (st : St) : List (Option (List Nat)) := (keeps st.P).map fun K => read (apps st.D K)

/-- A sync of one object. Every change here belongs to one object, so what it depends on is earlier
changes to the same object. -/
def sync (x : Obj) (st : St) : St :=
  ⟨apps st.D (st.P.filter (isObj x)), st.P.filter fun c => !isObj x c⟩

/-- The four requests of 5.7, for content `bs` in the fresh inode `i`. -/
def request (i : Nat) (bs : List Nat) : Nat → St → St
  | 0, st => ⟨st.D, st.P ++ .create i :: bs.map (.byte i)⟩
  | 1, st => sync (.data i) st
  | 2, st => ⟨st.D, st.P ++ [.rename]⟩
  | 3, st => sync .dir st
  | _, st => st

/-- The state after the first `n` requests. -/
def publish (i : Nat) (bs : List Nat) : Nat → St → St
  | 0, st => st
  | n + 1, st => request i bs n (publish i bs n st)

/-- A is durable under `dst`, nothing is pending. A is `[10]`. -/
def startA : St := ⟨⟨none, some 0, fun i => if i = 0 then [10] else []⟩, []⟩

/-- **The table of 5.7, as written**: from a start with nothing pending, what a power loss can leave after
each request. Here `new` is the two bytes `[11, 12]`. -/
theorem publication_table :
    (∀ r ∈ (publish 1 [11, 12] 1 startA).after, r = some [10]) ∧
    (∀ r ∈ (publish 1 [11, 12] 2 startA).after, r = some [10]) ∧
    (∀ r ∈ (publish 1 [11, 12] 3 startA).after, r = some [10] ∨ r = some [11, 12]) ∧
    (∀ r ∈ (publish 1 [11, 12] 4 startA).after, r = some [11, 12]) := by decide

/-- The mutant without request 2: after the rename a power loss can leave `dst` empty or cut. -/
theorem publication_without_data_sync :
    let st := request 1 [11, 12] 2 (request 1 [11, 12] 0 startA)
    some [] ∈ st.after ∧ some [11] ∈ st.after := by decide

/-! ### The run that breaks "old or new" -/

/-- B is published up to and including the rename, then the process is killed. -/
def afterKill : St := publish 1 [11] 3 startA

/-- **Countermodel.** No other writer, every request succeeded. The second call starts with a reader seeing
B; it wants C; whether it has begun or not, a power loss can leave A. -/
theorem second_publish_recovers_A :
    afterKill.view = some [11] ∧
    some [10] ∈ (publish 2 [12] 0 afterKill).after ∧
    some [10] ∈ (publish 2 [12] 1 afterKill).after ∧
    some [10] ∈ (publish 2 [12] 2 afterKill).after ∧
    some [10] ∈ (publish 2 [12] 3 afterKill).after := by decide

/-- One call in progress: what a reader saw when it began, what it wants, its inode, requests done. -/
structure Call where
  old : Option (List Nat)
  new : List Nat
  inode : Nat
  pc : Nat

/-- All histories of publications with kills and power losses, and no other writer. -/
inductive Run : St → Call → Prop where
  | init (d : Disk) (bs i) : Run ⟨d, []⟩ ⟨read d, bs, i, 0⟩
  | next {st c} : Run st c → Run (request c.inode c.new c.pc st) { c with pc := c.pc + 1 }
  /-- the process was killed or has ended; another call begins -/
  | call {st c} (bs i) : Run st c → Run st ⟨st.view, bs, i, 0⟩
  | power {st c K} : Run st c → K ∈ keeps st.P → Run ⟨apps st.D K, []⟩ c

/-- **The promise is not a predicate on configurations.** Two histories end in the same state of the world
(and after a power loss the kernel's state is `s₀` in both). In one the call's promise "old or new" is kept,
in the other it is broken. So no `Inv : S × W × Pend × I* → bool` says it. -/
theorem promise_is_not_a_state_predicate : ∃ st c c', Run st c ∧ Run st c' ∧
    (st.view = c.old ∨ st.view = some c.new) ∧ ¬ (st.view = c'.old ∨ st.view = some c'.new) := by
  have a0 : Run startA ⟨some [10], [11], 1, 0⟩ := .init startA.D [11] 1
  have a1 := a0.next
  have a2 := a1.next
  have b3 := a2.next
  have b4 := b3.call [12] 2
  refine ⟨_, _, _, a2.power (K := []) (by decide), b4.power (K := []) (by decide), ?_, ?_⟩
  · left; decide
  · decide

/-! ### What is true, and what has to be remembered -/

theorem apps_append (d P Q) : apps d (P ++ Q) = apps (apps d P) Q := by simp [apps]

/-- Inode `i` is used by nothing in the state. -/
structure Fresh (i : Nat) (st : St) : Prop where
  tmp : st.D.tmp ≠ some i
  dst : st.D.dst ≠ some i
  empty : st.D.data i = []
  create : .create i ∉ st.P
  byte : ∀ b, .byte i b ∉ st.P

def setData (d : Disk) (i : Nat) (bs : List Nat) : Disk :=
  { d with data := fun j => if j = i then bs else d.data j }

theorem apps_names {i} (P : List Change) : ∀ (d : Disk), d.tmp ≠ some i → d.dst ≠ some i → .create i ∉ P →
    (apps d P).tmp ≠ some i ∧ (apps d P).dst ≠ some i := by
  induction P with
  | nil => intro d h1 h2 _; exact ⟨h1, h2⟩
  | cons c P ih =>
    intro d h1 h2 h3
    simp only [List.mem_cons, not_or] at h3
    refine ih (app d c) ?_ ?_ h3.2 <;> cases c <;> simp_all [app]
    exact fun h => h3.1 h.symm

theorem apps_setData {i bs} (P : List Change) : ∀ (d : Disk), (∀ b, .byte i b ∉ P) →
    apps (setData d i bs) P = setData (apps d P) i bs := by
  induction P with
  | nil => intro d _; rfl
  | cons c P ih =>
    intro d h
    have hP : ∀ b, .byte i b ∉ P := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have : app (setData d i bs) c = setData (app d c) i bs := by
      cases c with
      | byte j b =>
        have hj : i ≠ j := by rintro rfl; exact h b (List.mem_cons_self ..)
        simp only [app, setData, Disk.mk.injEq, true_and]
        funext k
        by_cases hk : k = j <;> by_cases hk' : k = i <;> simp_all
      | create j => rfl
      | rename => rfl
    show apps (app (setData d i bs) c) P = _
    rw [this, ih _ hP]; rfl

theorem apps_bytes (i) (bs : List Nat) : ∀ d, apps d (bs.map (.byte i)) = setData d i (d.data i ++ bs) := by
  induction bs with
  | nil =>
    intro d
    simp only [apps, List.map_nil, List.foldl_nil, setData, List.append_nil]
    have : (fun j => if j = i then d.data i else d.data j) = d.data := by
      funext j; by_cases h : j = i <;> simp [h]
    rw [this]
  | cons b bs ih =>
    intro d
    show apps (app d (.byte i b)) (bs.map (.byte i)) = _
    rw [ih]
    simp only [app, setData, ↓reduceIte, List.append_assoc, List.singleton_append, Disk.mk.injEq, true_and]
    funext j; by_cases h : j = i <;> simp [h]

theorem read_setData {d i bs} (h : d.dst ≠ some i) : read (setData d i bs) = read d := by
  unfold read setData
  cases hd : d.dst with
  | none => rfl
  | some j =>
    have : j ≠ i := by rintro rfl; exact h hd
    simp [this]

theorem losses_sub {C O} [DecidableEq O] {objs : C → List O} {P} : ∀ {B K}, K ∈ losses objs B P → K ⊆ P := by
  induction P with
  | nil => intro B K h; simp [losses] at h; simp [h]
  | cons c P ih =>
    intro B K h
    rw [losses, List.mem_append] at h
    rcases h with h | h
    · split at h
      · cases h
      · obtain ⟨K', hK, rfl⟩ := List.mem_map.1 h
        exact List.cons_subset_cons _ (ih hK)
    · exact List.subset_cons_of_subset _ (ih h)

/-- What a power loss keeps of `P ++ Q` is what it can keep of `P`, followed by what it can keep of `Q`. -/
theorem losses_append {C O} [DecidableEq O] {objs : C → List O} {P Q} : ∀ {B K}, K ∈ losses objs B (P ++ Q) →
    ∃ K1 K2 B', K = K1 ++ K2 ∧ K1 ∈ losses objs B P ∧ K2 ∈ losses objs B' Q := by
  induction P with
  | nil => intro B K h; exact ⟨[], K, B, rfl, by simp [losses], h⟩
  | cons c P ih =>
    intro B K h
    rw [List.cons_append, losses, List.mem_append] at h
    rcases h with h | h
    · split at h
      · cases h
      · rename_i hc
        obtain ⟨K', hK, rfl⟩ := List.mem_map.1 h
        obtain ⟨K1, K2, B', rfl, h1, h2⟩ := ih hK
        refine ⟨c :: K1, K2, B', rfl, ?_, h2⟩
        rw [losses, List.mem_append, ite_eq_right hc]
        exact .inl (List.mem_map.2 ⟨K1, h1, rfl⟩)
    · obtain ⟨K1, K2, B', rfl, h1, h2⟩ := ih h
      refine ⟨K1, K2, B', rfl, ?_, h2⟩
      rw [losses, List.mem_append]
      exact .inr h1

theorem mem_after {st : St} {r} : r ∈ st.after ↔ ∃ K ∈ keeps st.P, r = read (apps st.D K) := by
  simp [St.after, List.mem_map, eq_comm]

section Publish
variable {st : St} {i : Nat} {bs : List Nat}

theorem filter_bytes (i : Nat) (bs : List Nat) :
    (bs.map (Change.byte i)).filter (isObj (.data i)) = bs.map (.byte i) ∧
    (bs.map (Change.byte i)).filter (fun c => !isObj (.data i) c) = [] := by
  induction bs <;> simp_all [isObj, Change.obj]

theorem fresh_filter (h : Fresh i st) : st.P.filter (isObj (.data i)) = [] ∧
    st.P.filter (fun c => !isObj (.data i) c) = st.P := by
  have : ∀ c ∈ st.P, isObj (.data i) c = false := by
    intro c hc
    cases c with
    | byte j b =>
      have : j ≠ i := by rintro rfl; exact h.byte _ hc
      simp [isObj, Change.obj, this]
    | create => rfl
    | rename => rfl
  exact ⟨List.filter_eq_nil_iff.2 (by simpa using this), List.filter_eq_self.2 (by simpa using this)⟩

theorem publish2 (h : Fresh i st) :
    publish i bs 2 st = ⟨setData st.D i bs, st.P ++ [.create i]⟩ := by
  have hf := fresh_filter h
  have hb := filter_bytes i bs
  have hc : isObj (.data i) (.create i) = false := rfl
  simp only [publish, request, sync, List.filter_append, hf.1, hf.2, List.filter_cons, hc, hb.1, hb.2,
    List.nil_append, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
  rw [apps_bytes, h.empty]; rfl

theorem kept_old (h : Fresh i st) {K} (hK : K ∈ keeps st.P) :
    read (setData (apps st.D K) i bs) ∈ st.after ∧ (apps st.D K).tmp ≠ some i ∧ (apps st.D K).dst ≠ some i := by
  have hs := losses_sub hK
  have hn := apps_names K st.D h.tmp h.dst (fun hc => h.create (hs hc))
  rw [read_setData hn.2]
  exact ⟨mem_after.2 ⟨K, hK, rfl⟩, hn⟩

/-- **Acknowledged means durable**: after the fourth answer only the new content can be found. The page's
invariant and goal do not say this. -/
theorem publish_acknowledged (h : Fresh i st) : ∀ r ∈ (publish i bs 4 st).after, r = some bs := by
  intro r hr
  rw [publish, publish, publish2 h] at hr
  obtain ⟨K, hK, rfl⟩ := mem_after.1 hr
  have hc1 : isObj .dir (.create i) = true := rfl
  have hc2 : isObj .dir .rename = true := rfl
  simp only [request, sync, List.append_assoc, List.cons_append, List.nil_append, List.filter_append,
    List.filter_cons, hc1, hc2, ↓reduceIte, List.filter_nil, Bool.not_true, Bool.false_eq_true,
    List.append_nil] at hK ⊢
  have hs := losses_sub hK
  have hkeep : ∀ (Q : List Change) (d : Disk), (∀ c ∈ Q, c.obj ≠ .dir ∧ ∀ b, c ≠ .byte i b) →
      d.dst = some i → read (apps d Q) = some (d.data i) := by
    intro Q
    induction Q with
    | nil => intro d _ hd; simp [apps, read, hd]
    | cons c Q ih =>
      intro d hQ hd
      have hc := hQ c (List.mem_cons_self ..)
      have hQ' := fun x hx => hQ x (List.mem_cons_of_mem _ hx)
      cases c with
      | byte j b =>
        have hj : i ≠ j := by rintro rfl; exact hc.2 b rfl
        refine (ih (app d (.byte j b)) hQ' hd).trans ?_
        simp [app, hj]
      | create j => exact absurd rfl hc.1
      | rename => exact absurd rfl hc.1
  rw [hkeep K]
  · rw [apps_append, apps_setData]
    · simp [apps, app, setData]
    · intro b hb; exact h.byte b (List.mem_filter.1 hb).1
  · intro c hc
    have := List.mem_filter.1 (hs hc)
    exact ⟨by simpa [isObj] using this.2, fun b hb => h.byte b (hb ▸ this.1)⟩
  · rw [apps_append]; simp [apps, app]

/-- **What holds of every call, whatever was pending when it started**: until the last request has been
answered, a power loss leaves one of the contents it could have left when the call began, or the new
content, whole. So the thing to remember is the set `st.after` at the start of the call, and not the one
content a reader saw. The pair `(D, P)` of the page holds enough to compute it. -/
theorem publish_keeps_history (h : Fresh i st) (n : Nat) (hn : n ≤ 4) :
    ∀ r ∈ (publish i bs n st).after, r ∈ st.after ∨ r = some bs := by
  intro r hr
  have early : ∀ n, n = 2 → ∀ K ∈ keeps (st.P ++ [Change.create i]),
      read (apps (setData st.D i bs) K) ∈ st.after := by
    intro _ _ K hK
    obtain ⟨K1, K2, B', rfl, h1, h2⟩ := losses_append hK
    have hb : ∀ b, .byte i b ∉ K1 := fun b hb => h.byte b (losses_sub h1 hb)
    obtain ⟨hm, _, hd⟩ := kept_old (bs := bs) h h1
    rw [apps_append, apps_setData _ _ hb]
    have : K2 = [] ∨ K2 = [.create i] := by
      simp only [losses, List.mem_append] at h2
      rcases h2 with h2 | h2
      · split at h2 <;> simp_all
      · simp_all
    rcases this with rfl | rfl
    · exact hm
    · exact hm
  match n, hn with
  | 0, _ => exact .inl hr
  | 1, _ =>
    obtain ⟨K, hK, rfl⟩ := mem_after.1 hr
    left
    obtain ⟨K1, K2, B', rfl, h1, h2⟩ := losses_append hK
    obtain ⟨hm, ht, hd⟩ := kept_old (bs := bs) h h1
    rw [read_setData hd] at hm
    show read (apps st.D (K1 ++ K2)) ∈ _
    rw [apps_append]
    have hs := losses_sub h2
    have only : ∀ (Q : List Change) (d : Disk), d.dst ≠ some i →
        Q ⊆ .create i :: bs.map (.byte i) → read (apps d Q) = read d := by
      intro Q
      induction Q with
      | nil => intros; rfl
      | cons c Q ih =>
        intro d hd hQ
        have hc := hQ (List.mem_cons_self ..)
        have hQ' : Q ⊆ _ := fun x hx => hQ (List.mem_cons_of_mem _ hx)
        simp only [List.mem_cons, List.mem_map] at hc
        rcases hc with rfl | ⟨b, _, rfl⟩
        · exact ih (app d (.create i)) hd hQ'
        · refine (ih (app d (.byte i b)) hd hQ').trans ?_
          unfold read app
          cases hd' : d.dst with
          | none => rfl
          | some j =>
            have : j ≠ i := by rintro rfl; exact hd hd'
            simp [this]
    rw [only K2 _ hd hs]; exact hm
  | 2, _ =>
    rw [publish2 h] at hr
    obtain ⟨K, hK, rfl⟩ := mem_after.1 hr
    exact .inl (early 2 rfl K hK)
  | 3, _ =>
    rw [publish, publish2 h] at hr
    obtain ⟨K, hK, rfl⟩ := mem_after.1 hr
    replace hK : K ∈ keeps (st.P ++ [.create i] ++ [.rename]) := hK
    rw [List.append_assoc] at hK
    obtain ⟨K1, K2, B', rfl, h1, h2⟩ := losses_append hK
    have hb : ∀ b, .byte i b ∉ K1 := fun b hb => h.byte b (losses_sub h1 hb)
    obtain ⟨hm, _, hd⟩ := kept_old (bs := bs) h h1
    show read (apps (setData st.D i bs) _) ∈ _ ∨ read (apps (setData st.D i bs) _) = _
    rw [apps_append, apps_setData _ _ hb]
    have : K2 = [] ∨ K2 = [.create i] ∨ K2 = [.create i, .rename] := by
      by_cases hB : Obj.dir ∈ B' <;> simp [losses, Change.obj, hB] at h2
      · exact .inl h2
      · rcases h2 with h2 | h2 | h2 <;> simp [h2]
    rcases this with rfl | rfl | rfl
    · exact .inl hm
    · exact .inl hm
    · right; simp [apps, app, read, setData]
  | 4, _ => exact .inr (publish_acknowledged h r hr)

/-- **The page's "old or new" is a corollary when the start is settled**: when every power loss at the start
would have left the same content. A start with nothing pending is such a start; the start after a kill
between requests 3 and 4 is not. -/
theorem publish_old_or_new (h : Fresh i st) {old} (hold : ∀ r ∈ st.after, r = old) (n) (hn : n ≤ 4) :
    ∀ r ∈ (publish i bs n st).after, r = old ∨ r = some bs :=
  fun r hr => (publish_keeps_history h n hn r hr).imp (hold r) id

end Publish

/-- A sync changes nothing for a reader: what it makes durable it takes out of the pending changes, and
changes to different objects commute. The page uses this without saying it. -/
theorem sync_view (x : Obj) (st : St) : (sync x st).view = st.view := by
  have comm : ∀ (d : Disk) (c c' : Change), c.obj ≠ c'.obj → app (app d c) c' = app (app d c') c := by
    intro d c c' h
    cases c <;> cases c' <;> simp_all [app, Change.obj]
    rename_i i b j b'
    funext k
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all
  have past : ∀ (Q : List Change) (c : Change) (d : Disk), (∀ c' ∈ Q, c'.obj ≠ c.obj) →
      apps (app d c) Q = app (apps d Q) c := by
    intro Q
    induction Q with
    | nil => intros; rfl
    | cons c' Q ih =>
      intro c d h
      show apps (app (app d c) c') Q = app (apps (app d c') Q) c
      rw [comm d c c' (fun e => h c' (List.mem_cons_self ..) e.symm)]
      exact ih c _ fun y hy => h y (List.mem_cons_of_mem _ hy)
  have all : ∀ (P : List Change) (d : Disk),
      apps (apps d (P.filter (isObj x))) (P.filter fun c => !isObj x c) = apps d P := by
    intro P
    induction P with
    | nil => intro d; rfl
    | cons c P ih =>
      intro d
      cases hc : isObj x c
      · simp only [List.filter_cons, hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        show apps (app (apps d _) c) _ = apps (app d c) P
        rw [← past, ih]
        intro c' hc'
        have h1 : c'.obj = x := by simpa [isObj] using (List.mem_filter.1 hc').2
        have h2 : c.obj ≠ x := by simpa [isObj] using hc
        rw [h1]; exact h2.symm
      · simp only [List.filter_cons, hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact ih (app d c)
  exact congrArg read (all st.P st.D)

/-! ### Wrong publishers against the page's claim -/

/-- Does nothing. -/
def idlePublisher : Nat → St → St := fun _ st => st
/-- Leaves out the last sync. -/
def noDirSync (i : Nat) (bs : List Nat) : Nat → St → St := fun n st => publish i bs (min n 3) st

/-- The claim of 5.7 for one call from a settled start, and its goal: old or new, at every point. -/
def PageClaim (p : Nat → St → St) (st : St) (old : Option (List Nat)) (new : List Nat) : Prop :=
  ∀ n, n ≤ 4 → (∀ r ∈ (p n st).after, r = old ∨ r = some new) ∧
    ((p n st).view = old ∨ (p n st).view = some new)

/-- **Countermodel: the claim of 5.7 accepts a publisher that publishes nothing**, and one that reports
success for a content that a power loss can take back. -/
theorem wrong_publishers_meet_page_claim :
    PageClaim idlePublisher startA (some [10]) [11] ∧ PageClaim (noDirSync 1 [11]) startA (some [10]) [11] := by
  constructor <;> intro n hn <;>
    (have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega) <;>
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `publish_acknowledged` as a requirement rejects both. -/
theorem wrong_publishers_rejected :
    (¬ ∀ r ∈ (idlePublisher 4 startA).after, r = some [11]) ∧
    (¬ ∀ r ∈ (noDirSync 1 [11] 4 startA).after, r = some [11]) := by decide

end Spec3.Durability
