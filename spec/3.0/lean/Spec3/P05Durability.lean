import Spec3.P05World
/-!
# Page 5: what a power loss keeps, and atomic publication

First the power rule in general, for changes that belong to any number of objects. Then publication in one
directory with two names, `tmp` and `dst`: the old claim with its countermodels, the law of one call, and at
the end the publishing kernel under the six rules of page 0, with a history.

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
  /-- the content of inode `i` is cut to nothing -/
  | cut (i : Nat)
  /-- the other way round: `tmp` names what `dst` named; `dst` is gone -/
  | back
  /-- `tmp` is gone -/
  | unlink
deriving DecidableEq

def Change.obj : Change → Obj
  | .byte i _ => .data i
  | .cut i => .data i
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
  | .cut i => { d with data := fun j => if j = i then [] else d.data j }
  | .back => { d with tmp := d.dst, dst := none }
  | .unlink => { d with tmp := none }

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
  cut : .cut i ∉ st.P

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

theorem apps_setData {i bs} (P : List Change) : ∀ (d : Disk), (∀ b, .byte i b ∉ P) → .cut i ∉ P →
    apps (setData d i bs) P = setData (apps d P) i bs := by
  induction P with
  | nil => intro d _ _; rfl
  | cons c P ih =>
    intro d h hc
    have hP : ∀ b, .byte i b ∉ P := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hP' : .cut i ∉ P := fun hb => hc (List.mem_cons_of_mem _ hb)
    have : app (setData d i bs) c = setData (app d c) i bs := by
      cases c with
      | byte j b =>
        have hj : i ≠ j := by rintro rfl; exact h b (List.mem_cons_self ..)
        simp only [app, setData, Disk.mk.injEq, true_and]
        funext k
        by_cases hk : k = j <;> by_cases hk' : k = i <;> simp_all
      | cut j =>
        have hj : i ≠ j := by rintro rfl; exact hc (List.mem_cons_self ..)
        simp only [app, setData, Disk.mk.injEq, true_and]
        funext k
        by_cases hk : k = j <;> by_cases hk' : k = i <;> simp_all
      | _ => rfl
    show apps (app (setData d i bs) c) P = _
    rw [this, ih _ hP hP']; rfl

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
    | cut j =>
      have : j ≠ i := by rintro rfl; exact h.cut hc
      simp [isObj, Change.obj, this]
    | _ => rfl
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
  have hkeep : ∀ (Q : List Change) (d : Disk), (∀ c ∈ Q, c.obj ≠ .dir ∧ (∀ b, c ≠ .byte i b) ∧ c ≠ .cut i) →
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
        have hj : i ≠ j := by rintro rfl; exact hc.2.1 b rfl
        refine (ih (app d (.byte j b)) hQ' hd).trans ?_
        simp [app, hj]
      | cut j =>
        have hj : i ≠ j := by rintro rfl; exact hc.2.2 rfl
        refine (ih (app d (.cut j)) hQ' hd).trans ?_
        simp [app, hj]
      | _ => exact absurd rfl hc.1
  rw [hkeep K]
  · rw [apps_append, apps_setData]
    · simp [apps, app, setData]
    · intro b hb; exact h.byte b (List.mem_filter.1 hb).1
    · intro hb; exact h.cut (List.mem_filter.1 hb).1
  · intro c hc
    have := List.mem_filter.1 (hs hc)
    exact ⟨by simpa [isObj] using this.2, fun b hb => h.byte b (hb ▸ this.1), fun hb => h.cut (hb ▸ this.1)⟩
  · rw [apps_append]; simp [apps, app]

/-- While the fresh file is filled, also when only a part of the bytes was written, a power loss leaves what it
could have left before. -/
theorem opening_keeps_history (h : Fresh i st) : ∀ r ∈ (publish i bs 1 st).after, r ∈ st.after := by
  intro r hr
  obtain ⟨K, hK, rfl⟩ := mem_after.1 hr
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
    have hb' : .cut i ∉ K1 := fun hb => h.cut (losses_sub h1 hb)
    obtain ⟨hm, _, hd⟩ := kept_old (bs := bs) h h1
    rw [apps_append, apps_setData _ _ hb hb']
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
  | 1, _ => exact .inl (opening_keeps_history h r hr)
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
    have hb' : .cut i ∉ K1 := fun hb => h.cut (losses_sub h1 hb)
    obtain ⟨hm, _, hd⟩ := kept_old (bs := bs) h h1
    show read (apps (setData st.D i bs) _) ∈ _ ∨ read (apps (setData st.D i bs) _) = _
    rw [apps_append, apps_setData _ _ hb hb']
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
    all_goals
      funext k
      (repeat' split) <;> simp_all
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

/-- Leaves out the sync of the data: create, rename, sync of the directory. -/
def noDataSync (i : Nat) (bs : List Nat) : Nat → St → St
  | 0, st => st
  | 1, st => request i bs 0 st
  | 2, st => request i bs 2 (request i bs 0 st)
  | _, st => request i bs 3 (request i bs 2 (request i bs 0 st))

/-- **Control: an assumption about the power loss hides that fault.** If a power loss kept everything, it would
leave what a reader sees, and that is old or new at every point. -/
theorem narrowed_power_hides_the_fault : ∀ n,
    (noDataSync 1 [11] n startA).view = some [10] ∨ (noDataSync 1 [11] n startA).view = some [11]
  | 0 | 1 | 2 => by decide
  | n + 3 => .inr (show (noDataSync 1 [11] 3 startA).view = some [11] by decide)

/-- The old first request. It writes to the **name** `tmp`: a file that stands there is cut and used again. -/
def writeByName (i : Nat) (bs : List Nat) (st : St) : St :=
  match (apps st.D st.P).tmp with
  | some j => ⟨st.D, st.P ++ .cut j :: bs.map (.byte j)⟩
  | none => request i bs 0 st

def byName (i : Nat) (bs : List Nat) : Nat → St → St
  | 0, st => st
  | n + 1, st => if n = 0 then writeByName i bs st else request i bs n (byName i bs n st)

/-- `dst` holds A durably, and an earlier start left a pending rename from `dst` to `tmp`. -/
def startRenamed : St := ⟨⟨none, some 0, fun i => if i = 0 then [10] else []⟩, [.back]⟩

/-- **Countermodel: the law of one call needs a fresh inode.** From that start the two names are one inode.
Before the call a power loss leaves A or no file. After the first request of the old kernel it can leave the
file of `dst` cut to nothing, or with a part of the new bytes. And no fresh inode was used. -/
theorem reused_name_breaks :
    (∀ r ∈ startRenamed.after, r = some [10] ∨ r = none) ∧
    some [] ∈ (byName 1 [11, 12] 1 startRenamed).after ∧ some [11] ∈ (byName 1 [11, 12] 1 startRenamed).after ∧
    ¬ Fresh 0 startRenamed := by
  refine ⟨by decide, by decide, by decide, fun h => h.dst rfl⟩

/-- A publisher of this section: the state after `n` requests, and the number of requests after which it says
that the value is published. -/
structure Publisher where
  run : Nat → St → St
  saysDone : Nat

/-- What a call may leave after each of its four requests: what it found or the new value, and only the new value once
it has said "done", **if it says so by then**. -/
def OneCallIfDone (p : Publisher) (st : St) (new : List Nat) : Prop :=
  (∀ n, n ≤ 4 → ∀ r ∈ (p.run n st).after, r ∈ st.after ∨ r = some new) ∧
  (∀ n, p.saysDone ≤ n → n ≤ 4 → ∀ r ∈ (p.run n st).after, r = some new)

/-- The law of one call, as `publish_keeps_history` and `publish_acknowledged` show it of the right kernel: it says
"done" within the four requests. -/
def OneCall (p : Publisher) (st : St) (new : List Nat) : Prop := p.saysDone ≤ 4 ∧ OneCallIfDone p st new

/-- **Control.** A publisher that does nothing, and would say "done" after five requests, meets the law in every
state and for every value, when the law does not say by when. -/
theorem idle_publisher_meets_one_call (st : St) (bs : List Nat) : OneCallIfDone ⟨idlePublisher, 5⟩ st bs :=
  ⟨fun _ _ _ hr => .inl hr, fun n h hn => absurd (Nat.le_trans h hn) (by decide)⟩

/-- **Rejected**: a publisher that says "done" beyond the requests that the law looks at, whatever else it does. -/
theorem late_publishers_rejected (p : Publisher) (st : St) (bs : List Nat) (h : 4 < p.saysDone) : ¬ OneCall p st bs :=
  fun hc => absurd hc.1 (Nat.not_le.2 h)

theorem publish_meets_one_call {i bs st} (h : Fresh i st) : OneCall ⟨publish i bs, 4⟩ st bs := by
  refine ⟨Nat.le_refl _, fun n hn => publish_keeps_history h n hn, fun n h4 hn => ?_⟩
  obtain rfl := Nat.le_antisymm hn h4
  exact publish_acknowledged h

/-- **The law of one call rejects** a publisher that does nothing, one that does nothing and never says "done", one
that leaves out the last sync, one that leaves out the sync of the data, one that says "done" before the last answer,
and one that writes by name. -/
theorem wrong_publishers_rejected :
    ¬ OneCall ⟨idlePublisher, 4⟩ startA [11] ∧
    ¬ OneCall ⟨idlePublisher, 5⟩ startA [11] ∧
    ¬ OneCall ⟨noDirSync 1 [11], 4⟩ startA [11] ∧
    ¬ OneCall ⟨noDataSync 1 [11], 4⟩ startA [11] ∧
    ¬ OneCall ⟨publish 1 [11], 3⟩ startA [11] ∧
    ¬ OneCall ⟨byName 1 [11, 12], 4⟩ startRenamed [11, 12] := by
  refine ⟨fun h => ?_, late_publishers_rejected _ _ _ (by decide), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.2.2 4 (by decide) (by decide)) (by decide)
  · exact absurd (h.2.2 4 (by decide) (by decide)) (by decide)
  · exact absurd (h.2.1 2 (by decide)) (by decide)
  · exact absurd (h.2.2 3 (by decide) (by decide)) (by decide)
  · exact absurd (h.2.1 1 (by decide)) (by decide)

/-! ## The publishing kernel under the six rules -/

open Spec3.Model

inductive Rq where
  /-- make `tmp` as a new file that did not exist, then write these bytes into it -/
  | writeNew (bs : List Nat)
  /-- what is left of `writeNew` once inode `i` exists; no kernel asks for it -/
  | fill (i : Nat) (rest : List Nat)
  | remove | syncTmp | rename | syncDir
deriving DecidableEq

inductive An where
  | done
  /-- `writeNew` only: the name `tmp` is taken, and nothing was changed -/
  | exists
  | failed
deriving DecidableEq

def St.tmp (st : St) : Option Nat := (apps st.D st.P).tmp
def St.add (st : St) (c : Change) : St := ⟨st.D, st.P ++ [c]⟩

/-- What a request does when it does not fail. Every byte of a file is a move of its own. -/
def effect (st : St) : Rq → St → An ⊕ Rq → Prop
  | .writeNew bs, st', o =>
      (st.tmp ≠ none ∧ st' = st ∧ o = .inl .exists) ∨
      (st.tmp = none ∧ ∃ i, Fresh i st ∧ st' = st.add (.create i) ∧ o = .inr (.fill i bs))
  | .fill _ [], st', o => st' = st ∧ o = .inl .done
  | .fill i (b :: bs), st', o => st' = st.add (.byte i b) ∧ o = .inr (.fill i bs)
  | .remove, st', o => st' = st.add .unlink ∧ o = .inl .done
  | .syncTmp, st', o => ∃ i, st.tmp = some i ∧ st' = sync (.data i) st ∧ o = .inl .done
  | .rename, st', o => st.tmp ≠ none ∧ st' = st.add .rename ∧ o = .inl .done
  | .syncDir, st', o => st' = sync .dir st ∧ o = .inl .done

/-- The storage model of one directory. Any request can fail at any of its moves, and a move that is reported
as failed may have happened. No other program writes `tmp` or `dst`: that is the one assumption. -/
def disk (start : St → Prop) : World St Rq An Empty where
  init := start
  sem := fun st e st' o => effect st e st' o ∨ (o = .inl .failed ∧ (st' = st ∨ ∃ o', effect st e st' o'))
  others := fun _ _ _ => False
  power := fun st st' => ∃ K ∈ keeps st.P, st' = ⟨apps st.D K, []⟩

/-- The same under the assumption that a request fails only when it can do nothing else. -/
def calm (start : St → Prop) : World St Rq An Empty :=
  { disk start with
    sem := fun st e st' o => effect st e st' o ∨ (o = .inl .failed ∧ st' = st ∧ ∀ st' o, ¬ effect st e st' o) }

inductive PS where
  | idle
  | opening (bs : List Nat) (again : Bool)
  | removing (bs : List Nat)
  | syncing (bs : List Nat)
  | renaming (bs : List Nat)
  | settling (bs : List Nat)
  | ended (ok : Bool)
deriving DecidableEq

/-- The publishing kernel, and after a publication it ends with `status`. A leftover `tmp` is removed, once; every
failure ends it with status 1. -/
def publisherEnding (status : Nat) : Kernel PS (List Nat) Rq An Empty where
  s0 := .idle
  step := fun s i => some <| match s, i with
    | _, .start bs => (.opening bs false, .do (.writeNew bs))
    | .opening bs _, .answer .done => (.syncing bs, .do .syncTmp)
    | .opening bs false, .answer .exists => (.removing bs, .do .remove)
    | .removing bs, .answer .done => (.opening bs true, .do (.writeNew bs))
    | .syncing bs, .answer .done => (.renaming bs, .do .rename)
    | .renaming bs, .answer .done => (.settling bs, .do .syncDir)
    | .settling _, .answer .done => (.ended true, .exit status)
    | _, _ => (.ended false, .exit 1)

/-- The publishing kernel: after a publication it ends with status 0. -/
abbrev publisher := publisherEnding 0

/-- **Wrong**: it publishes, and then says that it failed. -/
abbrev alwaysFails := publisherEnding 1

/-- What is remembered: every value ever asked for, and the last acknowledged one with those asked for since. -/
structure Asked where
  asked : List (Option (List Nat))
  since : List (Option (List Nat))
  now : Option (List Nat)

/-- At first, every content that a power loss can leave of the starting state counts as asked for. -/
def publications : Fold St Asked (List Nat) Rq An Empty where
  first := fun st => ⟨st.after, st.after, none⟩
  told := fun h i r =>
    let h := match i with
      | .start bs => ⟨some bs :: h.asked, some bs :: h.since, some bs⟩
      | _ => h
    match r with
    | .exit 0 => { h with since := [h.now] }
    | _ => h

/-- The history as it was first written. Success in the same step in which the command was taken is not seen. -/
def publicationsAsWritten : Fold St Asked (List Nat) Rq An Empty :=
  { publications with told := fun h i r => match i, r with
      | .start bs, _ => ⟨some bs :: h.asked, some bs :: h.since, some bs⟩
      | _, .exit 0 => { h with since := [h.now] }
      | _, _ => h }

/-- **The promise of publication**, P1 to P3. Contents are whole values, so "one of these" excludes a mixture. -/
structure Promise (st : St) (h : Asked) : Prop where
  /-- P1: what a reader sees was asked for -/
  seen : st.view ∈ h.asked
  /-- P2: what is durable was asked for -/
  durable : read st.D ∈ h.asked
  /-- P3: what is durable, and whatever a power loss can leave, is the last acknowledged value or a later one -/
  since : read st.D ∈ h.since ∧ ∀ r ∈ st.after, r ∈ h.since

theorem view_mem_after (st : St) : st.view ∈ st.after := mem_after.2 ⟨st.P, all_kept _ _, rfl⟩
theorem durable_mem_after (st : St) : read st.D ∈ st.after := mem_after.2 ⟨[], none_kept _ _, rfl⟩

theorem after_power {st : St} {K} (hK : K ∈ keeps st.P) : ∀ r ∈ St.after ⟨apps st.D K, []⟩, r ∈ st.after := by
  intro r hr
  simp only [St.after, keeps, losses, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  exact mem_after.2 ⟨K, hK, rfl⟩

/-- Removing `tmp` changes nothing that a power loss can leave under `dst`. -/
theorem after_unlink (st : St) : ∀ r ∈ (st.add .unlink).after, r ∈ st.after := by
  intro r hr
  obtain ⟨K, hK, rfl⟩ := mem_after.1 hr
  obtain ⟨K1, K2, B', rfl, h1, h2⟩ := losses_append hK
  have : K2 = [] ∨ K2 = [.unlink] := by
    simp only [losses, List.mem_append] at h2
    rcases h2 with h2 | h2
    · split at h2 <;> simp_all
    · simp_all
  show read (apps st.D (K1 ++ K2)) ∈ _
  rw [apps_append]
  rcases this with rfl | rfl <;> exact mem_after.2 ⟨K1, h1, rfl⟩

theorem tmp_opened {i bs st} : (publish i bs 1 st).tmp = some i := by
  show (apps st.D (st.P ++ .create i :: bs.map (.byte i))).tmp = _
  rw [apps_append]
  show (apps (app _ _) _).tmp = _
  rw [apps_bytes]; rfl

/-- Where a call is. `st0` is the state in which the temporary file is opened; it follows from the answer to
`writeNew`, and from nothing else, that the inode is fresh in it. -/
inductive Stage (bs : List Nat) (st0 : St) : PS → St → Pend Rq Empty → List (Inp (List Nat) An Empty) → Prop where
  | create (a) : Stage bs st0 (.opening bs a) st0 (.busy (.writeNew bs)) []
  | fill (a) {i pre rest} : Fresh i st0 → bs = pre ++ rest →
      Stage bs st0 (.opening bs a) (publish i pre 1 st0) (.busy (.fill i rest)) []
  | opened (a) {i} : Fresh i st0 → Stage bs st0 (.opening bs a) (publish i bs 1 st0) (.idle []) [.answer .done]
  | taken (a) : Stage bs st0 (.opening bs a) st0 (.idle []) [.answer .exists]
  | remove : Stage bs st0 (.removing bs) st0 (.busy .remove) []
  | removed : Stage bs st0 (.removing bs) st0 (.idle []) [.answer .done]
  | sync {i} : Fresh i st0 → Stage bs st0 (.syncing bs) (publish i bs 1 st0) (.busy .syncTmp) []
  | synced {i} : Fresh i st0 → Stage bs st0 (.syncing bs) (publish i bs 2 st0) (.idle []) [.answer .done]
  | rename {i} : Fresh i st0 → Stage bs st0 (.renaming bs) (publish i bs 2 st0) (.busy .rename) []
  | renamed {i} : Fresh i st0 → Stage bs st0 (.renaming bs) (publish i bs 3 st0) (.idle []) [.answer .done]
  | settle {i} : Fresh i st0 → Stage bs st0 (.settling bs) (publish i bs 3 st0) (.busy .syncDir) []
  | settled {i} : Fresh i st0 → Stage bs st0 (.settling bs) (publish i bs 4 st0) (.idle []) [.answer .done]
  | failed (s st) : Stage bs st0 s st (.idle []) [.answer .failed]

/-- The invariant that is carried through the rules. -/
structure Going (c : Cfg PS St (List Nat) Rq An Empty) (h : Asked) : Prop where
  sub : ∀ r ∈ h.since, r ∈ h.asked
  after : ∀ r ∈ c.w.after, r ∈ h.since
  stage : c.p.Off ∨ (∃ bs, (∃ l, c.p = .idle l) ∧ c.q = [.start bs]) ∨
    ∃ bs st0, h.now = some bs ∧ some bs ∈ h.since ∧ (∀ r ∈ st0.after, r ∈ h.since) ∧ Stage bs st0 c.s c.w c.p c.q

theorem going_kernel {z s w l i q h s' r} (g : Going ⟨s, w, .idle l, i :: q⟩ h) (hk : (publisherEnding z).step s i = some (s', r)) :
    Going (Model.after s' w r q) (publications.told h i r) := by
  obtain ⟨hsub, haft, hst⟩ := g
  rcases hst with hst | ⟨bs, _, hst⟩ | ⟨bs, st0, hn, hb, h0, hst⟩
  · cases hst
  · cases hst; cases hk
    refine ⟨?_, fun r hr => List.mem_cons_of_mem _ (haft r hr), .inr (.inr ⟨bs, w, rfl, List.mem_cons_self .., ?_, .create _⟩)⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub r hr)
    · exact fun r hr => List.mem_cons_of_mem _ (haft r hr)
  · cases hst with
    | opened a hf => cases hk; exact ⟨hsub, haft, .inr (.inr ⟨bs, st0, hn, hb, h0, .sync hf⟩)⟩
    | taken a =>
      cases a
      · cases hk; exact ⟨hsub, haft, .inr (.inr ⟨bs, w, hn, hb, h0, .remove⟩)⟩
      · cases hk; exact ⟨hsub, haft, .inl trivial⟩
    | removed => cases hk; exact ⟨hsub, haft, .inr (.inr ⟨bs, w, hn, hb, h0, .create _⟩)⟩
    | synced hf => cases hk; exact ⟨hsub, haft, .inr (.inr ⟨bs, st0, hn, hb, h0, .rename hf⟩)⟩
    | renamed hf => cases hk; exact ⟨hsub, haft, .inr (.inr ⟨bs, st0, hn, hb, h0, .settle hf⟩)⟩
    | settled hf =>
      cases hk
      cases z with
      | succ => exact ⟨hsub, haft, .inl trivial⟩
      | zero =>
        refine ⟨fun r hr => ?_, fun r hr => ?_, .inl trivial⟩
        · obtain rfl := List.mem_singleton.1 hr; rw [hn]; exact hsub _ hb
        · rw [publish_acknowledged hf r hr, ← hn]; exact List.mem_singleton.2 rfl
    | failed =>
      have : (publisherEnding z).step s (.answer .failed) = some (.ended false, .exit 1) := by
        cases s <;> first | rfl | (rename_i a; cases a <;> rfl)
      rw [this] at hk; cases hk
      exact ⟨hsub, haft, .inl trivial⟩

theorem going_effect {s w e h w' o} (g : Going ⟨s, w, .busy e, []⟩ h) (he : effect w e w' o) :
    Going (landed s w' o []) h := by
  obtain ⟨hsub, _, hst⟩ := g
  rcases hst with hst | ⟨bs, ⟨_, hst⟩, _⟩ | ⟨bs, st0, hn, hb, h0, hst⟩
  · cases hst
  · cases hst
  · have law : ∀ {i}, Fresh i st0 → ∀ n, n ≤ 4 → ∀ r ∈ (publish i bs n st0).after, r ∈ h.since := by
      intro i hf n hn r hr
      rcases publish_keeps_history hf n hn r hr with h | rfl
      · exact h0 r h
      · exact hb
    have mk : ∀ {s w p q} (st0), (∀ r ∈ st0.after, r ∈ h.since) → (∀ r ∈ w.after, r ∈ h.since) →
        Stage bs st0 s w p q → Going ⟨s, w, p, q⟩ h :=
      fun st0 h0 ha hs => ⟨hsub, ha, .inr (.inr ⟨bs, st0, hn, hb, h0, hs⟩)⟩
    cases hst with
    | create a =>
      rcases he with ⟨_, rfl, rfl⟩ | ⟨_, i, hf, rfl, rfl⟩
      · exact mk _ h0 h0 (.taken a)
      · exact mk _ h0 (fun r hr => h0 r (opening_keeps_history (bs := []) hf r hr)) (.fill a (pre := []) hf rfl)
    | @fill a i pre rest hf hbs =>
      cases rest with
      | nil =>
        obtain ⟨rfl, rfl⟩ := he
        simp only [List.append_nil] at hbs; subst hbs
        exact mk _ h0 (law hf 1 (by decide)) (.opened a hf)
      | cons b rest =>
        obtain ⟨rfl, rfl⟩ := he
        have : (publish i pre 1 st0).add (.byte i b) = publish i (pre ++ [b]) 1 st0 := by
          simp [St.add, publish, request]
        show Going (landed _ ((publish i pre 1 st0).add (.byte i b)) _ []) h
        rw [this]
        exact mk _ h0 (fun r hr => h0 r (opening_keeps_history hf r hr)) (.fill a hf (by simp [hbs]))
    | remove =>
      obtain ⟨rfl, rfl⟩ := he
      have := fun r hr => h0 r (after_unlink _ r hr)
      exact mk _ this this .removed
    | @sync i hf =>
      obtain ⟨j, hj, rfl, rfl⟩ := he
      have hj : (publish i bs 1 st0).tmp = some j := hj
      rw [tmp_opened] at hj; cases hj
      exact mk _ h0 (law hf 2 (by decide)) (.synced hf)
    | rename hf => obtain ⟨_, rfl, rfl⟩ := he; exact mk _ h0 (law hf 3 (by decide)) (.renamed hf)
    | settle hf => obtain ⟨rfl, rfl⟩ := he; exact mk _ h0 (law hf 4 (by decide)) (.settled hf)

theorem going_step {z start r p p'} (g : Going p.1 p.2) (hs : StepH whenRunning (publisherEnding z) (disk start) publications r p p') :
    Going p'.1 p'.2 := by
  cases hs with
  | kernel w q h hk => exact going_kernel g hk
  | keep h hn hs =>
    cases hs with
    | start s w c => exact ⟨g.sub, g.after, .inr (.inl ⟨c, ⟨_, rfl⟩, rfl⟩)⟩
    | kernel => exact absurd rfl hn
    | @perform w e w' o s q he =>
      have hq : q = [] := by
        rcases g.stage with h | ⟨_, ⟨_, h⟩, _⟩ | ⟨_, _, _, _, _, h⟩
        · cases h
        · cases h
        · cases h <;> rfl
      subst hq
      rcases he with he | ⟨rfl, he⟩
      · exact going_effect g he
      · have ha : ∀ r ∈ w'.after, r ∈ h.since := by
          rcases he with rfl | ⟨o', he⟩
          · exact g.after
          · have := (going_effect g he).after
            cases o' <;> exact this
        rcases g.stage with h | ⟨_, ⟨_, h⟩, _⟩ | ⟨bs, st0, hn, hb, h0, _⟩
        · cases h
        · cases h
        · exact ⟨g.sub, ha, .inr (.inr ⟨bs, st0, hn, hb, h0, .failed _ _⟩)⟩
    | others _ _ _ h => exact h.elim
    | kill => exact ⟨g.sub, g.after, .inl trivial⟩
    | power s p q h =>
      obtain ⟨K, hK, rfl⟩ := h
      exact ⟨g.sub, fun r hr => g.after r (after_power hK r hr), .inl trivial⟩

/-- P1 to P3, whatever status the kernel ends with after a publication. -/
theorem history_invariant_ending (z : Nat) (start : St → Prop) :
    InvariantH whenRunning (publisherEnding z) (disk start) publications (fun c h => Promise c.w h) := by
  intro c h hr
  have : ∀ p, ReachH whenRunning (publisherEnding z) (disk start) publications p → Going p.1 p.2 := by
    intro p hp
    induction hp with
    | init h0 => exact ⟨fun _ h => h, fun _ h => h, .inl trivial⟩
    | step _ hs ih => exact going_step ih hs
  have g := this _ hr
  exact ⟨g.sub _ (g.after _ (view_mem_after _)), g.sub _ (g.after _ (durable_mem_after _)),
    g.after _ (durable_mem_after _), g.after⟩

/-- **P1 to P3 hold in every reachable configuration**, from every starting state of the directory, with every
request able to fail, kills and power losses at every point, and any publication after them. They follow from
the law of one call. -/
theorem history_invariant (start : St → Prop) :
    InvariantH whenRunning publisher (disk start) publications (fun c h => Promise c.w h) := history_invariant_ending 0 start

/-! ### P4: the goal -/

/-- **P4**: the process ended with status 0, which is what its caller sees, and only the new content can be found, now
and after a power loss. -/
def Published (bs : List Nat) (c : Cfg PS St (List Nat) Rq An Empty) : Prop :=
  c.p = .off (some 0) ∧ ∀ r ∈ c.w.after, r = some bs

/-- P4 as it was first written. It asks the kernel's own state for the success, and nobody outside sees that. -/
def PublishedInside (bs : List Nat) (c : Cfg PS St (List Nat) Rq An Empty) : Prop :=
  c.p.Off ∧ c.s = .ended true ∧ ∀ r ∈ c.w.after, r = some bs

/-- What a publication ends in, for a kernel that then ends with status `z`. -/
def Settled (z : Nat) (bs : List Nat) (c : Cfg PS St (List Nat) Rq An Empty) : Prop :=
  c.p = .off (some z) ∧ c.s = .ended true ∧ ∀ r ∈ c.w.after, r = some bs

theorem Settled.quiescent {z bs c} (h : Settled z bs c) : Quiescent c := .inl (by rw [h.1]; trivial)
theorem Published.quiescent {bs c} (h : Published bs c) : Quiescent c := .inl (by rw [h.1]; trivial)

theorem filled {𝒲 : World St Rq An Empty} (h : ∀ st e st' o, effect st e st' o → 𝒲.sem st e st' o) (i : Nat) :
    ∀ bs st, ∃ st', Answers 𝒲 st (.fill i bs) st' .done
  | [], st => ⟨st, .now (h _ _ _ _ ⟨rfl, rfl⟩)⟩
  | _ :: bs, _ => (filled h i bs _).imp fun _ ha => .later (h _ _ _ _ ⟨rfl, rfl⟩) ha

/-- The disk, and what it calls a failure: its answer `failed`, and no other. -/
def tellingDisk (start : St → Prop) : Telling St Rq An Empty where
  toWorld := disk start
  failed := (· = .failed)
  succeeds := fun e => by
    have tmp : (startA.add (.create 1)).tmp = some 1 := rfl
    cases e with
    | writeNew bs => exact ⟨_, _, .exists, .now (.inl (.inl ⟨by rw [tmp]; simp, rfl, rfl⟩)), fun h => nomatch h⟩
    | fill i bs =>
      obtain ⟨st', h⟩ := filled (𝒲 := disk start) (fun _ _ _ _ h => .inl h) i bs startA
      exact ⟨_, _, _, h, fun h => nomatch h⟩
    | remove => exact ⟨startA, _, .done, .now (.inl ⟨rfl, rfl⟩), fun h => nomatch h⟩
    | syncTmp => exact ⟨_, _, .done, .now (.inl ⟨1, tmp, rfl, rfl⟩), fun h => nomatch h⟩
    | rename => exact ⟨_, _, .done, .now (.inl ⟨by rw [tmp]; simp, rfl, rfl⟩), fun h => nomatch h⟩
    | syncDir => exact ⟨startA, _, .done, .now (.inl ⟨rfl, rfl⟩), fun h => nomatch h⟩

/-- "A request fails only when it can do nothing else" is an assumption in the sense of `Assumes`. -/
theorem calm_is_an_assumption {start : St → Prop} (h : ∃ st, start st) :
    Assumes (calm start) (tellingDisk start) where
  init := fun _ h => h
  init_ne := h
  others := fun _ _ _ h => h
  sem := fun _ _ _ _ h => h.imp id fun ⟨h1, h2, _⟩ => ⟨h1, .inl h2⟩
  sem_keeps := fun _ _ _ _ h hn => h.elim .inl fun h => absurd rfl (hn _ h.1)
  answers := fun st e => by
    by_cases h : ∃ st' o, effect st e st' o
    · obtain ⟨st', o, h⟩ := h
      cases o with
      | inl a => exact ⟨st', a, .now (.inl h)⟩
      | inr e' =>
        have : ∃ i bs, e' = .fill i bs := by
          cases e with
          | writeNew bs => rcases h with ⟨_, _, h⟩ | ⟨_, i, _, _, h⟩ <;> cases h; exact ⟨_, _, rfl⟩
          | fill i bs => cases bs with | nil => cases h.2 | cons b bs => cases h.2; exact ⟨_, _, rfl⟩
          | remove => cases h.2
          | syncTmp => obtain ⟨_, _, _, h⟩ := h; cases h
          | rename => cases h.2.2
          | syncDir => cases h.2
        obtain ⟨i, bs, rfl⟩ := this
        obtain ⟨_, ha⟩ := filled (𝒲 := calm start) (fun _ _ _ _ h => .inl h) i bs st'
        exact ⟨_, _, .later (.inl h) ha⟩
    · exact ⟨st, _, .now (.inr ⟨rfl, rfl, fun st' o h' => h ⟨st', o, h'⟩⟩)⟩
  power := fun _ _ => Iff.rfl

theorem calm_step {z start s st e n st1 o1} {done : Cfg PS St (List Nat) Rq An Empty → Prop} (h1 : effect st e st1 o1)
    (h : ∀ st' o, effect st e st' o → EndsIn (publisherEnding z) (calm start) done n (landed s st' o [])) :
    EndsIn (publisherEnding z) (calm start) done (n + 1) ⟨s, st, .busy e, []⟩ := by
  refine .inr ⟨⟨_, quiet_busy.2 ⟨_, _, .inl h1, rfl⟩⟩, fun c hc => ?_⟩
  obtain ⟨st', o, h2, rfl⟩ := quiet_busy.1 hc
  rcases h2 with h2 | ⟨_, _, h2⟩
  · exact h _ _ h2
  · exact absurd h1 (h2 _ _)

theorem calm_kernel {z start s st i n s' r} {done : Cfg PS St (List Nat) Rq An Empty → Prop}
    (hk : (publisherEnding z).step s i = some (s', r)) (h : EndsIn (publisherEnding z) (calm start) done n (Model.after s' st r [])) :
    EndsIn (publisherEnding z) (calm start) done (n + 1) ⟨s, st, .idle [], [i]⟩ := by
  refine .inr ⟨quiet_kernel hk, fun c hc => ?_⟩
  rw [quiet_idle_eq hk hc]; exact h

theorem published_from_open {z start st0 i bs a} (hf : Fresh i st0) :
    EndsIn (publisherEnding z) (calm start) (Settled z bs) 7 ⟨.opening bs a, publish i bs 1 st0, .idle [], [.answer .done]⟩ := by
  refine calm_kernel (s' := .syncing bs) rfl (calm_step (st1 := publish i bs 2 st0) ⟨i, tmp_opened, rfl, rfl⟩ ?_)
  rintro _ _ ⟨j, hj, rfl, rfl⟩
  rw [tmp_opened] at hj; cases hj
  have h2 : (publish i bs 2 st0).tmp ≠ none := by
    rw [publish2 hf]; show (apps _ (_ ++ [_])).tmp ≠ none
    rw [apps_append]; exact fun h => nomatch h
  refine calm_kernel (s' := .renaming bs) rfl (calm_step (st1 := publish i bs 3 st0) ⟨h2, rfl, rfl⟩ ?_)
  rintro _ _ ⟨_, rfl, rfl⟩
  refine calm_kernel (s' := .settling bs) rfl (calm_step (st1 := publish i bs 4 st0) ⟨rfl, rfl⟩ ?_)
  rintro _ _ ⟨rfl, rfl⟩
  exact calm_kernel (s' := .ended true) (r := .exit z) (n := 0) rfl ⟨rfl, rfl, publish_acknowledged hf⟩

theorem published_from_fill {z start st0 i bs a} (hf : Fresh i st0) : ∀ rest pre, bs = pre ++ rest →
    EndsIn (publisherEnding z) (calm start) (Settled z bs) (rest.length + 8)
      ⟨.opening bs a, publish i pre 1 st0, .busy (.fill i rest), []⟩ := by
  intro rest
  induction rest with
  | nil =>
    intro pre h
    simp only [List.append_nil] at h; subst h
    refine calm_step (st1 := publish i bs 1 st0) ⟨rfl, rfl⟩ ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact endsIn_mono (published_from_open hf) (by simp)
  | cons b rest ih =>
    intro pre h
    have e : (publish i pre 1 st0).add (.byte i b) = publish i (pre ++ [b]) 1 st0 := by simp [St.add, publish, request]
    refine calm_step (n := rest.length + 8) ⟨rfl, rfl⟩ ?_
    rintro _ _ ⟨rfl, rfl⟩
    rw [e]; exact ih _ (by simp [h])

theorem published_from_create {z start st bs a} (room : ∃ i, Fresh i st) (ht : st.tmp = none) :
    EndsIn (publisherEnding z) (calm start) (Settled z bs) (bs.length + 9) ⟨.opening bs a, st, .busy (.writeNew bs), []⟩ := by
  obtain ⟨i, hi⟩ := room
  refine calm_step (.inr ⟨ht, i, hi, rfl, rfl⟩) ?_
  rintro _ _ (⟨h, _⟩ | ⟨_, j, hj, rfl, rfl⟩)
  · exact absurd ht h
  · exact published_from_fill hj bs [] rfl

theorem publication_goal_ending {z : Nat} {start : St → Prop} {c : Cfg PS St (List Nat) Rq An Empty} (room : ∃ i, Fresh i c.w)
    (bs : List Nat) :
    EndsIn (publisherEnding z) (calm start) (Settled z bs) (bs.length + 14) (given (publisherEnding z) c (.start bs)) := by
  refine calm_kernel (s' := .opening bs false) (r := .do (.writeNew bs)) (n := bs.length + 13) rfl ?_
  by_cases ht : c.w.tmp = none
  · exact endsIn_mono (published_from_create room ht) (by omega)
  · refine calm_step (n := bs.length + 12) (.inl ⟨ht, rfl, rfl⟩) ?_
    rintro _ _ (⟨_, rfl, rfl⟩ | ⟨h, _⟩)
    · refine calm_kernel (s' := .removing bs) (n := bs.length + 11) rfl (calm_step (n := bs.length + 10) ⟨rfl, rfl⟩ ?_)
      rintro _ _ ⟨rfl, rfl⟩
      refine calm_kernel (s' := .opening bs true) (n := bs.length + 9) rfl (published_from_create ?_ ?_)
      · obtain ⟨i, h⟩ := room
        exact ⟨i, h.tmp, h.dst, h.empty, by simp [St.add, h.create], by simp [St.add, h.byte], by simp [St.add, h.cut]⟩
      · show (apps _ (_ ++ [_])).tmp = none
        rw [apps_append]; rfl
    · exact absurd h ht

/-- **P4 holds** from every state that earlier commands, kills and power losses left, also with a leftover
`tmp`: if a request fails only when it must, and there is room for one more file, the kernel ends within
`length + 14` steps, with success and with the new content durable. -/
theorem publication_goal {start : St → Prop} {c : Cfg PS St (List Nat) Rq An Empty} (room : ∃ i, Fresh i c.w)
    (bs : List Nat) :
    EndsIn publisher (calm start) (Published bs) (bs.length + 14) (given publisher c (.start bs)) :=
  endsIn_imp (fun _ h => ⟨h.1, h.2.2⟩) _ _ (publication_goal_ending room bs)

/-- **Control: a publisher that always says it failed** meets P1 to P3, and P4 as it was first written. It never ends
with status 0. -/
theorem always_failing_publisher_accepted :
    (∀ start, InvariantH whenRunning alwaysFails (disk start) publications (fun c h => Promise c.w h)) ∧
    (∀ start c bs, (∃ i, Fresh i c.w) →
      EndsIn alwaysFails (calm start) (PublishedInside bs) (bs.length + 14) (given alwaysFails c (.start bs))) ∧
    ∀ s i s', alwaysFails.step s i ≠ some (s', .exit 0) := by
  refine ⟨history_invariant_ending 1, fun _ _ bs room => endsIn_imp (fun _ h => ⟨by rw [h.1]; trivial, h.2⟩) _ _
    (publication_goal_ending room bs), fun s i s' h => ?_⟩
  simp only [publisherEnding, Option.some.injEq] at h
  split at h <;> cases h

theorem startA_has_room : ∃ i, Fresh i startA := ⟨1, by constructor <;> simp [startA]⟩

/-- **P4 rejects it**, whatever the value and the bound, and it rejects the kernel that does nothing. -/
theorem wrong_kernels_miss_the_goal :
    (∀ bs n, ¬ EndsIn alwaysFails (calm (· = startA)) (Published bs) n ⟨.idle, startA, .idle [], [.start bs]⟩) ∧
    ∀ bs n, ¬ EndsIn (ignoring .idle) (calm (· = startA)) (Published bs) n ⟨.idle, startA, .idle [], [.start bs]⟩ := by
  constructor <;> intro bs n h
  · have h1 := publication_goal_ending (z := 1) (start := (· = startA)) (c := ⟨.idle, startA, .off none, []⟩) startA_has_room bs
    obtain ⟨c, h1, h2⟩ := endsIn_both (fun _ h => h.quiescent) (fun _ h => h.quiescent) _ _ _ h1 h
    have := h1.1.symm.trans h2.1
    cases this
  · have h1 : EndsIn (ignoring PS.idle) (calm (· = startA)) Waiting 1 ⟨.idle, startA, .idle [], [.start bs]⟩ :=
      .inr ⟨quiet_kernel rfl, fun c hc => by rw [quiet_idle_eq rfl hc]; exact waiting_idle⟩
    obtain ⟨c, ⟨⟨_, h1⟩, _⟩, h2⟩ := endsIn_both (fun _ h => .inr h) (fun _ h => h.quiescent) _ _ _ h1 h
    have := h1.symm.trans h2.1
    cases this

/-- **P4 is not free**: the kernel that does nothing misses it. -/
theorem publication_goal_not_free : NotFree whenRunning PS.idle (calm (· = startA))
    (fun _ i c' => match i with | .start bs => Published bs c' | _ => True) ⟨.idle, startA, .off none, []⟩ (.start [11]) := by
  refine ⟨.init rfl, trivial, fun h => ?_⟩
  cases h.1

/-! ### A kernel that says "done" at once -/

/-- **Wrong**: ends with status 0 when it is told its command, and does nothing. -/
def saysDoneAtOnce : Kernel PS (List Nat) Rq An Empty := ⟨.idle, fun s _ => some (s, .exit 0)⟩

/-- **Control.** P1 to P3 accept it when the history does not see that success. -/
theorem done_at_once_accepted (start : St → Prop) :
    InvariantH whenRunning saysDoneAtOnce (disk start) publicationsAsWritten (fun c h => Promise c.w h) := by
  have inv : InvariantH whenRunning saysDoneAtOnce (disk start) publicationsAsWritten fun c h =>
      ((∀ r ∈ h.since, r ∈ h.asked) ∧ ∀ r ∈ c.w.after, r ∈ h.since) ∧
        (c.p.Off ∨ (∃ l, c.p = .idle l) ∧ ∃ bs, c.q = [.start bs]) := by
    refine w2_history (fun _ _ => ⟨⟨fun _ h => h, fun _ h => h⟩, .inl trivial⟩) ?_
    rintro r ⟨s, w, p, q⟩ h c' h' ⟨ih, hp⟩ hs
    cases hs with
    | kernel _ q _ hk =>
      rcases hp with hp | ⟨_, bs, hq⟩
      · exact hp.elim
      · cases hq; cases hk
        refine ⟨⟨fun r hr => ?_, fun r hr => List.mem_cons_of_mem _ (ih.2 r hr)⟩, .inl trivial⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.1 r hr)
    | keep _ hn hs =>
      cases hs with
      | start => exact ⟨ih, .inr ⟨⟨_, rfl⟩, _, rfl⟩⟩
      | kernel => exact absurd rfl hn
      | perform =>
        rcases hp with hp | ⟨⟨_, hp⟩, _⟩
        · exact hp.elim
        · cases hp
      | others _ _ _ h => exact h.elim
      | kill => exact ⟨ih, .inl trivial⟩
      | power _ _ _ h =>
        obtain ⟨K, hK, rfl⟩ := h
        exact ⟨⟨ih.1, fun r hr => ih.2 r (after_power hK r hr)⟩, .inl trivial⟩
  intro c h hr
  obtain ⟨⟨h1, h2⟩, _⟩ := inv c h hr
  exact ⟨h1 _ (h2 _ (view_mem_after _)), h1 _ (h2 _ (durable_mem_after _)), h2 _ (durable_mem_after _), h2⟩

/-- **The promise rejects it**: P3 breaks as soon as it has said "done". -/
theorem done_at_once_rejected :
    ¬ InvariantH whenRunning saysDoneAtOnce (disk (· = startA)) publications (fun c h => Promise c.w h) := by
  intro hi
  have r0 : ReachH whenRunning saysDoneAtOnce (disk (· = startA)) publications (⟨.idle, startA, .off none, []⟩, _) := .init rfl
  have r1 := ReachH.step r0 (.keep _ (by decide) (.start _ _ [11]))
  have r2 := ReachH.step r1 (.kernel _ _ _ rfl)
  exact absurd (hi _ _ r2).since.1 (by decide)

/-! ### What a reported failure says -/

/-- **A reported failure does not mean "the old content".** From A, publishing B: the rename happened and was
reported as failed. The kernel ended with status 1, a reader sees B, and a power loss can leave A or B. So P1 to
P3 are all that holds after a failure. -/
theorem failure_may_have_published :
    ∃ c h, ReachH whenRunning publisher (disk (· = startA)) publications (c, h) ∧ c.p = .off (some 1) ∧
      c.w.view = some [11] ∧ some [10] ∈ c.w.after ∧ some [11] ∈ c.w.after := by
  let w1 := startA.add (.create 1)
  let w2 := w1.add (.byte 1 11)
  let w3 := sync (.data 1) w2
  have hf : Fresh 1 startA := by constructor <;> simp [startA]
  have r0 : ReachH whenRunning publisher (disk (· = startA)) publications (⟨.idle, startA, .off none, []⟩, _) := .init rfl
  have r1 := ReachH.step r0 (.keep _ (by decide) (.start _ _ [11]))
  have r2 := ReachH.step r1 (.kernel _ _ _ rfl)
  have r3 := ReachH.step r2 (.keep _ (by decide)
    (.perform (w' := w1) (o := .inr (.fill 1 [11])) _ _ (.inl (.inr ⟨rfl, 1, hf, rfl, rfl⟩))))
  have r4 := ReachH.step r3 (.keep _ (by decide) (.perform (w' := w2) (o := .inr (.fill 1 [])) _ _ (.inl ⟨rfl, rfl⟩)))
  have r5 := ReachH.step r4 (.keep _ (by decide) (.perform (w' := w2) (o := .inl .done) _ _ (.inl ⟨rfl, rfl⟩)))
  have r6 := ReachH.step r5 (.kernel _ _ _ rfl)
  have r7 := ReachH.step r6 (.keep _ (by decide)
    (.perform (w' := w3) (o := .inl .done) _ _ (.inl ⟨1, rfl, rfl, rfl⟩)))
  have r8 := ReachH.step r7 (.kernel _ _ _ rfl)
  have r9 := ReachH.step r8 (.keep _ (by decide) (.perform (w' := w3.add .rename) (o := .inl .failed) _ _
    (.inr ⟨rfl, .inr ⟨.inl .done, by decide, rfl, rfl⟩⟩)))
  exact ⟨_, _, .step r9 (.kernel _ _ _ rfl), rfl, by decide, by decide, by decide⟩

/-! ## Directories inside each other

A file at depth `n` is found through `n` entries: number `i` is an entry of directory `i`, which is the parent of
directory `i + 1`. Each is a change to the entries of its parent. -/

/-- The entries on the way to the file, all just made, that are still pending when the directories in `synced` were
synced. -/
def pendingPath (n : Nat) (synced : Nat → Bool) : List Nat := (List.range n).filter fun i => !synced i

/-- **A file is durable when every directory on the way to it was synced, and only then.** So the request that
makes a directory syncs the entries of the parent, and syncing the entries of the new directory is no
substitute. -/
theorem path_needs_every_parent (n : Nat) (synced : Nat → Bool) :
    (∀ K ∈ losses (fun i => [i]) [] (pendingPath n synced), ∀ i, i < n → synced i = true ∨ i ∈ K) ↔
      ∀ i, i < n → synced i = true := by
  refine ⟨fun h i hi => ?_, fun h K _ i hi => .inl (h i hi)⟩
  have := h [] (none_kept _ _) i hi
  simpa using this

end Spec3.Durability
