#!/usr/bin/env bash
# Plants faults in Lean sources, runs Lean on them, and expects the pages to be red. It works in a copy of the tree, on
# a theorem of its own, so that it does not depend on what the modules of the project state.
set -euo pipefail
cd "$(dirname "$0")/.."
repo=$(cd ../../.. && pwd)
work=$repo/target/spec-pages/lean-faults
rm -rf "$work"
mkdir -p "$work/docs" "$work/spec/3.0"
cp -r "$repo"/docs/architecture "$repo"/docs/wiki "$work/docs/"
# `target/` directories are large and nothing here reads them.
tar -C "$repo/spec/3.0" --exclude=target -cf - . | tar -C "$work/spec/3.0" -xf -
spec=$work/spec/3.0
module=$spec/lean/Spec3/P99Planted.lean
pages() { ./build.sh --root "$work" "$@"; }

state() { # the definition, the theorem
  printf 'import Shape\nnamespace Spec3.Planted\n/-- Planted. -/\ndef Small (n : Nat) : Prop := %s\n/-- Planted. -/\n%s\nend Spec3.Planted\n' "$1" "$2" > "$module"
  ../in-image.sh "$spec" ./check.sh --write > "$work/log" 2>&1 || { cat "$work/log" >&2; echo "lean.sh: Lean refused the planted module" >&2; exit 1; }
  pages > /dev/null || true # the author runs the generator; the fault has to survive it
}
expect() { # green or the reason, what was planted
  local said
  said=$(pages --check) && said="$said"$'\n'green
  if grep -qF -- "$1" <<<"$said"; then echo "ok   $2"; else echo "$said" | grep -v '^not converted' >&2; echo "WRONG $2: no \`$1\`" >&2; exit 1; fi
}

echo 'import Spec3.P99Planted' >> "$spec/lean/Spec3.lean"
printf 'planted\tproved\tlean:Planted.small\t-\t0: planted.\n' >> "$spec/status/P00.tsv"
state 'n < 3' 'theorem small : Small 2 := by unfold Small; omega'
pages --pin planted > /dev/null
pages > /dev/null
expect green "the planted theorem is green once it was read"
state 'n < 3' 'theorem small : Small 2 := Nat.lt_succ_self 2'
expect green "another proof of the same statement changes nothing"
state 'n < 3' 'theorem smaller : Small 2 := by unfold Small; omega'
expect 'no Lean declaration `Planted.small`' "a renamed theorem is red"
state 'n < 3' 'theorem small : True := trivial'
expect 'status/P00.tsv: planted: `Planted.small` states `True`' "a theorem that keeps its name and states True is red"
expect 'planted: the Lean statement is not the one this row was written for' "  and by its hash alone"
state 'n < 4' 'theorem small : Small 2 := by unfold Small; omega'
expect 'planted: the Lean statement is not the one this row was written for' "the same words over another definition are red"
# A case is computed from its theorem, so one for other hypotheses is none.
printf 'planted\tcase:Planted.small.case\n' >> "$spec/witness/P00.tsv"
with_case() { state 'n < 3' "theorem small (n : Nat) (h : n < $1) : Small n := by unfold Small; omega"$'\n'"$2"; pages --pin planted > /dev/null; pages > /dev/null || true; }
with_case 2 'theorem small.case : case% small with 0 < n := ⟨⟨1, by decide, by decide⟩, ⟨3, by unfold Small; decide⟩⟩'
expect green "a theorem with a hypothesis and its case is green"
with_case 2 'theorem small.case : (∃ n, ∃ _ : n < 3, 0 < n) ∧ ∃ n, ¬ Small n := ⟨⟨1, by decide, by decide⟩, ⟨3, by unfold Small; decide⟩⟩'
expect 'planted: case:Planted.small.case: it is no case' "a case with another hypothesis than its theorem is red"
with_case 2 'theorem small.case : (∃ n, ∃ _ : n < 2, 0 < n) ∧ ∃ n, ¬ Small (n + 1) := ⟨⟨1, by decide, by decide⟩, ⟨3, by unfold Small; decide⟩⟩'
expect 'planted: case:Planted.small.case: it is no case' "  and so is one in which something else than its conclusion fails"
with_case 2 'theorem other (n : Nat) (h : n < 1) : Small n := by unfold Small; omega
theorem small.case : case% other covering n = n := ⟨⟨0, by decide, rfl⟩, ⟨3, by unfold Small; decide⟩⟩'
expect 'its hypotheses are those of `Planted.other`' "  and so is the case of another theorem"
# Three demonstrations that show nothing. The audit accepted each of them once.
printf 'planted.goal\tdefined\tlean:Planted.Goal\t-\t0: planted.\n' >> "$spec/status/P00.tsv"
printf 'planted.goal\trejects:Planted.idle=Planted.not_both\n' >> "$spec/witness/P00.tsv"
empty() { state 'n < 3' "$1"$'\n''def Goal (_ : Nat) : Prop := True
def idle : Nat := 0
theorem not_both : ¬ (Goal idle ∧ False) := fun h => h.2
theorem idle_is_fine : Goal idle := trivial'; pages --pin planted planted.goal > /dev/null; pages > /dev/null || true; }
owes() { local said; said=$(pages --check --strict || true); if grep -q "^unwitnessed: status/P00.tsv: $1: " <<<"$said"; then echo "ok   $2"; else echo "ACCEPTED $2" >&2; exit 1; fi; }
sed -i '/^planted\t/d' "$spec/witness/P00.tsv"
empty 'def Hidden (n : Nat) : Prop := n < n → 0 = 1
theorem small : Hidden 3 := fun h => absurd h (Nat.lt_irrefl 3)'
owes planted "a hypothesis inside a definition is owed a case"
owes planted.goal "a rejection of the goal and something false is none"
empty 'theorem small : Small 2 ∧ (2 < 2 → 0 = 1) := ⟨by unfold Small; omega, fun h => absurd h (Nat.lt_irrefl 2)⟩'
owes planted "  and so is one after an \"and\""
printf 'planted\tcase:Planted.small.case\n' >> "$spec/witness/P00.tsv"
empty 'theorem small (l : List Nat) (h : ∀ x ∈ l, x < x) : l.length = 0 := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd (h a (List.mem_cons_self ..)) (Nat.lt_irrefl a)
theorem small.case : case% small with True := ⟨⟨[], fun _ h => (nomatch h), trivial⟩, ⟨[1], by decide⟩⟩'
owes planted "a case over an empty list is none"
empty 'theorem small (n : Nat) (h : n < 2) : Small n := by unfold Small; omega
theorem small.case : case% small covering True := ⟨⟨0, by decide, trivial⟩, ⟨3, by unfold Small; decide⟩⟩'
owes planted "  and so is one that does not say what it covers"
# What the audit cannot decide is owed. Each of these was accepted once.
empty 'theorem small (n : Nat) (h : n < 2) : Small n := by unfold Small; omega
theorem small.case : case% small covering n = n := ⟨⟨0, by decide, rfl⟩, ⟨3, by unfold Small; decide⟩⟩'
owes planted "  and so is one that covers what holds by reflexivity"
empty 'theorem small (n : Nat) (h : n < 2) : Small n := by unfold Small; omega
theorem small.case : case% small covering n < n + 1 ∨ n = 5 := ⟨⟨0, by decide, .inl (by decide)⟩, ⟨3, by unfold Small; decide⟩⟩'
owes planted "  and one that covers what holds of every value"
empty 'structure All (l : List Nat) : Prop where
  each : ∀ x ∈ l, x < x
theorem small (l : List Nat) (h : All l) : l.length = 0 := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd (h.each a (List.mem_cons_self ..)) (Nat.lt_irrefl a)
theorem small.case : case% small covering l = [] := ⟨⟨[], ⟨fun _ h => (nomatch h)⟩, rfl⟩, ⟨[1], by decide⟩⟩'
owes planted "  and one over an empty list, with the \"for all\" inside a structure"
empty 'inductive All (l : List Nat) : Prop where
  | each : (∀ x ∈ l, x < x) → All l
  | none : l = [] → All l
theorem small (l : List Nat) (h : All l) : l.length = 0 := by
  cases h with
  | none h => rw [h]; rfl
  | each h => cases l with
    | nil => rfl
    | cons a l => exact absurd (h a (List.mem_cons_self ..)) (Nat.lt_irrefl a)
theorem small.case : case% small covering l = [] := ⟨⟨[], .none rfl, rfl⟩, ⟨[1], by decide⟩⟩'
owes planted "  and one with a \"for all\" inside a proposition of several constructors"
empty 'theorem small (l : List Nat) (h : l ⊆ []) : l.length = 0 := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd (h (List.mem_cons_self ..)) (by simp)
theorem small.case : case% small covering l = [] := ⟨⟨[], fun _ h => h, rfl⟩, ⟨[1], by decide⟩⟩'
owes planted "  and one with a \"for all\" inside a definition of the library"
sed -i '/^planted\t/d' "$spec/witness/P00.tsv"
empty 'structure Hidden (n : Nat) : Prop where
  says : n < n → 0 = 1
theorem small : Hidden 3 := ⟨fun h => absurd h (Nat.lt_irrefl 3)⟩'
owes planted "a hypothesis inside a structure is owed a case"
empty 'theorem small : let n := 3; n < n → 0 = 1 := fun h => absurd h (Nat.lt_irrefl 3)'
owes planted "  and so is one behind a \"let\""
empty 'def Split : Option Nat → Prop
  | none => True
  | some n => n < n → 0 = 1
theorem small (o : Option Nat) : Split o := by cases o with | none => trivial | some n => exact fun h => absurd h (Nat.lt_irrefl n)'
owes planted "  and one that stands in one case of a definition by cases"
empty 'theorem small (n : Nat) (h : { k : Nat // k < n ∧ n = 0 }) : n = n + 1 := by have := h.2; omega'
owes planted "  and a variable of a type without values is a hypothesis"
state 'n < 3' 'def Goal (_ : Nat) : Prop := True
def idle : Nat := 0
theorem small : Small 2 := by unfold Small; omega
theorem not_both (n : Nat) (h : { k : Nat // k < n ∧ n = 0 }) : ¬ Goal idle := by have := h.2; omega
theorem idle_is_fine : Goal idle := trivial'
pages --pin planted planted.goal > /dev/null
pages > /dev/null || true
owes planted.goal "a rejection for all values of a type without values is none"
# Without --write, Lean's own check sees that the recorded statements are old.
empty 'theorem small (n : Nat) (h : n < 2) : Small n := by unfold Small; omega'
sed -i 's/h : n < 2/h : n < 1/' "$module"
if ../in-image.sh "$spec" ./check.sh > "$work/log" 2>&1; then echo "WRONG lean/check.sh accepts old statements" >&2; exit 1; fi
grep -q 'statements/ is not what the sources state' "$work/log" || { cat "$work/log" >&2; exit 1; }
echo "ok   lean/check.sh is red while the recorded statements are old"
rm -rf "$work"
