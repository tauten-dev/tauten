import Lean
import Aeneas

/-!
# Total-shape audit (`Tauten.Total`)

One self-contained file, reusable without the tauten CLI. It imports `Lean`
and `Aeneas` and nothing else. The audited library is a parameter (a module
name prefix, for example `` `Proofs ``), so a project with its own theorem
namespace uses the file unedited.

A theorem of the shape `∀ (x₁ : α₁) … (xₙ : αₙ), f x₁ … xₙ ⦃ _ ⦄`, where no
`αᵢ` is a proposition (no hypotheses) and `f` is applied to exactly those
variables, states that `f` never fails (no panic, no overflow, no
out-of-bounds access, terminates) for every input: `totalOver` returns `f`.
A theorem whose conclusion is a triple about `f`, with or without
hypotheses, has `f` as its `subjectOf`.

`Tauten.Total.report` prints, per extracted function that is the subject of
some theorem of the library, `TOTAL <f> (<theorem>)` when some theorem is
total over it, else `SPEC <f>` (covered only under hypotheses). It decides
nothing; a gate that wants to refuse a `SPEC` function reads the lines.

    -- vendored as `<Library>/TautenTotal.lean`, then in a file the gate builds:
    import <Library>.TautenTotal
    run_cmd Tauten.Total.report `<Library>
-/

open Lean Elab Command Meta

namespace Tauten.Total

/-- Theorems declared in a module under `library`, sorted by name. -/
def theoremsIn (env : Environment) (library : Name) : Array Name :=
  (env.constants.fold (init := (#[] : Array Name)) fun acc decl info =>
    match env.getModuleIdxFor? decl with
    | some idx =>
      let module := env.header.moduleNames[idx.toNat]!
      if library.isPrefixOf module && info.isThm && !decl.isInternal then acc.push decl
      else acc
    | none => acc).qsort (fun a b => a.toString < b.toString)

/-- The function a theorem states never fails for every input, if it has
that shape. -/
def totalOver (type : Expr) : MetaM (Option Name) :=
  forallTelescope type fun xs body => do
    for x in xs do
      if ← isProp (← inferType x) then return none
    unless body.isAppOfArity ``Aeneas.Std.WP.spec 3 do return none
    let program := body.getAppArgs[1]!
    let fn := program.getAppFn
    unless fn.isConst do return none
    let args := program.getAppArgs
    unless args.size == xs.size do return none
    for (arg, x) in args.zip xs do
      unless arg == x do return none
    return some fn.constName!

/-- The extracted function a theorem's conclusion is a triple about (`… ⦃ _ ⦄`
over an application of a constant), whatever its hypotheses. -/
def subjectOf (type : Expr) : MetaM (Option Name) :=
  forallTelescope type fun _ body => do
    unless body.isAppOfArity ``Aeneas.Std.WP.spec 3 do return none
    let fn := body.getAppArgs[1]!.getAppFn
    unless fn.isConst do return none
    return some fn.constName!

/-- Print `TOTAL <f> (<theorem>)` or `SPEC <f>` for every function that is
the subject of a theorem of `library`, sorted by function name. -/
def report (library : Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut total : Array (Name × Name) := #[]
  let mut subjects : Array Name := #[]
  for decl in theoremsIn env library do
    if let some info := env.find? decl then
      if let some fn ← liftTermElabM (subjectOf info.type) then
        unless subjects.contains fn do subjects := subjects.push fn
      if let some fn ← liftTermElabM (totalOver info.type) then
        unless total.any (·.1 == fn) do total := total.push (fn, decl)
  for fn in subjects.qsort (fun a b => a.toString < b.toString) do
    match total.find? (·.1 == fn) with
    | some (_, thm) => logInfo m!"TOTAL {fn} ({thm})"
    | none => logInfo m!"SPEC {fn}"

end Tauten.Total
