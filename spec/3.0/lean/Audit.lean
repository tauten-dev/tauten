import Lean.Elab.Command
import Spec3
/-!
Prints every theorem written in the modules `Spec3.*` with the axioms its proof rests on, and fails when any
declaration there uses an axiom outside Lean's three (`sorry` shows up here as `sorryAx`, `native_decide` as
an axiom of its own). Nobody lists the theorems by hand, so none can be left out.
-/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut lines : Array String := #[]
  let mut bad : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Spec3).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    let axs := (← liftCoreM (collectAxioms name)).toList.mergeSort (fun a b => a.toString ≤ b.toString)
    for a in axs do
      unless allowed.contains a do bad := bad.push s!"{name} uses {a}"
    if let .thmInfo _ := info then
      if (← findDeclarationRanges? name).isSome && !name.isInternalDetail && !env.isProjectionFn name then
        let list := if axs.isEmpty then "none" else ", ".intercalate (axs.map toString)
        lines := lines.push s!"{name.toString.replace "Spec3." ""} | {list}"
  for l in lines.qsort (· < ·) do IO.println l
  unless bad.isEmpty do throwError "forbidden axioms:\n{"\n".intercalate bad.toList}"
