import Lean
import V2Proofs
import TautenMachine.Calibrate

/-!
# An inventory that proves nothing is refused (`#334`)

`Audit.lean` shows that a good inventory passes. Here each command gets a bad one and has to
fail with its own message. What it prints is dropped: a `CALIBRATE_SUMMARY` in the output
of the gate would count as one of the gate's own.
-/

open Lean Elab Command Tauten.Calibrate

private def refuses (want : String) (cmd : CommandElabM Unit) : CommandElabM Unit := do
  let (_, error?) ← IO.FS.withIsolatedStreams do
    try cmd; pure none
    catch e => return some (← e.toMessageData.toString)
  let some error := error? | throwError "accepted, and should be refused with: {want}"
  unless (error.splitOn want).length > 1 do
    throwError "refused with another message:\n{error}\nexpected: {want}"

private def accepts (cmd : CommandElabM Unit) : CommandElabM Unit := do
  let _ ← IO.FS.withIsolatedStreams cmd

private def claim (fn : Name) (theorems : List Name) : ClaimSpec := { fn, theorems }

private def good : ClaimSpec :=
  claim `tauten_pool_kernel.stamp_verify [`V2Proofs.Stamp.stamp_verify_iff]

private def calibrate (specs : List ClaimSpec) : CommandElabM Unit :=
  runCalibration `Extracted `V2Proofs specs

run_cmd accepts <| calibrate [good]

-- No claim at all, in one list or in chunks.
run_cmd refuses "zero claims" <| calibrate []
run_cmd refuses "zero claims" <| runCalibrationChunks `Extracted [`V2Proofs] [[], []]
run_cmd refuses "zero claims" <| checkInventory `Extracted [] []

-- A claim without a theorem, next to a good one.
run_cmd
  refuses "theorem V2Proofs.Stamp.no_such_theorem not found" <|
    calibrate [good, claim `tauten_pool_kernel.stamp_verify
      [`V2Proofs.Stamp.stamp_verify_iff, `V2Proofs.Stamp.no_such_theorem]]
run_cmd
  refuses "no claimed theorem depends on tauten_pool_kernel.is_live" <|
    calibrate [good, claim `tauten_pool_kernel.is_live []]
run_cmd
  refuses "no claimed theorem depends on tauten_pool_kernel.no_such_function" <|
    calibrate [good, claim `tauten_pool_kernel.no_such_function [`V2Proofs.Stamp.stamp_verify_iff]]
run_cmd
  refuses "tauten_pool_kernel.is_live is not a theorem" <|
    calibrate [good, claim `tauten_pool_kernel.is_live [`tauten_pool_kernel.is_live]]

-- The two lists and the extraction, against each other.
run_cmd
  refuses "V2Proofs.Stamp.no_such_theorem is audited, and there is no such theorem" <|
    checkInventory `Extracted [`V2Proofs.Stamp.no_such_theorem]
      [claim `tauten_pool_kernel.stamp_verify [`V2Proofs.Stamp.no_such_theorem]]
run_cmd
  refuses "V2Proofs.Pool.is_live_iff is audited, and no claim names it" <|
    checkInventory `Extracted [`V2Proofs.Stamp.stamp_verify_iff, `V2Proofs.Pool.is_live_iff] [good]
run_cmd
  refuses "V2Proofs.Stamp.stamp_verify_iff is in a claim, and its axioms are not audited" <|
    checkInventory `Extracted [] [good]
run_cmd
  refuses "tauten_analyzer_kernel.propagate is extracted, and has no claim" <|
    checkInventory `Extracted [`V2Proofs.Stamp.stamp_verify_iff] [good]
