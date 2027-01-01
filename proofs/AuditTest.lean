import Lean
import V2Proofs
import AuditFixture
import TautenMachine.Calibrate

/-!
# An inventory that proves nothing is refused (`#334`)

`Audit.lean` shows that a good inventory passes. Here each command gets a bad one and has to
fail with its own message. What it prints is dropped: a `CALIBRATE_SUMMARY` in the output
of the gate would count as one of the gate's own.
-/

open Lean Elab Command Tauten.Calibrate

/-- What a test declares and logs does not remain. -/
private def isolated (cmd : CommandElabM Unit) : CommandElabM (String × Option String) := do
  let before ← get
  let result ← IO.FS.withIsolatedStreams do
    try cmd; pure none
    catch e => return some (← e.toMessageData.toString)
  set before
  return result

private def refuses (want : String) (cmd : CommandElabM Unit) : CommandElabM Unit := do
  let (_, error?) ← isolated cmd
  let some error := error? | throwError "accepted, and should be refused with: {want}"
  unless (error.splitOn want).length > 1 do
    throwError "refused with another message:\n{error}\nexpected: {want}"

private def accepts (wanted : String) (cmd : CommandElabM Unit) : CommandElabM Unit := do
  let (output, error?) ← isolated cmd
  if let some error := error? then throwError "refused, and should be accepted:\n{error}"
  unless (output.splitOn wanted).length > 1 do
    throwError "accepted with another output:\n{output}\nexpected: {wanted}"

private def claim (fn : Name) (theorems : List Name) : ClaimSpec := { fn, theorems }

private def good : ClaimSpec :=
  claim `tauten_pool_kernel.stamp_verify [`V2Proofs.Stamp.stamp_verify_iff]

private def calibrate (specs : List ClaimSpec) : CommandElabM Unit :=
  runCalibration `Extracted `V2Proofs specs

run_cmd accepts "CALIBRATE_SUMMARY claims=1 " <| calibrate [good]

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

-- A library that does not exist.
run_cmd refuses "no imported module belongs to the library Extractd" <|
  runCalibration `Extractd `V2Proofs [good]
run_cmd refuses "no imported module belongs to the library V2Prof" <|
  runCalibrationChunks `Extracted [`V2Proofs, `V2Prof] [[good]]

-- A summary names its shard.
run_cmd
  accepts "failures=0 shard=1/2\n" <|
    runCalibrationMulti `Extracted [`V2Proofs]
      [good, claim `tauten_pool_kernel.is_live [`V2Proofs.Pool.is_live_iff]] 1 2

/-! The inventory, over `AuditFixture`. Each case has exactly one error. -/

private def step : ClaimSpec := claim `fixture.step [`AuditFixture.step_total]
private def others : List Name :=
  [`fixture.step_loop_guard, `fixture.Counter.bump, `fixture.inner.last, `fixture.untold,
   `fixture.foreign]

private def inventory (audited : List Name := [`AuditFixture.step_total])
    (specs : List ClaimSpec := [step]) (unclaimed : List Name := others) : CommandElabM Unit :=
  checkInventory `AuditFixture audited specs unclaimed

private def refusesOnce (want : String) (cmd : CommandElabM Unit) : CommandElabM Unit :=
  refuses s!"is not complete (1 error(s)):\n{want}" cmd

-- Constants and the loops of `step` are not reported.
run_cmd accepts "INVENTORY_OK theorems=1 claims=1 functions=6 unclaimed=5" inventory

run_cmd refuses "no imported module belongs to the library AuditFixtur" <|
  checkInventory `AuditFixtur [`AuditFixture.step_total] [step]

-- Without one of them, each function is reported: one whose name starts like a loop of `step`,
-- a method, one in a module of the crate and in a later Lean module, one without
-- documentation, and an axiom.
run_cmd
  for fn in others do
    let what := if fn == `fixture.foreign then "is an axiom in the extraction, so nothing about it is proved"
      else "is extracted, and has no claim"
    refusesOnce s!"{fn} {what}" <| inventory (unclaimed := others.erase fn)

run_cmd refusesOnce "fixture.step has a claim, and is listed as unclaimed" <|
  inventory (unclaimed := `fixture.step :: others)
run_cmd refusesOnce "fixture.LIMIT is listed as unclaimed, and is not an extracted function" <|
  inventory (unclaimed := `fixture.LIMIT :: others)
run_cmd refusesOnce "fixture.nothing has a claim, and is not an extracted function" <|
  inventory (specs := [step, claim `fixture.nothing [`AuditFixture.step_total]])

run_cmd
  refusesOnce "AuditFixture.nothing is audited, and there is no such theorem" <|
    inventory [`AuditFixture.step_total, `AuditFixture.nothing]
      [claim `fixture.step [`AuditFixture.step_total, `AuditFixture.nothing]]
run_cmd
  refusesOnce "fixture.step is audited, and there is no such theorem" <|
    inventory [`AuditFixture.step_total, `fixture.step]
      [claim `fixture.step [`AuditFixture.step_total, `fixture.step]]
run_cmd refusesOnce "AuditFixture.extra is audited, and no claim names it" <|
  inventory [`AuditFixture.step_total, `AuditFixture.extra]
run_cmd refusesOnce "AuditFixture.extra is in a claim, and its axioms are not audited" <|
  inventory (specs := [claim `fixture.step [`AuditFixture.step_total, `AuditFixture.extra]])

-- Each theorem has to do with the standard axioms. `sorry` is the axiom `sorryAx`.
run_cmd
  for ax in [``sorryAx, `AuditTest.ax] do
    refusesOnce s!"AuditTest.assumed uses disallowed axiom(s): [{ax}]" do
      let ofTrue (decl : Name) : ConstantVal := ⟨decl, [], mkConst ``True⟩
      liftCoreM <| addDecl <| .axiomDecl { ofTrue `AuditTest.ax with isUnsafe := false }
      let value := if ax == ``sorryAx then
        mkApp2 (mkConst ax [0]) (mkConst ``True) (mkConst ``Bool.false) else mkConst ax
      liftCoreM <| addDecl <| .thmDecl { ofTrue `AuditTest.assumed with value }
      let theorems := [`AuditFixture.step_total, `AuditTest.assumed]
      inventory theorems [claim `fixture.step theorems]

-- `proofs/gate.sh` requires this line, so a build without this file fails.
run_cmd IO.println "AUDIT_TEST_OK"
