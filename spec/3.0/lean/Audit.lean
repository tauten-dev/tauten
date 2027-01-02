import Lean.Elab.Command
import Spec3
import Shape
/-!
Writes down what the modules `Spec3.*` state, one file a module in the directory `SPEC3_OUT`, and fails when any
declaration there uses an axiom outside Lean's three (`sorry` shows up here as `sorryAx`, `native_decide` as
an axiom of its own). Nobody lists the theorems by hand, so none can be left out.

One line a declaration: its name, its kind, the axioms it rests on, its comment, its text, and a hash of what
it says. The text of a theorem is the statement as Lean prints it, with every hypothesis and without the proof.
The text of anything else is its source.

The hash is of the statement as Lean elaborated it, together with every definition of `Spec3` that the statement
reaches, bodies included. So it changes when a theorem keeps its name and says something else, and also when the
words of the statement stay and a definition below them changes. Names of bound variables, comments and proofs do
not count.

A second directory, `SPEC3_SHAPES`, gets what `../witness` is checked against, one line for each declaration, so that one without
a line was not looked at: at how many places a theorem has hypotheses, how many more there would be with every definition opened,
in its hypotheses too, and which propositions could not be opened; for which
place of which theorem it is a case, and what that case lacks; which predicate it denies of what; and whether a definition is a
predicate. `Shape.lean` says what each means.
-/
open Lean Elab Command

def short (n : String) : String := if n.startsWith "Spec3." then (n.drop 6).toString else n

/-- `some` for what a person declared, by name and in a source file. -/
def kindOf (env : Environment) (name : Name) (info : ConstantInfo) : Option String :=
  if name.isInternalDetail || env.isProjectionFn name then none
  else match info with
    | .thmInfo _ => some "theorem"
    | .inductInfo _ => some (if isStructure env name then "structure" else "inductive")
    | .defnInfo _ => some "def"
    | .axiomInfo _ => some "axiom"
    | _ => none

/-- A hash of an elaborated expression, 64 bits at every step. Bound names and annotations are left out. -/
partial def digest (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let tag (n : UInt64) (parts : List UInt64) := parts.foldl mixHash n
  let h ← match e with
    | .bvar i => pure (tag 1 [hash (toString i)])
    | .fvar i => pure (tag 2 [hash i.name.toString])
    | .mvar i => pure (tag 3 [hash i.name.toString])
    | .sort u => pure (tag 4 [hash (toString u)])
    | .const n us => pure (tag 5 [hash n.toString, hash (toString us)])
    | .app f a => pure (tag 6 [← digest f, ← digest a])
    | .lam _ t b _ => pure (tag 7 [← digest t, ← digest b])
    | .forallE _ t b _ => pure (tag 8 [← digest t, ← digest b])
    | .letE _ t v b _ => pure (tag 9 [← digest t, ← digest v, ← digest b])
    | .lit (.natVal n) => pure (tag 10 [hash (toString n)])
    | .lit (.strVal s) => pure (tag 11 [hash s])
    | .mdata _ e => digest e
    | .proj n i e => pure (tag 12 [hash n.toString, hash (toString i), ← digest e])
  modify (·.insert e h)
  return h

/-- What a constant says: its type, and its body unless it is a theorem. -/
def says (info : ConstantInfo) : List Expr :=
  match info with
  | .defnInfo d => [d.type, d.value]
  | .opaqueInfo d => [d.type, d.value]
  | _ => [info.type]

def statementHash (env : Environment) (name : Name) : String := Id.run do
  let ours (n : Name) := match env.getModuleIdxFor? n with
    | some i => (`Spec3).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  let mut seen : NameSet := {}
  let mut todo := [name]
  let mut parts : Array (String × UInt64) := #[]
  let mut memo := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || !ours n then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    for e in says info do
      let (h, m) := (digest e).run memo
      memo := m
      parts := parts.push (n.toString, h)
      todo := e.getUsedConstants.toList ++ todo
    if let .inductInfo i := info then todo := i.ctors ++ todo
  let all := (parts.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)).foldl
    (fun h p => mixHash (mixHash h (hash p.1)) p.2) 7
  let digits := String.ofList (Nat.toDigits 16 all.toNat)
  return "".pushn '0' (16 - digits.length) ++ digits

/-- Written by Lean for an inductive type (`casesOn`, `noConfusion`): it has the type's place in the source. -/
partial def madeFor (range : DeclarationRange) (parent : Name) : CommandElabM Bool := do
  if parent.isAnonymous then return false
  if let some (.inductInfo _) := (← getEnv).find? parent then
    if let some p ← findDeclarationRanges? parent then
      if p.range.pos.line ≤ range.pos.line && range.endPos.line ≤ p.range.endPos.line then return true
  madeFor range parent.getPrefix

/-- One line for each declaration that the witnesses are checked against. -/
def shapes (out : String) : CommandElabM Unit := do
  if out.isEmpty then throwError "SPEC3_SHAPES is not set"
  let env ← getEnv
  let mut ours : Array (Name × Name × ConstantInfo × String) := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx.toNat]!
    unless (`Spec3).isPrefixOf module do continue
    let some kind := kindOf env name info | continue
    if (← findDeclarationRanges? name).isNone then continue
    ours := ours.push (module, name, info, kind)
  let mut owing : Array (Name × Nat × Expr) := #[]
  let mut count : NameMap (Nat × Nat × Array Name) := {}
  let mut predicates : NameSet := {}
  for (_, name, info, kind) in ours do
    if kind == "theorem" then
      let (all, shut) ← liftTermElabM (Shape.places (Shape.statement info))
      -- Every definition opened, before the conclusion too. What is shut there is counted, and here it is owed.
      let (more, _) ← liftTermElabM (Shape.places (Shape.statement info) (depth := 9))
      let inner (depth : Nat) := liftTermElabM <| Meta.forallTelescope (Shape.statement info) fun xs _ => Shape.deeper xs depth
      count := count.insert name (all.size, (more.size - all.size) + ((← inner 9) - (← inner 1)), shut)
      for h : k in [0:all.size] do owing := owing.push (name, k + 1, all[k])
    else if ← liftTermElabM (Shape.isPredicate info.type) then predicates := predicates.insert name
  let things : NameSet := ours.foldl (fun s (_, name, _, kind) =>
    if kind == "def" && !predicates.contains name then s.insert name else s) {}
  let mut files : Std.HashMap Name (Array (String × Json)) := {}
  let names (ns : Array Name) := toJson ((ns.map fun n => short n.toString).qsort (· < ·))
  for (module, name, info, kind) in ours do
    let mut line := []
    if kind == "theorem" then
      -- Also where there is nothing: a theorem without a line was not looked at.
      let some (n, more, shut) := count.find? name | throwError "{name} was not looked at"
      line := line ++ [("places", toJson n)]
      if more > 0 then line := line ++ [("deeper", toJson more)]
      unless shut.isEmpty do line := line ++ [("shut", names shut)]
      let mut cases := #[]
      for (of, k, place) in owing do
        if let some lacks ← liftTermElabM (Shape.isCase (Shape.statement info) place) then
          cases := cases.push (Json.mkObj ([("of", toJson (short of.toString)), ("place", toJson k)] ++
            (lacks.map fun l => ("lacks", toJson l)).toList))
      unless cases.isEmpty do line := line ++ [("case", toJson cases)]
      let denied := (← liftTermElabM (Shape.denied (Shape.statement info))).filterMap fun x =>
        let x := x.consumeMData
        let of := x.getAppArgs.filterMap fun a => a.headBeta.getAppFn.constName?.filter things.contains
        x.getAppFn.constName?.bind fun p => if predicates.contains p then
          some (Json.mkObj [("predicate", toJson (short p.toString)), ("of", names of)]) else none
      unless denied.isEmpty do line := line ++ [("denies", toJson denied)]
    else line := [("predicate", toJson (predicates.contains name))]
    unless line.isEmpty do
      files := files.insert module ((files.getD module #[]).push (short name.toString, Json.mkObj (("name", toJson (short name.toString)) :: line)))
  for (module, entries) in files do
    IO.FS.writeFile (System.FilePath.mk out / s!"{module.getString!}.jsonl")
      ("\n".intercalate ((entries.qsort (·.1 < ·.1)).map (·.2.compress)).toList ++ "\n")

run_cmd do
  let env ← getEnv
  let some out ← IO.getEnv "SPEC3_OUT" | throwError "SPEC3_OUT is not set"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut files : Std.HashMap Name (Array (String × Json)) := {}
  let mut bad : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx.toNat]!
    unless (`Spec3).isPrefixOf module do continue
    let axs := (← liftCoreM (collectAxioms name)).toList.mergeSort (fun a b => a.toString ≤ b.toString)
    for a in axs do
      unless allowed.contains a do bad := bad.push s!"{name} uses {a}"
    let some kind := kindOf env name info | continue
    -- No range: made by the compiler, such as an equation of a definition.
    let some range ← findDeclarationRanges? name | continue
    if (← liftCoreM (Meta.isInstance name)) then continue
    if ← madeFor range.range name.getPrefix then continue
    let text ← if kind == "theorem" then
        liftCoreM do
          -- Names as they read inside the theorem's own namespace.
          let sig ← withReader ({ · with currNamespace := name.getPrefix, openDecls := [] }) <|
            Meta.MetaM.run' (PrettyPrinter.ppSignature name)
          pure <| s!"theorem {sig.fmt.pretty 100}".replace "theorem Spec3." "theorem "
      else do
        let source ← IO.FS.lines (modToFilePath "." module "lean")
        pure <| "\n".intercalate (source.extract (range.range.pos.line - 1) range.range.endPos.line).toList
    let entry := Json.mkObj [("name", short name.toString), ("kind", kind),
      ("axioms", toJson (axs.map toString)), ("doc", toJson ((← findDocString? env name).map (·.trimAscii.toString))),
      ("text", text), ("hash", statementHash env name)]
    files := files.insert module ((files.getD module #[]).push (short name.toString, entry))
  for (module, entries) in files do
    let lines := (entries.qsort (·.1 < ·.1)).map (·.2.compress)
    IO.FS.writeFile (out / s!"{module.getString!}.jsonl") ("\n".intercalate lines.toList ++ "\n")
  shapes ((← IO.getEnv "SPEC3_SHAPES").getD "")
  unless bad.isEmpty do throwError "forbidden axioms:\n{"\n".intercalate bad.toList}"
