import Lean.Elab.Command
import Lean.Elab.Tactic
/-!
The shape of a statement: at which places it has hypotheses, whether another theorem shows a case for one of them, and
what a theorem rejects. `Audit.lean` writes this down for `../pages`. Nothing here is about the design.

**A place** is where a statement says "if": a `∀` with a premise. The first may be the theorem itself, with the
hypotheses before its conclusion. Others stand inside the conclusion: under `∧`, `↔`, `∀` and `∃`, and in a definition of
the project that the conclusion uses, one definition deep; a structure is such a definition, and says all its fields. Each place
is read as a statement of its own, `∀ x.., H.. → C`, with everything that stands before it on the way. Under `∃ y, P y` the way
has a `y` and the hypothesis `P y`. A variable whose type was not seen to have a value is a hypothesis too.

**A case** for a place is a proof of

    (∃ x.. H.., (∃ y.. Q.., True) ∧ .. ∧ E) ∧ ∃ x.., ¬ C

The first half is one case in which all hypotheses hold together. Where a hypothesis says itself "for all y, if Q", the case
has such a `y`: otherwise it holds because it speaks of nothing, as one about the members of an empty list does. `E` is what the
author says that the case covers, and says nothing where it holds of every value. The second half says that the conclusion can
fail, so it is not true by itself.

The author writes `theorem t.case : case% t fully covering E := ..`, or `case% t at 2 fully covering E` for the second place. `E`
may use the names of the variables. The statement is computed from `t`, so a case for other hypotheses than those of `t` is none
for `t`.

**What cannot be decided here is owed, and not passed.** The reading gives up at a proposition that it cannot open: a definition
that does not unfold, one by cases on a variable, and an inductive one with an "if" in a constructor. It names them (`shut`), and a
theorem that has one owes it. Nothing outside reads the absence of an answer as a good one.

**A rejection** is `¬ G ..`, where `G` is a predicate of the project itself, and the rejected thing is one of its arguments.
-/
open Lean Meta Elab Term

namespace Shape

/-- The statement of a constant, in the lowest universes. -/
def statement (info : ConstantInfo) : Expr :=
  info.type.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => .zero)

def isHypothesis (x : Expr) : MetaM Bool := do isProp (← inferType x)

def ours (env : Environment) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => (`Spec3).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => (`Spec3).isPrefixOf env.mainModule

/-- The name of the hypothesis that a thing under `∃` is what the statement says of it. -/
def itself : Name := `itself

/-- The first reading, which opens definitions of the project and nothing else. It gives a place its number, so that the cases that
were written for it keep theirs; `visitAll` finds the others. -/
partial def visit (depth : Nat) (found : Array Expr → Array Expr → Expr → MetaM Unit) (way : Array Expr) (e : Expr) :
    MetaM Unit := do
  let e := e.consumeMData.headBeta
  if e.isForall then
    forallTelescope e fun xs c => do
      found way xs c
      visit depth found (way ++ xs) c
  else match_expr e with
    | And a b => visit depth found way a; visit depth found way b
    | Iff a b => visit depth found way a; visit depth found way b
    | Exists t p =>
      let .lam n _ _ _ := p | return
      withLocalDeclD n t fun x => do
        let b := (mkApp p x).headBeta
        withLocalDeclD itself b fun h => visit depth found (way ++ #[x, h]) b
    | _ =>
      let .const n _ := e.getAppFn | return
      if depth == 0 || !ours (← getEnv) n then return
      if let some e' ← unfoldDefinition? e then visit (depth - 1) found way e'

/-- A value of a type, as far as one is found here: by an instance, or by a constructor whose parts have one. For a proposition, a
proof by deciding it. `none` means that nobody looked further, and never that there is none. -/
partial def value (type : Expr) (fuel := 4) : MetaM (Option Expr) := do
  let type ← whnf type
  if let .sort u := type then
    return some <| match u.dec with | some u => mkConst ``PUnit [u.succ] | none => mkConst ``True
  if type.isForall then
    return ← forallBoundedTelescope type (some 1) fun xs t => do (← value t fuel).mapM (mkLambdaFVars xs ·)
  if ← isProp type then
    let some i ← synthInstance? (← mkAppM ``Decidable #[type]) | return none
    unless (← whnf (← mkAppOptM ``Decidable.decide #[type, i])).isConstOf ``true do return none
    return some (← mkDecideProof type)
  if (← isClass? type).isSome then if let some i ← synthInstance? type then return some i
  if let some i ← synthInstance? (← mkAppM ``Nonempty #[type]) then return some (← mkAppM ``Classical.choice #[i])
  if fuel == 0 then return none
  let .const n us := type.getAppFn | return none
  let .inductInfo i ← getConstInfo n | return none
  if i.numIndices > 0 then return none
  for c in i.ctors do
    let params := type.getAppArgs
    let mut made := mkAppN (.const c us) params
    let mut left ← instantiateForall ((← getConstInfo c).instantiateTypeLevelParams us) params
    repeat
      let .forallE _ d b _ := left | return some made
      let some v ← value d (fuel - 1) | break
      made := mkApp made v
      left := b.instantiate1 v
  return none

/-- Has one of `xs`, which come after `way`, a type of which no value is found **together with** those before it? A type
variable is taken to be the type with one value. After a hypothesis the values of the others are not ours to choose, so there a
type has to have a value whatever they are. -/
def unshown (way xs : Array Expr) : MetaM Bool := do
  let mut types := (#[], #[])
  let mut values := (#[], #[])
  let mut free := true
  for x in way ++ xs do
    let t ← inferType x
    if ← isProp t then
      free := false
      continue
    let some v ← value (t.replaceFVars types.1 types.2) | do
      if free then if let some v ← value (t.replaceFVars values.1 values.2) then
        values := (values.1.push x, values.2.push v)
        continue
      if xs.contains x then return true else continue
    if ← forallTelescopeReducing t fun _ t => return t.isSort then types := (types.1.push x, types.2.push v)
    values := (values.1.push x, values.2.push v)
  return false

/-- What the full reading gives to whoever asks. -/
structure Reader where
  /-- the way to a `∀`, its own variables, and what follows -/
  found : Array Expr → Array Expr → Expr → MetaM Unit
  /-- a proposition that could not be opened -/
  shut : Name → MetaM Unit

/-- Does a value come down to a variable, so that there is nothing to open? -/
partial def onVariable (e : Expr) : MetaM Bool := do
  let e ← whnf e
  match e.getAppFn with
  | .fvar _ => return true
  | .proj _ _ e => onVariable e
  | .const n _ =>
    let some i ← getProjectionFnInfo? n | return false
    let some s := e.getAppArgs[i.numParams]? | return false
    onVariable s
  | _ => return false

mutual
/-- Goes to every `∀` that a statement asserts, through definitions and structures, those of the library too. `depth` is how many
of the project may still be opened one inside the other, and `fuel` how many of the library. A denial, an equation and a predicate
that is itself a variable have no "if" in them. Anything else that cannot be opened goes to `shut`. -/
partial def visitAll (r : Reader) (depth : Nat) (way : Array Expr) (e : Expr) (under : NameSet) (fuel : Nat) : MetaM Unit := do
  let e := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e then return ← visitAll r depth way (b.instantiate1 v) under fuel
  if e.isForall then
    return ← forallTelescope e fun xs c => do
      r.found way xs c
      visitAll r depth (way ++ xs) c under fuel
  match_expr e with
  | And a b => visitAll r depth way a under fuel; visitAll r depth way b under fuel
  | Iff a b => visitAll r depth way a under fuel; visitAll r depth way b under fuel
  | Exists t p =>
    let n := if let .lam n _ _ _ := p then n else `x
    withLocalDeclD n t fun x => do
      let b := (mkApp p x).headBeta
      withLocalDeclD itself b fun h => visitAll r depth (way ++ #[x, h]) b under fuel
  | Not _ => return
  | Ne _ _ _ => return
  | Eq _ _ _ => return
  | HEq _ _ _ _ => return
  | True => return
  | False => return
  | _ =>
    let n ← match e.getAppFn with
      | .const n _ => pure n
      | .fvar _ => return
      | _ =>
        let e' ← whnfCore e
        if e' != e then return ← visitAll r depth way e' under fuel
        if ← onVariable e then return
        return ← r.shut `«something without a name»
    if fuel == 0 then return ← r.shut n
    -- A field of a structure: of one that is known it is opened, of a variable it is as good as a variable.
    if let some i ← getProjectionFnInfo? n then
      if let some s := e.getAppArgs[i.numParams]? then
        let s' ← whnf s
        let some c := s'.getAppFn.constName? | do if ← onVariable s' then return else return ← r.shut n
        let some (.ctorInfo c) := (← getEnv).find? c | do if ← onVariable s' then return else return ← r.shut n
        let some f := s'.getAppArgs[c.numParams + i.i]? | return ← r.shut n
        return ← visitAll r depth way (mkAppN f (e.getAppArgs.extract (i.numParams + 1) e.getAppNumArgs)) under (fuel - 1)
      else return ← r.shut n
    -- Lean makes a function of its own for a definition by cases. It is no definition that somebody wrote, and costs no depth.
    let made := (← isMatcher n) || isAuxRecursor (← getEnv) n || (← getConstInfo n) matches .recInfo _
    let our := ours (← getEnv) n && !made
    if our && depth == 0 then return
    let depth := if our then depth - 1 else depth
    let fuel := if our then fuel else fuel - 1
    if let .inductInfo i ← getConstInfo n then
      if under.contains n then return
      let args := e.getAppArgs
      let us := e.getAppFn.constLevels!
      if i.numIndices == 0 && i.ctors.length == 1 then
        let t ← instantiateForall ((← getConstInfo i.ctors.head!).instantiateTypeLevelParams us) args
        return ← forallTelescope t fun fields _ => do
          for f in fields do
            let t ← inferType f
            unless ← isProp t do continue
            -- Of the fields before it, those that it speaks of.
            let mut before := #[]
            for g in fields do
              if g == f then break
              if t.containsFVar g.fvarId! || (← before.anyM fun b => return (← inferType b).containsFVar g.fvarId!) then before := before.push g
            visitAll r depth (way ++ before) t (under.insert n) fuel
      -- Of several constructors nobody says which one it was. That is no loss where none has an "if".
      for c in i.ctors do
        let t ← instantiateForall ((← getConstInfo c).instantiateTypeLevelParams us) (args.extract 0 i.numParams)
        let hidden ← forallTelescope t fun fields _ => fields.anyM fun f => do
          let t ← inferType f
          if ← isProp t then conditional fields t (under.insert n) fuel else return false
        if hidden then return ← r.shut n
      return
    let e' ← whnfCore e
    if e' != e then return ← visitAll r depth way e' under fuel
    -- By cases on a variable. Where one case says nothing and another something, that is an "if" too.
    let cases ← if n == ``ite || n == ``dite then pure (some (e.getAppArgs.extract 3 5)) else
      pure ((← matchMatcherApp? e).map (·.alts))
    if let some cases := cases then
      let mut (nothing, something) := (false, false)
      for c in cases do
        let (hidden, body) ← lambdaTelescope c fun xs body => return (← conditional (way ++ xs) body under fuel, (← whnfR body).constName?)
        if hidden then return ← r.shut n
        if body == some ``True then nothing := true else if body != some ``False then something := true
      if nothing && something then r.shut n
      return
    let some e' ← (do if let some e' ← unfoldDefinition? e then return some e' else delta? e) | r.shut n
    visitAll r depth way e' under fuel

/-- Is there an "if" in it, or something that stays shut, with every definition opened? -/
partial def conditional (way : Array Expr) (e : Expr) (under : NameSet) (fuel : Nat) : MetaM Bool := do
  let hidden ← IO.mkRef false
  let found := fun way xs _ => do if (← xs.anyM isHypothesis) || (← unshown way xs) then hidden.set true
  visitAll ⟨found, fun _ => hidden.set true⟩ 9 way e under fuel
  hidden.get
end

/-- What a full reading found: the places, and the propositions that it could not open. -/
def read (type : Expr) (depth := 1) : MetaM (Array Expr × Array Name) := do
  let all ← IO.mkRef #[]
  let shut ← IO.mkRef #[]
  let found := fun way xs c => do
    if (← xs.anyM isHypothesis) || (← unshown way xs) then
      let place ← mkForallFVars (way ++ xs) c
      all.modify (·.push place)
  visitAll ⟨found, fun n => shut.modify fun s => if s.contains n then s else s.push n⟩ depth #[] type {} 32
  return (← all.get, ← shut.get)

/-- The places of a statement: first those of the first reading, in its order, then the others. And what stayed shut. -/
def places (type : Expr) (depth := 1) : MetaM (Array Expr × Array Name) := do
  let all ← IO.mkRef #[]
  visit depth (way := #[]) (e := type) fun way xs c => do
    if ← xs.anyM isHypothesis then all.modify (·.push (← mkForallFVars (way ++ xs) c))
  let first ← all.get
  let (more, shut) ← read type depth
  return (first ++ more.filter (!first.contains ·), shut)

def bind (x body : Expr) : MetaM Expr := do
  let .lam n t b _ ← mkLambdaFVars #[x] body | unreachable!
  mkAppM ``Exists #[.lam n t b .default]

/-- Does a hypothesis that stands at the end of this way and begins with `ys` speak of something by itself? -/
def plain (ys : Array Expr) : MetaM Bool := ys.allM fun y => do
  let t ← inferType y
  return !t.hasFVar && !(← isProp t) && (← value t).isSome

def spoken (all : Array (Array Expr × Expr)) : Array Expr :=
  (all.filter fun (w, _) => !all.any fun (v, _) => w.size < v.size && v.extract 0 w.size == w).map (·.2)

/-- What a case has to show so that no hypothesis holds of nothing. One that goes further on the same way is enough. First what the
first reading sees, then the rest, and the propositions of hypotheses that stayed shut. -/
def speaks (xs : Array Expr) : MetaM (Array Expr × Array Expr × Array Name) := do
  let first ← IO.mkRef (#[] : Array (Array Expr × Expr))
  let all ← IO.mkRef (#[] : Array (Array Expr × Expr))
  let shut ← IO.mkRef #[]
  let found (into : IO.Ref (Array (Array Expr × Expr))) := fun way ys _ => do
    unless ← plain ys do
      let e ← (way ++ ys).foldrM (bind · ·) (mkConst ``True)
      into.modify (·.push (way ++ ys, e))
  for x in xs do
    unless (← isHypothesis x) && (← x.fvarId!.getUserName) != itself do continue
    visit 1 (way := #[]) (e := ← inferType x) (found first)
    visitAll ⟨found all, fun n => shut.modify fun s => if s.contains n then s else s.push n⟩ 1 #[] (← inferType x) {} 32
  let first := spoken (← first.get)
  return (first, (spoken (← all.get)).filter (!first.contains ·), ← shut.get)

/-- How many places the hypotheses of a statement have that only a deeper reading sees. -/
def deeper (xs : Array Expr) (depth : Nat) : MetaM Nat := do
  let count ← IO.mkRef 0
  for x in xs do
    unless (← isHypothesis x) && (← x.fvarId!.getUserName) != itself do continue
    visitAll ⟨fun _ ys _ => do unless ← plain ys do count.modify (· + 1), fun _ => count.modify (· + 1)⟩ depth #[] (← inferType x) {} 32
  count.get

/-- `∃ x.., ¬ C`. A hypothesis stays only if something after it speaks of its proof. -/
def fails (xs : Array Expr) (conclusion : Expr) : MetaM Expr :=
  xs.foldrM (init := mkNot conclusion) fun x body => do
    if (← isHypothesis x) && !body.containsFVar x.fvarId! then return body else bind x body

/-- Is this true whatever its variables are? Then a case that covers it covers nothing. Tried are reflexivity and the tactics below,
on the statement without the hypotheses of the case; what they cannot show is taken to say something. -/
partial def hollow (e : Expr) : TermElabM Bool := do
  let e := e.consumeMData.headBeta
  match_expr e with
  | And a b => return (← hollow a) && (← hollow b)
  | Or a b => if (← hollow a) || (← hollow b) then return true
  | _ => pure ()
  let goal ← mkForallFVars (usedOnly := true) (← getLCtx).getFVars e
  let saved ← saveState
  try
    withoutErrToSorry <| withoutModifyingEnv <| Meta.withLCtx {} {} do
      let m ← mkFreshExprMVar goal
      let left ← Tactic.run m.mvarId! do
        Tactic.evalTactic (← `(tactic| (intros; first | rfl | trivial | omega | (simp; done) | exact ⟨_, rfl⟩ | decide)))
      Term.synthesizeSyntheticMVarsNoPostponing
      return left.isEmpty && !(← instantiateMVars m).hasSorry
  catch _ => return false
  finally saved.restore

/-- Is `type` a case for the place `of`? If so, what it does not show, or nothing. -/
def isCase (type of : Expr) : TermElabM (Option (Option String)) := do
  let_expr And together failing := type | return none
  unless together.isAppOf ``Exists do return none
  forallTelescope of fun xs conclusion => do
    let mut rest := together
    for x in xs do
      let_expr Exists _ p := rest | return none
      let .lam _ t body _ := p | return none
      unless t == (← inferType x) do return none
      rest := body.instantiate1 x
    unless failing == (← fails xs conclusion) do return none
    let (first, more, shut) ← speaks xs
    unless shut.isEmpty do return some s!"has a hypothesis that could not be opened: {shut.toList}"
    for s in first ++ more do
      match_expr rest with
      | And a b => if a == s then rest := b else return some s!"does not show that a hypothesis speaks of anything: {← ppExpr s}"
      | _ => return some s!"does not show that a hypothesis speaks of anything: {← ppExpr s}"
    if !rest.hasFVar then return some "does not say what it covers"
    if ← hollow rest then return some "covers only what holds of every value"
    return some none

/-- Is it a statement about its arguments: a relation, a property, or a condition? Under any name that the type was given. -/
def isPredicate (type : Expr) : MetaM Bool := withTransparency .all do
  forallTelescopeReducing (whnfType := true) type fun _ t => return t.isProp

/-- What a statement without hypotheses denies outright, on its own, under `∧`, or for all values: each `X` of a `¬ X`. For all
values it is read at one of each type, found together with those before it. Where none is found it may speak of nothing, and
denies nothing. -/
partial def denied (type : Expr) : MetaM (Array Expr) := do
  let type := type.consumeMData.headBeta
  if let .forallE _ d b _ := type then
    if ← isProp d then return #[]
    let some v ← value d | return #[]
    return ← denied (b.instantiate1 v)
  match_expr type with
  | And a b => return (← denied a) ++ (← denied b)
  | Not x => return #[x]
  | _ => return #[]

/-- `case% t fully covering E`, `case% t at 2 fully covering E`: the statement that shows a case for a place of the theorem `t`.
Without `fully` it leaves out what only the full reading sees, and with `with` in place of `covering` all that the hypotheses speak
of: each is a case only where there is nothing of that to show. -/
def caseOf (t : Ident) (k : Nat) (e : Term) (show1 show2 : Bool) : TermElabM Expr := do
  let (found, _) ← places (statement (← getConstInfo (← realizeGlobalConstNoOverload t)))
  if k == 0 || k > found.size then throwError "`{t.getId}` has {found.size} places with a hypothesis"
  let place := found[k - 1]!
  forallTelescope place fun xs conclusion => do
    let extra ← elabTermEnsuringType e (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    let (first, more, _) ← speaks xs
    let shown := (if show1 then first else #[]) ++ if show2 then more else #[]
    let together := shown.foldr mkAnd (← instantiateMVars extra)
    return mkAnd (← xs.foldrM (bind · ·) together) (← fails xs conclusion)

elab "case% " t:ident " with " e:term : term => caseOf t 1 e false false
elab "case% " t:ident " at " n:num " with " e:term : term => caseOf t n.getNat e false false
elab "case% " t:ident " covering " e:term : term => caseOf t 1 e true false
elab "case% " t:ident " at " n:num " covering " e:term : term => caseOf t n.getNat e true false
elab "case% " t:ident " fully" " covering " e:term : term => caseOf t 1 e true true
elab "case% " t:ident " at " n:num " fully" " covering " e:term : term => caseOf t n.getNat e true true

end Shape
