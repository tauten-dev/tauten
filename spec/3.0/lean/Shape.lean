import Lean.Elab.Command
/-!
The shape of a statement: at which places it has hypotheses, whether another theorem shows a case for one of them, and
what a theorem rejects. `Audit.lean` writes this down for `../pages`. Nothing here is about the design.

**A place** is where a statement says "if": a `∀` with a premise. The first may be the theorem itself, with the
hypotheses before its conclusion. Others stand inside the conclusion: under `∧`, `↔`, `∀` and `∃`, and in a definition of
the project that the conclusion uses, one definition deep. Each place is read as a statement of its own, `∀ x.., H.. → C`,
with everything that stands before it on the way. Under `∃ y, P y` the way has a `y` and the hypothesis `P y`.

**A case** for a place is a proof of

    (∃ x.. H.., (∃ y.. Q.., True) ∧ .. ∧ E) ∧ ∃ x.., ¬ C

The first half is one case in which all hypotheses hold together. Where a hypothesis says itself "for all y, if Q", the case
has such a `y`: otherwise it holds because it speaks of nothing, as one about the members of an empty list does. `E` is what the
author says that the case covers. The second half says that the conclusion can fail, so it is not true by itself.

The author writes `theorem t.case : case% t covering E := ..`, or `case% t at 2 covering E` for the second place. `E` may use the
names of the variables. The statement is computed from `t`, so a case for other hypotheses than those of `t` is none for `t`.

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

/-- Goes to every `∀` that a statement asserts, and gives `found` the way there, its own variables and what follows.
`depth` is how many definitions may still be opened, one inside the other. -/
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

/-- The places of a statement, in the order in which they are read. -/
def places (type : Expr) (depth := 1) : MetaM (Array Expr) := do
  let all ← IO.mkRef #[]
  visit depth (way := #[]) (e := type) fun way xs c => do
    if ← xs.anyM isHypothesis then all.modify (·.push (← mkForallFVars (way ++ xs) c))
  all.get

/-- Has this type a value, as far as Lean finds out by itself: by an instance, or by a constructor whose parts have one? -/
partial def inhabited (type : Expr) (fuel := 4) : MetaM Bool := do
  if (← trySynthInstance (← mkAppM ``Nonempty #[type])) matches .some _ then return true
  if fuel == 0 then return false
  let type ← whnf type
  let .const n us := type.getAppFn | return false
  let .inductInfo i ← getConstInfo n | return false
  i.ctors.anyM fun c => do
    let t ← instantiateForall ((← getConstInfo c).instantiateTypeLevelParams us) (type.getAppArgs.extract 0 i.numParams)
    forallTelescope t fun xs _ => xs.allM fun x => do
      let t ← inferType x
      return !t.hasFVar && !(← isProp t) && (← inhabited t (fuel - 1))

def bind (x body : Expr) : MetaM Expr := do
  let .lam n t b _ ← mkLambdaFVars #[x] body | unreachable!
  mkAppM ``Exists #[.lam n t b .default]

/-- What a case has to show so that no hypothesis holds of nothing. One that goes further on the same way is enough. -/
def speaks (xs : Array Expr) : MetaM (Array Expr) := do
  let all ← IO.mkRef (#[] : Array (Array Expr × Expr))
  for x in xs do
    unless (← isHypothesis x) && (← x.fvarId!.getUserName) != itself do continue
    visit 1 (way := #[]) (e := ← inferType x) fun way ys _ => do
      let plain ← ys.allM fun y => do
        let t ← inferType y
        return !t.hasFVar && !(← isProp t) && (← inhabited t)
      unless plain do all.modify (·.push (way ++ ys, ← (way ++ ys).foldrM (bind · ·) (mkConst ``True)))
  let all ← all.get
  return (all.filter fun (w, _) => !all.any fun (v, _) => w.size < v.size && v.extract 0 w.size == w).map (·.2)

/-- `∃ x.., ¬ C`. A hypothesis stays only if something after it speaks of its proof. -/
def fails (xs : Array Expr) (conclusion : Expr) : MetaM Expr :=
  xs.foldrM (init := mkNot conclusion) fun x body => do
    if (← isHypothesis x) && !body.containsFVar x.fvarId! then return body else bind x body

/-- Is `type` a case for the place `of`? If so, what it does not show, or nothing. -/
def isCase (type of : Expr) : MetaM (Option (Option String)) := do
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
    for s in ← speaks xs do
      match_expr rest with
      | And a b => if a == s then rest := b else return some s!"does not show that a hypothesis speaks of anything: {← ppExpr s}"
      | _ => return some s!"does not show that a hypothesis speaks of anything: {← ppExpr s}"
    if !rest.hasFVar then return some "does not say what it covers"
    return some none

/-- Is it a statement about its arguments: a relation, a property, or a condition? -/
def isPredicate (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ t => return t.isProp

/-- What a statement without hypotheses denies outright, on its own, under `∧`, or for all values: each `X` of a `¬ X`. A "for
all" over a type of which nobody showed a value denies nothing. Where a type depends on the values before it, it is taken to have one. -/
partial def denied (type : Expr) : MetaM (Array Expr) :=
  forallTelescope type fun xs conclusion => do
    if ← xs.anyM isHypothesis then return #[]
    for x in xs do
      let t ← inferType x
      unless t.hasFVar || (← inhabited t) do return #[]
    match_expr conclusion with
    | And a b => return (← denied a) ++ (← denied b)
    | Not x => return #[x]
    | _ => return #[]

/-- `case% t covering E`, `case% t at 2 covering E`: the statement that shows a case for a place of the theorem `t`. With
`with` in place of `covering` it leaves out that the hypotheses speak of something, and is a case only where there is nothing to show. -/
def caseOf (t : Ident) (k : Nat) (e : Term) (all : Bool) : TermElabM Expr := do
  let found ← places (statement (← getConstInfo (← realizeGlobalConstNoOverload t)))
  if k == 0 || k > found.size then throwError "`{t.getId}` has {found.size} places with a hypothesis"
  let place := found[k - 1]!
  forallTelescope place fun xs conclusion => do
    let extra ← elabTermEnsuringType e (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    let shown ← if all then speaks xs else pure #[]
    let together := shown.foldr mkAnd (← instantiateMVars extra)
    return mkAnd (← xs.foldrM (bind · ·) together) (← fails xs conclusion)

elab "case% " t:ident " with " e:term : term => caseOf t 1 e false
elab "case% " t:ident " at " n:num " with " e:term : term => caseOf t n.getNat e false
elab "case% " t:ident " covering " e:term : term => caseOf t 1 e true
elab "case% " t:ident " at " n:num " covering " e:term : term => caseOf t n.getNat e true

end Shape
