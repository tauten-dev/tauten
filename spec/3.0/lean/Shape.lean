import Lean.Elab.Command
/-!
The shape of a statement: which hypotheses a theorem has, whether another theorem shows a case for it, and what a
theorem rejects. `Audit.lean` writes this down for `../pages`. Nothing here is about the design.

A **case** for a theorem `∀ x.., H.. → C` is a proof of

    (∃ x.. H.., E) ∧ ∃ x.., ¬ C

The first half is one case in which all hypotheses hold together; `E` is what the author says of it, to show that it is
no empty one. The second half says that the conclusion can fail, so it is not true by itself, and the hypotheses are
needed. The author writes `theorem t.case : case% t with E := ..`, where `E` may use the names of the variables of `t`, and
the statement is computed from `t`. So a case for other hypotheses than those of `t` is no case for `t`.
-/
open Lean Meta Elab Term

namespace Shape

/-- The statement of a constant, in the lowest universes. -/
def statement (info : ConstantInfo) : Expr :=
  info.type.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => .zero)

def isHypothesis (x : Expr) : MetaM Bool := do isProp (← inferType x)

def bind (x body : Expr) : MetaM Expr := do
  let .lam n t b _ ← mkLambdaFVars #[x] body | unreachable!
  mkAppM ``Exists #[.lam n t b .default]

/-- `∃ x.., ¬ C`. A hypothesis stays only if something after it speaks of its proof. -/
def fails (xs : Array Expr) (conclusion : Expr) : MetaM Expr :=
  xs.foldrM (init := mkNot conclusion) fun x body => do
    if (← isHypothesis x) && !body.containsFVar x.fvarId! then return body else bind x body

/-- How many hypotheses a statement has before its conclusion. -/
def hypotheses (type : Expr) : MetaM Nat :=
  forallTelescope type fun xs _ => return (← xs.filterM isHypothesis).size

/-- Is `type` a case for `of`? -/
def isCase (type of : Expr) : MetaM Bool := do
  let_expr And together failing := type | return false
  forallTelescope of fun xs conclusion => do
    let mut rest := together
    for x in xs do
      let_expr Exists _ p := rest | return false
      let .lam _ t body _ := p | return false
      unless t == (← inferType x) do return false
      rest := body.instantiate1 x
    return failing == (← fails xs conclusion)

/-- Is it a statement about its arguments: a relation, a property, or a condition? -/
def isPredicate (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ t => return t.isProp

/-- The constants in each `¬ X` that a statement without hypotheses says outright: on its own, under `∧`, or for all values. -/
partial def denied (type : Expr) : MetaM (Array (Array Name)) :=
  forallTelescope type fun xs conclusion => do
    if ← xs.anyM isHypothesis then return #[]
    match_expr conclusion with
    | And a b => return (← denied a) ++ (← denied b)
    | Not x => return #[x.getUsedConstants]
    | _ => return #[]

/-- `case% t with E`: the statement that shows a case for the theorem `t`. -/
elab "case% " t:ident " with " e:term : term => do
  let info ← getConstInfo (← realizeGlobalConstNoOverload t)
  forallTelescope (statement info) fun xs conclusion => do
    let extra ← elabTermEnsuringType e (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    let together ← xs.foldrM (bind · ·) (← instantiateMVars extra)
    return mkAnd together (← fails xs conclusion)

end Shape
