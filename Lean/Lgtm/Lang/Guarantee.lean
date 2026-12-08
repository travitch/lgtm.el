module

public import Lean
public import LgtmDeepLean.Lang.Syntax.Scope
import LgtmDeepLean.Lang.Progress

/-! # Guarantee annotations

`@[lgtm_progress]` and `@[lgtm_result]` mark theorems as the guarantees of a model function, for
the extractor's `unreachable` checks (`@[lgtm_well_formed]`, below, for its well-formedness check).  The theorem's conclusion is a conjunction, one conjunct of
which is
* `¬Stuck td (FuncDecl.callEnv F gs args) (FuncDecl.body F)` for `@[lgtm_progress]`;
* `∃ v, FuncDecl.Apply F td gs args w` for `@[lgtm_result]`, where `w` may be any term (it is `v`
  itself, or e.g. `.list cs`), possibly among further conjuncts under the `∃`.

`F` is the Lean constant an `lgtm` command declared and `args` a list of distinct bound variables of
the theorem, one per parameter of `F`: the theorem holds for every argument, and its hypotheses are
the preconditions.  One theorem may carry both attributes.

`@[lgtm_well_formed]` marks a theorem that `F` keeps states well formed: one of its hypotheses is
`FuncDecl.Apply F td gs args r` and one conjunct of its conclusion is `State.WellFormed td s`, for a
bound variable `s` occurring in `r` (e.g. `r` is `s` or `.except (.ok s)`).  The `Apply` hypothesis
is not recorded among the preconditions. -/

open Lean Meta

public section

/-- What a guarantee theorem says of its function. -/
inductive GuaranteeRole where
  /-- The body is not stuck. -/
  | progress
  /-- The call has a value. -/
  | result
  /-- A state the call returns is well formed. -/
  | wellFormed
  deriving Inhabited, BEq, Repr

/-- One guarantee theorem, as the attribute recorded it. -/
structure GuaranteeEntry where
  irName : String
  role : GuaranteeRole
  theoremName : Name
  /-- The theorem's hypotheses, pretty-printed on one line each. -/
  hypotheses : List String
  deriving Inhabited

initialize guaranteeExt : SimplePersistentEnvExtension GuaranteeEntry (List GuaranteeEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => s ++ [e]
    addImportedFn := fun as => as.foldl (fun s a => s ++ a.toList) []
  }

/-- Every guarantee recorded so far, imported ones first. -/
def getGuaranteeEntries [Monad m] [MonadEnv m] : m (List GuaranteeEntry) := do
  return guaranteeExt.getState (← getEnv)

/-- The conjuncts of `e`, `∧` taken apart all the way down. -/
partial def conjuncts (e : Expr) : List Expr :=
  match e.consumeMData.and? with
  | some (a, b) => conjuncts a ++ conjuncts b
  | none => [e.consumeMData]

/-- `d` in `FuncDecl.body d`, as an application or a projection. -/
def funcBodyArg? (e : Expr) : Option Expr :=
  match e.consumeMData with
  | .proj ``FuncDecl _ d => some d
  | e => if e.isAppOfArity ``FuncDecl.body 1 then some e.appArg! else none

/-- The elements of a list literal. -/
partial def listLiteral? (e : Expr) : Option (List Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    (listLiteral? e.appArg!).map (e.appFn!.appArg!.consumeMData :: ·)
  else none

/-- The function and argument list of the conjunct of `concl` that `role` asks for. -/
def findGuaranteeConjunct (role : GuaranteeRole) (concl : Expr) : MetaM (Option (Expr × Expr)) := do
  for c in conjuncts concl do
    match role with
    | .progress =>
      let some s := c.not? | continue
      let s := s.consumeMData
      unless s.isAppOfArity ``Stuck 3 do continue
      let args := s.getAppArgs
      let env := args[1]!.consumeMData
      unless env.isAppOfArity ``FuncDecl.callEnv 3 do continue
      let f := env.getAppArgs[0]!
      let some f' := funcBodyArg? args[2]! | continue
      unless f.consumeMData == f'.consumeMData do continue
      return some (f, env.getAppArgs[2]!)
    | .result =>
      unless c.isAppOfArity ``Exists 2 do continue
      let found ← lambdaTelescope c.appArg! fun _ body => do
        for b in conjuncts body do
          if b.isAppOfArity ``FuncDecl.Apply 5 then
            let as := b.getAppArgs
            return some (as[0]!, as[3]!)
        return none
      if found.isSome then return found
    | .wellFormed => pure ()
  return none

/-- The hypothesis among `xs` that is `FuncDecl.Apply F td gs args r` with `r` holding a variable
some conjunct of `concl` says is `State.WellFormed`, with its function and argument list. -/
def findWellFormedApply (xs : Array Expr) (concl : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let states := (conjuncts concl).filterMap fun c =>
    if c.isAppOfArity `State.WellFormed 2 then
      let s := c.appArg!.consumeMData
      if s.isFVar then some s.fvarId! else none
    else none
  for x in xs do
    let t := (← instantiateMVars (← inferType x)).consumeMData
    unless t.isAppOfArity ``FuncDecl.Apply 5 do continue
    let as := t.getAppArgs
    if states.any (as[4]!.containsFVar ·) then return some (x, as[0]!, as[3]!)
  return none

def roleDescription : GuaranteeRole → String
  | .progress => "¬Stuck td (FuncDecl.callEnv F gs args) (FuncDecl.body F)"
  | .result => "∃ v, FuncDecl.Apply F td gs args v"
  | .wellFormed => "State.WellFormed td s"

/-- Check that `thm` is a guarantee of kind `role` and record it. -/
def addGuarantee (role : GuaranteeRole) (decl : Name) : MetaM Unit := do
  let info ← getConstInfo decl
  let thm := privateToUserName decl
  -- With asynchronous proofs the constant need not be a `thmInfo` yet.
  unless (info matches .thmInfo _ || info matches .axiomInfo _) && (← isProp info.type) do
    throwError "a guarantee must be a theorem, but '{thm}' is not one"
  forallTelescope info.type fun xs concl => do
    let (applyHyp, f, args) ← if role == .wellFormed then
        let some r ← findWellFormedApply xs concl
          | throwError "'{thm}' has no hypothesis `FuncDecl.Apply F td gs args r` for a conjunct \
              `{roleDescription role}` of its conclusion, with `s` a variable occurring in `r`"
        pure (some r.1, r.2)
      else
        let some r ← findGuaranteeConjunct role concl
          | throwError "the conclusion of '{thm}' has no conjunct of the form \
              `{roleDescription role}`"
        pure (none, r)
    let f := f.consumeMData
    let some fName := f.constName?
      | throwError "the function in '{thm}' must be a declared constant, not `{f}`"
    let scope ← getLgtmScope
    -- The last entry: a `forward` declaration comes before the definition.
    let some (irName, d) := (scope.entries.filterMap fun e => match e.decl with
        | .fn d => if e.leanName == fName then some (e.irName, d) else none
        | _ => none).getLast?
      | throwError "'{fName}' is not a function an `@[lgtm] def` declared"
    let some as := listLiteral? args
      | throwError "the arguments in '{thm}' must be a list literal of variables, not `{args}`"
    unless as.length == d.parameters.length do
      throwError "'{irName}' takes {d.parameters.length} argument(s), but '{thm}' gives it \
        {as.length}"
    for a in as do
      unless a.isFVar && xs.contains a do
        throwError "every argument in '{thm}' must be a variable the theorem quantifies over, \
          not `{a}`"
    let ids := as.map (·.fvarId!)
    let distinct := ids.foldl (fun acc i => if acc.contains i then acc else acc ++ [i]) []
    unless ids.length == distinct.length do
      throwError "the arguments in '{thm}' must be distinct variables"
    -- Hypotheses name the arguments by `F`'s parameter names, and every constant in full.
    let lctx := (ids.zip d.parameters).foldl (fun l (i, (p, _)) => l.setUserName i p.toName)
      (← getLCtx)
    let mut hyps := #[]
    for x in xs do
      if applyHyp == some x then continue
      let t ← inferType x
      if ← isProp t then
        let fmt ← withLCtx lctx (← getLocalInstances) <|
          withTheReader Core.Context (fun c => { c with openDecls := [], currNamespace := .anonymous })
            (ppExpr t)
        let s := toString (fmt.pretty 100000)
        hyps := hyps.push (" ".intercalate ((s.splitToList Char.isWhitespace).filter (!·.isEmpty)))
    modifyEnv fun env => guaranteeExt.addEntry env
      { irName, role, theoremName := thm, hypotheses := hyps.toList }

def registerGuaranteeAttr (name : Name) (role : GuaranteeRole) (descr : String) : IO Unit :=
  registerBuiltinAttribute {
    name, descr
    applicationTime := .afterTypeChecking
    add := fun decl _ kind => do
      unless kind == .global do throwError "`@[{name}]` must be global"
      (addGuarantee role decl).run'
  }

initialize
  registerGuaranteeAttr `lgtm_progress .progress
    "a theorem that an `lgtm` function's body is not stuck"
  registerGuaranteeAttr `lgtm_result .result
    "a theorem that a call of an `lgtm` function has a value"
  registerGuaranteeAttr `lgtm_well_formed .wellFormed
    "a theorem that an `lgtm` function keeps states well formed"

end
