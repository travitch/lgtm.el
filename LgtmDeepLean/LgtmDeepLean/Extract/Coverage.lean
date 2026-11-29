module

public import LgtmDeepLean.Lang.TypeCheck
public import LgtmDeepLean.Extract.CallGraph
public import LgtmDeepLean.Extract.Guarantees

/-! # Checking that `unreachable` is guarded

Run before a default-mode extraction, which drops `unreachable` branches:
* every public function has a progress and a result theorem;
* every public function whose result type holds a `State` has a well-formedness theorem;
* every `unreachable` is a branch of a match or `ite`;
* every function containing one is covered: guarded by both theorems, or not a root and entered
  (called from outside its recursive group, or through a root member) only from covered functions
  (the least such set);
* an `unreachable` under a `lam` cannot be reached after the guarded call returns: no `fn` type
  occurs in the function's result type, and no `fn`-carrying value goes to a callback. -/

@[expose] public section

namespace Extract

/-- Whether a value of type `t` can hold a closure, looking through declared types. -/
partial def _root_.Ty.mentionsFn (td : TypeDecls) (seen : List String := []) : Ty → Bool
  | .fn .. => true
  | .option t | .list t | .array t => t.mentionsFn td seen
  | .except a b | .hashmap a b => a.mentionsFn td seen || b.mentionsFn td seen
  | .tuple ts => ts.any (·.mentionsFn td seen)
  | .struct s =>
    let k := "struct " ++ s
    !seen.contains k && match td.ss.lookup s with
      | some sd => sd.fields.any (·.2.mentionsFn td (k :: seen))
      | none => false
  | .ind i =>
    let k := "ind " ++ i
    !seen.contains k && match td.is.lookup i with
      | some d => d.constructors.any (·.2.any (·.mentionsFn td (k :: seen)))
      | none => false
  | _ => false

/-- Whether a value of type `t` holds a `State` without calling a function: written in `t`, not
looked up through declared types. -/
def _root_.Ty.holdsState : Ty → Bool
  | .struct s => s == "State"
  | .option t | .list t | .array t => t.holdsState
  | .except a b | .hashmap a b => a.holdsState || b.holdsState
  | .tuple ts => ts.attach.any fun ⟨t, _⟩ => t.holdsState
  | _ => false

/-- A subexpression with what is in scope there. -/
structure Site where
  ctx : Context
  locals : List String
  /-- Inside a `lam`. -/
  underLam : Bool
  /-- Directly a branch of a match or `ite`. -/
  inBranch : Bool
  expr : Expression

/-- Every subexpression of `e`, `e` first.  Contexts are extended as `Expression.inferE` does. -/
partial def sites (td : TypeDecls) (ctx : Context) (locals : List String) (underLam inBranch : Bool)
    (e : Expression) : Except String (List Site) := do
  let here : Site := { ctx, locals, underLam, inBranch, expr := e }
  let sub := sites td ctx locals underLam false
  let branch (ctx' : Context) (xs : List String) := sites td ctx' (xs ++ locals) underLam true
  let all (es : List Expression) : Except String (List Site) := do
    return (← es.mapM sub).flatten
  let rest ← match e with
    | .lam ps b => sites td (ps ++ ctx) (ps.map (·.1) ++ locals) true false b
    | .app f as => all (f :: as)
    | .boolLit _ | .intLit _ | .stringLit _ | .optionNone _ | .lnil _ | .hashmapEmpty .. |
      .unreachable .. | .varRef _ => pure []
    | .ite c a b => do return (← sub c) ++ (← branch ctx [] a) ++ (← branch ctx [] b)
    | .boolAnd a b | .boolOr a b | .equals a b | .lt a b | .le a b | .plus a b | .minus a b |
      .min a b | .max a b | .lcons a b | .listIndex a b | .listFilter a b | .listMap a b |
      .listFlatMap a b | .listFindIndex a b | .listSortOn a b | .listSortBy a b | .hashmapGet a b |
      .hashmapMap a b | .arrayIndex a b => all [a, b]
    | .boolNot a | .stringLength a | .optionSome a | .exceptOk _ a | .exceptError _ a |
      .listLength a | .listReverse a | .hashmapToList a | .structGet a _ | .tupleGet a _ |
      .arrayToList a | .arrayFromList a | .filePathFileName a => sub a
    | .hashmapPut m k v | .listFoldl m k v => all [m, k, v]
    | .let_ x v b => do
      let t ← v.inferE td ctx
      return (← sub v) ++ (← sites td ((x, t) :: ctx) (x :: locals) underLam false b)
    | .structNew _ fes => all (fes.map (·.2))
    | .structUpdate s fes => all (s :: fes.map (·.2))
    | .indNew _ _ as => all as
    | .tupleNew es => all es
    | .indMatch s alts => do
      let ctors ← match ← s.inferE td ctx with
        | .ind name => match td.is.lookup name with
          | some d => pure d.constructors
          | none => throw s!"no inductive named '{name}' is declared"
        | t => throw s!"a match needs a value of an inductive type, but its scrutinee has type {t}"
      let bs ← alts.mapM fun (c, xs, b) => do
        let ts := (ctors.lookup c).getD []
        branch (xs.zip ts ++ ctx) xs b
      return (← sub s) ++ bs.flatten
    | .optionMatch s n x b => do
      match ← s.inferE td ctx with
      | .option t => return (← sub s) ++ (← branch ctx [] n) ++ (← branch ((x, t) :: ctx) [x] b)
      | t => throw s!"an option match needs an option, but its scrutinee has type {t}"
    | .exceptMatch s x eb y ob => do
      match ← s.inferE td ctx with
      | .except et ot =>
        return (← sub s) ++ (← branch ((x, et) :: ctx) [x] eb) ++ (← branch ((y, ot) :: ctx) [y] ob)
      | t => throw s!"an except match needs an except, but its scrutinee has type {t}"
    | .listMatch s n h tl b => do
      match ← s.inferE td ctx with
      | .list t =>
        return (← sub s) ++ (← branch ctx [] n) ++
          (← branch ((h, t) :: (tl, .list t) :: ctx) [h, tl] b)
      | t => throw s!"a list match needs a list, but its scrutinee has type {t}"
  return here :: rest

/-- The ways into the strongly connected component `comp`: its callers outside it, and its members
that are roots (called from outside the program). -/
def sccEntries (cs : List (String × List String)) (roots : List String) (comp : List String) :
    List String :=
  let outside := (comp.flatMap fun f => (cs.lookup f).getD []).filter (!comp.contains ·)
  outside.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) [] ++
    comp.filter roots.contains

/-- The least set of covered functions: guarded ones, and non-roots whose component has an entry
and only covered entries.  Components are visited callers first, so one pass is the least fixpoint.

A component is judged as a unit: a call between its members happens inside an evaluation that
entered it through an entry, and a covered entry's evaluation produces a value, so nothing inside it
reaches `unreachable`.  A component with no entry is not covered, so it cannot justify itself. -/
def coveredFunctions (p : Program) (g : Guarantees) (roots : List String) : List String := Id.run do
  let cs := callers p
  let mut covered : List String := []
  for comp in (topoOrder p).reverse do
    covered := covered ++ comp.filter (g.info · |>.guarded)
    let es := sccEntries cs roots comp
    if !es.isEmpty && es.all covered.contains then
      covered := covered ++ comp.filter fun f => !roots.contains f && !covered.contains f
  return covered

/-- Why `f` is not covered, for the error message. -/
def uncoveredReason (p : Program) (g : Guarantees) (roots covered : List String) (f : String) :
    String :=
  let i := g.info f
  let theorems := if i.progress.isEmpty && i.result.isEmpty then "no progress or result theorem"
    else if i.progress.isEmpty then "no progress theorem (@[lgtm_progress])"
    else "no result theorem (@[lgtm_result])"
  let comp := ((topoOrder p).find? (·.contains f)).getD [f]
  let es := sccEntries (callers p) roots comp
  let names (xs : List String) := ", ".intercalate (xs.map (s!"'{·}'"))
  let into := if comp.length == 1 then "caller" else
    s!"entry to its recursive group ({names comp})"
  let callerPart :=
    if (p.funcDecls.find? (·.name == f)).any (·.isPublic) then "it is public"
    else if roots.contains f then "it is an extraction root"
    else if es.isEmpty then
      if comp.length == 1 then "nothing calls it" else "nothing outside its recursive group calls it"
    else s!"not every {into} is covered: {names (es.filter (!covered.contains ·))}"
  s!"it has {theorems} and {callerPart}"

/-- The guarantee checks above, given the extraction roots.  Every violation is reported, one per line. -/
def checkGuarantees (p : Program) (g : Guarantees) (roots : List String) : Except String Unit := do
  let td := p.typeDecls
  let gctx := Globals.types p.globals
  let globals := p.funcDecls.map (·.name)
  let mut errs : Array String := #[]
  for d in p.funcDecls do
    if d.isPublic && !(g.info d.name).guarded then
      errs := errs.push s!"public function '{d.name}' needs both a progress theorem \
        (@[lgtm_progress]) and a result theorem (@[lgtm_result])"
    if d.isPublic && d.resultType.holdsState && (g.info d.name).wellFormed.isEmpty then
      errs := errs.push s!"public function '{d.name}' returns a State, so it needs a theorem that \
        the State is well formed (@[lgtm_well_formed])"
  let covered := coveredFunctions p g roots
  for d in p.funcDecls do
    let ss ← (sites td (d.parameters ++ gctx) (d.parameters.map (·.1)) false false d.body).mapError
      fun m => s!"in '{d.name}': {m}"
    let unrs := ss.filter (·.expr.isUnreachable)
    if unrs.isEmpty then continue
    for s in unrs do
      if !s.inBranch then
        let why := match s.expr with | .unreachable _ w => w | _ => ""
        errs := errs.push s!"in '{d.name}': `unreachable` (\"{why}\") is not a branch of a match \
          or `if`, so it cannot be dropped"
    if !covered.contains d.name then
      errs := errs.push s!"'{d.name}' contains `unreachable` but is not covered: \
        {uncoveredReason p g roots covered d.name}"
    if unrs.any (·.underLam) then
      if d.resultType.mentionsFn td then
        errs := errs.push s!"in '{d.name}': an `unreachable` under a `fun` may be reached after \
          the call returns, since the result type {d.resultType} can hold a function"
      for s in ss do
        if let .app f as := s.expr then
          let isGlobal := match f with
            | .varRef x => !s.locals.contains x && globals.contains x
            | _ => false
          if isGlobal then continue
          for a in as do
            if let .ok t := a.inferE td s.ctx then
              if t.mentionsFn td then
                errs := errs.push s!"in '{d.name}': an `unreachable` under a `fun` may be \
                  reached after the call returns, since a value of type {t} is passed to a \
                  callback"
  if !errs.isEmpty then
    throw ("the guarantee checks failed:\n" ++
      "\n".intercalate (errs.toList.map ("  " ++ ·)))

end Extract

end
