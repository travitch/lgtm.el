module

public import LgtmDeepLean.Lang.TypeCheck
public import LgtmDeepLean.Extract.Names
public import LgtmDeepLean.Extract.Options
public import LgtmDeepLean.Extract.Repr
public import LgtmDeepLean.Extract.SExpr

/-! # Translating expressions to elisp

Contexts are extended under binders exactly as `Expression.inferE` extends them, so the type of any
subexpression can be inferred where its representation depends on it. -/

@[expose] public section

namespace Extract

/-- Extraction state: the counter fresh temporaries are numbered from. -/
abbrev ExtractM := StateT Nat (Except String)

/-- What names resolve to while translating a body. -/
structure Scope where
  /-- Each global function's IR name with its elisp name. -/
  globals : List (String × String) := []
  /-- IR names bound locally, innermost first.  They shadow globals. -/
  locals : List String := []
  deriving Inhabited

def Scope.bind (s : Scope) (xs : List String) : Scope :=
  { s with locals := xs ++ s.locals }

def Scope.isLocal (s : Scope) (x : String) : Bool :=
  s.locals.contains x

/-- A fresh temporary. -/
def fresh : ExtractM String :=
  modifyGet fun n => (tempName n, n + 1)

def liftExcept {α : Type} (r : Except String α) : ExtractM α :=
  StateT.lift r

/-- `"'s"`, a quoted symbol. -/
def quoted (s : String) : SExpr := .atom ("'" ++ s)

/-- `"#'s"`, a function reference. -/
def fnRef (s : String) : SExpr := .atom ("#'" ++ s)

/-- `(KW BINDS BODY)` for `let` or `let*`, one binding per line. -/
def letForm (kw : String) (binds : List SExpr) (body : SExpr) : SExpr :=
  let bl := match binds with
    | b :: rest@(_ :: _) => .block [b] (kw.length + 3) rest
    | bs => .list bs
  .block [.atom kw, bl] 2 [body]

/-- The bindings and body of a `let*` built by `letForm`. -/
def letStarParts? : SExpr → Option (List SExpr × SExpr)
  | .block [.atom "let*", .list bs] 2 [b] => some (bs, b)
  | .block [.atom "let*", .block [b1] 7 rest] 2 [b] => some (b1 :: rest, b)
  | _ => none

/-- `(let* BINDS BODY)`, merged into `BODY` when that is itself a `let*`; `BODY` when there is
nothing to bind. -/
def letStar (binds : List SExpr) (body : SExpr) : SExpr :=
  if binds.isEmpty then body
  else match letStarParts? body with
    | some (bs', b) => letForm "let*" (binds ++ bs') b
    | none => letForm "let*" binds body

def binding (x : String) (e : SExpr) : SExpr := .list [.atom x, e]

/-- The elisp name of a binder that is never referenced: `_`-prefixed, so the byte-compiler does
not warn about it.  IR names that already start with `_` keep a single one. -/
def unusedName (x : String) : String :=
  "_" ++ kebab (x.dropWhile (· == '_')).toString

/-- Whether `x` occurs free in an expression.  Binders shadow exactly as in `Expression.inferE`. -/
partial def _root_.Expression.mentions (x : String) : Expression → Bool
  | .lam ps b => !(ps.any (·.1 == x)) && b.mentions x
  | .app f as => f.mentions x || as.any (·.mentions x)
  | .boolLit _ | .intLit _ | .stringLit _ | .optionNone _ | .lnil _ | .hashmapEmpty .. |
    .unreachable .. => false
  | .ite c a b => c.mentions x || a.mentions x || b.mentions x
  | .boolAnd a b | .boolOr a b | .equals a b | .lt a b | .le a b | .plus a b | .minus a b |
    .min a b | .max a b | .lcons a b | .listIndex a b | .listFilter a b | .listMap a b |
    .listFlatMap a b | .listFindIndex a b | .listSortOn a b | .listSortBy a b | .hashmapGet a b |
    .hashmapMap a b | .arrayIndex a b => a.mentions x || b.mentions x
  | .boolNot a | .stringLength a | .optionSome a | .exceptOk _ a | .exceptError _ a |
    .listLength a | .listReverse a | .hashmapToList a | .structGet a _ | .tupleGet a _ |
    .arrayToList a | .arrayFromList a | .filePathFileName a =>
    a.mentions x
  | .hashmapPut m k v | .listFoldl m k v => m.mentions x || k.mentions x || v.mentions x
  | .let_ y e b => e.mentions x || (y != x && b.mentions x)
  | .varRef y => y == x
  | .structNew _ fes => fes.any (·.2.mentions x)
  | .structUpdate e fes => e.mentions x || fes.any (·.2.mentions x)
  | .indNew _ _ as => as.any (·.mentions x)
  | .tupleNew es => es.any (·.mentions x)
  | .indMatch s alts => s.mentions x || alts.any fun (_, xs, b) => !xs.contains x && b.mentions x
  | .optionMatch s n y b => s.mentions x || n.mentions x || (y != x && b.mentions x)
  | .exceptMatch s y eb z ob =>
    s.mentions x || (y != x && eb.mentions x) || (z != x && ob.mentions x)
  | .listMatch s n h t b => s.mentions x || n.mentions x || (h != x && t != x && b.mentions x)

/-- Every name an expression binds, anywhere in it. -/
partial def _root_.Expression.binders : Expression → List String
  | .lam ps b => ps.map (·.1) ++ b.binders
  | .app f as => f.binders ++ as.flatMap (·.binders)
  | .boolLit _ | .intLit _ | .stringLit _ | .optionNone _ | .lnil _ | .hashmapEmpty .. |
    .unreachable .. | .varRef _ => []
  | .ite c a b => c.binders ++ a.binders ++ b.binders
  | .boolAnd a b | .boolOr a b | .equals a b | .lt a b | .le a b | .plus a b | .minus a b |
    .min a b | .max a b | .lcons a b | .listIndex a b | .listFilter a b | .listMap a b |
    .listFlatMap a b | .listFindIndex a b | .listSortOn a b | .listSortBy a b | .hashmapGet a b |
    .hashmapMap a b | .arrayIndex a b => a.binders ++ b.binders
  | .boolNot a | .stringLength a | .optionSome a | .exceptOk _ a | .exceptError _ a |
    .listLength a | .listReverse a | .hashmapToList a | .structGet a _ | .tupleGet a _ |
    .arrayToList a | .arrayFromList a | .filePathFileName a => a.binders
  | .hashmapPut m k v | .listFoldl m k v => m.binders ++ k.binders ++ v.binders
  | .let_ y e b => y :: e.binders ++ b.binders
  | .structNew _ fes => fes.flatMap (·.2.binders)
  | .structUpdate e fes => e.binders ++ fes.flatMap (·.2.binders)
  | .indNew _ _ as => as.flatMap (·.binders)
  | .tupleNew es => es.flatMap (·.binders)
  | .indMatch s alts => s.binders ++ alts.flatMap fun (_, xs, b) => xs ++ b.binders
  | .optionMatch s n y b => s.binders ++ n.binders ++ y :: b.binders
  | .exceptMatch s y eb z ob => s.binders ++ y :: eb.binders ++ z :: ob.binders
  | .listMatch s n h t b => s.binders ++ n.binders ++ h :: t :: b.binders

def _root_.Expression.isUnreachable : Expression → Bool
  | .unreachable .. => true
  | _ => false

/-- Whether evaluating `e` can have no effect and cannot fail, so it may be moved past other
operands: a variable, a literal or a `lam`. -/
def _root_.Expression.isAtomic : Expression → Bool
  | .varRef _ | .boolLit _ | .intLit _ | .stringLit _ | .optionNone _ | .lnil _ | .lam .. => true
  | _ => false

/-- The elisp names for binders `xs` scoping over `body`, in order.  A name repeated after its first
occurrence is shadowed by it (`List.lookup` finds the first), so it and every unused binder get a
`_`-prefixed name, which keeps the byte-compiler quiet. -/
def binderNames (xs : List String) (body : Expression) : ExtractM (List String) := do
  let mut out := #[]
  let mut seen : List String := []
  for x in xs do
    if seen.contains x then
      out := out.push ("_" ++ (← fresh))
    else if body.mentions x then
      out := out.push (localName x)
    else
      out := out.push (unusedName x)
    seen := x :: seen
  return out.toList

/-- Operands given in evaluation order, each with whether it is atomic, combined by `build`, which
receives one form per operand in the same order.  `order` lists the operands in the order the
elisp form `build` makes evaluates them.  If that would evaluate the non-atomic operands in another
order, or not exactly once each, they are bound first with `let*` in evaluation order. -/
def sequenced (ops : List (SExpr × Bool)) (order : List Nat) (build : List SExpr → SExpr) :
    ExtractM SExpr := do
  let nonAtomic := (List.range ops.length).filter fun i => !(ops[i]?.map (·.2)).getD true
  -- A local that `build` drops would be an unused variable to the byte-compiler.
  let dropped := ((List.range ops.length).zip ops).filterMap fun (i, (s, atomic)) =>
    match s with
    | .atom a =>
      if !atomic || order.contains i || a == "t" || a == "nil" || a.startsWith "#'" then none
      else some s
    | _ => none
  let use (b : SExpr) : SExpr :=
    if dropped.isEmpty then b else .list [.atom "progn", .list (.atom "ignore" :: dropped), b]
  if order.filter nonAtomic.contains == nonAtomic then
    return use (build (ops.map (·.1)))
  let mut binds := #[]
  let mut forms := #[]
  for (i, (s, atomic)) in (List.range ops.length).zip ops do
    if atomic then
      forms := forms.push s
    else
      let t ← fresh
      let name := if order.contains i then t else "_" ++ t
      binds := binds.push (binding name s)
      forms := forms.push (.atom name)
  return letStar binds.toList (use (build forms.toList))

def structElispName (td : TypeDecls) (name : String) : Except String String :=
  match td.ss.lookup name with
  | some sd => .ok (globalName sd.isPublic sd.name)
  | none => .error s!"no struct named '{name}' is declared"

def indElispName (td : TypeDecls) (name : String) : Except String String :=
  match td.is.lookup name with
  | some d => .ok (globalName d.isPublic d.name)
  | none => .error s!"no inductive named '{name}' is declared"

/-- The prelude three-way comparator for an orderable type, as a function value. -/
partial def cmpFn : Ty → Except String SExpr
  | .int => .ok (fnRef "lgtm--cmp-int")
  | .string => .ok (fnRef "lgtm--cmp-string")
  | .option t => do
    let c ← cmpFn t
    .ok (.list [.atom "apply-partially", fnRef "lgtm--cmp-option",
      .atom (if t.optionBoxed then "t" else "nil"), c])
  | .list t => do .ok (.list [.atom "apply-partially", fnRef "lgtm--cmp-list", ← cmpFn t])
  | .tuple ts => do
    .ok (.list [.atom "apply-partially", fnRef "lgtm--cmp-tuple",
      .list (.atom "list" :: (← ts.mapM cmpFn))])
  | t => .error s!"values of type {t} cannot be ordered"

/-- A three-way comparison of `a` and `b` at an orderable type. -/
def cmpCall (t : Ty) (a b : SExpr) : Except String SExpr :=
  match t with
  | .int => .ok (.list [.atom "lgtm--cmp-int", a, b])
  | .string => .ok (.list [.atom "lgtm--cmp-string", a, b])
  | .option u => do
    .ok (.list [.atom "lgtm--cmp-option", .atom (if u.optionBoxed then "t" else "nil"),
      ← cmpFn u, a, b])
  | .list u => do .ok (.list [.atom "lgtm--cmp-list", ← cmpFn u, a, b])
  | .tuple us => do .ok (.list [.atom "lgtm--cmp-tuple", .list (.atom "list" :: (← us.mapM cmpFn)), a, b])
  | t => .error s!"values of type {t} cannot be ordered"

def unreachableForm (why : String) : SExpr :=
  .list [.atom "signal", quoted "lgtm-unreachable", .list [.atom "list", .string why]]

/-- Translate `e`, whose free variables have the types `ctx` gives and resolve as `scope` says. -/
partial def extractExpr (opts : ExtractOptions) (td : TypeDecls) (ctx : Context) (scope : Scope) :
    Expression → ExtractM SExpr := fun e => do
  let go := extractExpr opts td ctx scope
  let infer (e : Expression) : ExtractM Ty := liftExcept (e.inferE td ctx)
  /- A form whose operands are evaluated left to right, as `Eval` evaluates them. -/
  let call (f : String) (es : List Expression) : ExtractM SExpr := do
    return .list (.atom f :: (← es.mapM go))
  /- The scrutinee as a form that may be evaluated repeatedly, and how to bind it first. -/
  let scrutinee (s : Expression) : ExtractM (SExpr × (SExpr → SExpr)) := do
    match s with
    | .varRef x => if scope.isLocal x then return (.atom (localName x), id) else pure ()
    | _ => pure ()
    let t ← fresh
    let form ← go s
    return (.atom t, fun body => letForm "let" [binding t form] body)
  /- `fs`, the translation of `s`, evaluated for its effects only and then `body`.  An atomic `s` is
  dropped; a local is kept as `(ignore x)` so it is not an unused variable. -/
  let evalThen (s : Expression) (fs body : SExpr) : SExpr :=
    match s, fs with
    | .varRef x, .atom a =>
      if scope.isLocal x then .block [.atom "progn", .list [.atom "ignore", .atom a]] 2 [body]
      else body
    | _, _ => if s.isAtomic then body else .block [.atom "progn", fs] 2 [body]
  /- The scrutinee of a destructuring with no test: its name, and its binding if it needs one. -/
  let destructured (s : Expression) : ExtractM (SExpr × List SExpr) := do
    match s with
    | .varRef x => if scope.isLocal x then return (.atom (localName x), []) else pure ()
    | _ => pure ()
    let t ← fresh
    return (.atom t, [binding t (← go s)])
  /- Dropping `unreachable` branches is the default; error mode keeps every branch. -/
  let drop := !opts.unreachableAsError
  match e with
  | .lam ps body => do
    let names ← binderNames (ps.map (·.1)) body
    let b ← extractExpr opts td (ps ++ ctx) (scope.bind (ps.map (·.1))) body
    return .block [.atom "lambda", .list (names.map .atom)] 2 [b]
  | .app f args => do
    match f with
    | .varRef g =>
      if !scope.isLocal g then
        match scope.globals.lookup g with
        | some el => return .list (.atom el :: (← args.mapM go))
        | none => throw s!"no variable named '{g}' is in scope"
      else
        return .list (.atom "funcall" :: .atom (localName g) :: (← args.mapM go))
    | _ => return .list (.atom "funcall" :: (← go f) :: (← args.mapM go))
  | .boolLit b => return .atom (if b then "t" else "nil")
  | .ite c a b => do
    let fc ← go c
    if drop then
      match a.isUnreachable, b.isUnreachable with
      | true, true => throw "both branches of an `if` are `unreachable`"
      | true, false => return evalThen c fc (← go b)
      | false, true => return evalThen c fc (← go a)
      | false, false => pure ()
    return .block [.atom "if", fc] 4 [← go a, ← go b]
  | .boolAnd a b => call "and" [a, b]
  | .boolOr a b => call "or" [a, b]
  | .boolNot a => call "not" [a]
  | .equals a b => call "equal" [a, b]
  | .lt a b | .le a b => do
    let strict := match e with | .lt .. => true | _ => false
    let t ← infer a
    let fa ← go a
    let fb ← go b
    match t with
    | .int => return .list [.atom (if strict then "<" else "<="), fa, fb]
    | .string =>
      if strict then return .list [.atom "string<", fa, fb]
      else return .list [.atom "not", .list [.atom "string-greaterp", fa, fb]]
    | _ =>
      return .list [.atom (if strict then "<" else "<="), ← liftExcept (cmpCall t fa fb), .number 0]
  | .let_ x v body => do
    let t ← infer v
    let fv ← go v
    let b ← extractExpr opts td ((x, t) :: ctx) (scope.bind [x]) body
    let name := if body.mentions x then localName x else unusedName x
    return letStar [binding name fv] b
  | .varRef x =>
    if scope.isLocal x then return .atom (localName x)
    else match scope.globals.lookup x with
      | some el => return fnRef el
      | none => throw s!"no variable named '{x}' is in scope"
  | .stringLength a => call "length" [a]
  -- `option string` is unboxed: `nil` or the string.
  | .filePathFileName a => call "lgtm--file-path-file-name" [a]
  | .structNew name fes => do
    let sd ← liftExcept (match td.ss.lookup name with
      | some sd => .ok sd | none => .error s!"no struct named '{name}' is declared")
    let el ← liftExcept (structElispName td name)
    let ops ← fes.mapM fun (_, fe) => do return (← go fe, fe.isAtomic)
    let idx := (List.range fes.length).zip (fes.map (·.1))
    let order ← sd.fields.mapM fun (f, _) =>
      match idx.find? (·.2 == f) with
      | some (i, _) => pure i
      | none => throw s!"struct '{name}' is built without its field '{f}'"
    sequenced ops order fun forms =>
      .list (.atom (structCtorName el) :: order.map fun i => forms[i]!)
  | .structGet s f => do
    match ← infer s with
    | .struct name =>
      let el ← liftExcept (structElispName td name)
      return .list [.atom (structAccessorName el f), ← go s]
    | t => throw s!"a field read needs a struct, but what is read here has type {t}"
  | .structUpdate s fes => do
    match ← infer s with
    | .struct name =>
      let sd ← liftExcept (match td.ss.lookup name with
        | some sd => .ok sd | none => .error s!"no struct named '{name}' is declared")
      let el ← liftExcept (structElispName td name)
      let ops ← (s :: fes.map (·.2)).mapM fun fe => do return (← go fe, fe.isAtomic)
      let idx := (List.range fes.length).zip (fes.map (·.1))
      -- `FieldValues.update` takes the first binding the update gives a field.
      let slots : List (String × Option Nat) := sd.fields.map fun (f, _) =>
        (f, (idx.find? fun (p : Nat × String) => p.2 == f).map fun p => p.1 + 1)
      let order := slots.map fun (_, j) => j.getD 0
      sequenced ops order fun forms =>
        .list (.atom (structCtorName el) :: slots.map fun (f, j) =>
          match j with
          | some j => forms[j]!
          | none => .list [.atom (structAccessorName el f), forms[0]!])
    | t => throw s!"a struct update needs a struct, but what is updated here has type {t}"
  | .indNew name c args => do
    let el ← liftExcept (indElispName td name)
    let tag := ctorTagName el c
    if args.isEmpty then return quoted tag
    return .list (.atom "vector" :: quoted tag :: (← args.mapM go))
  | .indMatch s alts => do
    match ← infer s with
    | .ind name =>
      let d ← liftExcept (match td.is.lookup name with
        | some d => .ok d | none => .error s!"no inductive named '{name}' is declared")
      let el ← liftExcept (indElispName td name)
      let ctorTys (c : String) : ExtractM (List Ty) := liftExcept (match d.constructors.lookup c with
          | some ts => .ok ts
          | none => .error s!"'{c}' is not a constructor of the type being matched on")
      let live := if drop then alts.filter (!·.2.2.isUnreachable) else alts
      if live.isEmpty && !alts.isEmpty then
        throw "every alternative of a match is `unreachable`"
      -- One alternative left: destructure it without testing the tag.
      if let [(c, xs, body)] := live then
        if live.length < alts.length then
          let ts ← ctorTys c
          let used := (List.range xs.length).zip xs |>.filter fun (i, x) =>
            body.mentions x && !(xs.take i).contains x
          if used.isEmpty then
            let fs ← go s
            return evalThen s fs (← extractExpr opts td (xs.zip ts ++ ctx) (scope.bind xs) body)
          let (sv, sb) ← destructured s
          let b ← extractExpr opts td (xs.zip ts ++ ctx) (scope.bind xs) body
          let binds := used.map fun (i, x) =>
            binding (localName x) (.list [.atom "aref", sv, .number (i + 1)])
          return if sb.isEmpty then letForm "let" binds b else letStar (sb ++ binds) b
      let fs ← go s
      let clauses ← live.mapM fun (c, xs, body) => do
        let ts ← liftExcept (match d.constructors.lookup c with
          | some ts => .ok ts
          | none => .error s!"'{c}' is not a constructor of the type being matched on")
        let names ← binderNames xs body
        let b ← extractExpr opts td (xs.zip ts ++ ctx) (scope.bind xs) body
        let tag := ctorTagName el c
        let pat := if ts.isEmpty then quoted tag
          else .atom ("`[" ++ String.intercalate " " (tag :: names.map ("," ++ ·)) ++ "]")
        return .block [pat] 1 [b]
      return .block [.atom "pcase", fs] 2 clauses
    | t => throw s!"a match needs a value of an inductive type, but its scrutinee has type {t}"
  | .intLit n => return .number n
  | .plus a b => call "+" [a, b]
  | .minus a b => call "-" [a, b]
  | .min a b => call "min" [a, b]
  | .max a b => call "max" [a, b]
  | .stringLit s => return .string s
  | .optionNone _ => return .atom "nil"
  | .optionSome a => do
    let t ← infer a
    if t.optionBoxed then call "list" [a] else go a
  | .optionMatch s nbody x sbody => do
    match ← infer s with
    | .option t =>
      if drop && (nbody.isUnreachable || sbody.isUnreachable) then
        if nbody.isUnreachable && sbody.isUnreachable then
          throw "both branches of an option match are `unreachable`"
        let fs ← go s
        if sbody.isUnreachable then return evalThen s fs (← go nbody)
        let names ← binderNames [x] sbody
        let sb ← extractExpr opts td ((x, t) :: ctx) (scope.bind [x]) sbody
        let v := if t.optionBoxed then .list [.atom "car", fs] else fs
        return letStar [binding names.head! v] sb
      let (sv, wrap) ← scrutinee s
      let nb ← go nbody
      let sb ← extractExpr opts td ((x, t) :: ctx) (scope.bind [x]) sbody
      let sb := if sbody.mentions x then
          let v := if t.optionBoxed then .list [.atom "car", sv] else sv
          letForm "let" [binding (localName x) v] sb
        else sb
      return wrap (.block [.atom "if", sv] 4 [sb, nb])
    | t => throw s!"an option match needs an option, but its scrutinee has type {t}"
  | .exceptOk _ a => return .list [.atom "vector", quoted "lgtm-except-ok", ← go a]
  | .exceptError _ a => return .list [.atom "vector", quoted "lgtm-except-error", ← go a]
  | .exceptMatch s x ebody y obody => do
    match ← infer s with
    | .except et ot =>
      if drop && (ebody.isUnreachable || obody.isUnreachable) then
        if ebody.isUnreachable && obody.isUnreachable then
          throw "both branches of an except match are `unreachable`"
        let fs ← go s
        let (y', t', b') := if ebody.isUnreachable then (y, ot, obody) else (x, et, ebody)
        let names ← binderNames [y'] b'
        let b ← extractExpr opts td ((y', t') :: ctx) (scope.bind [y']) b'
        return letStar [binding names.head! (.list [.atom "aref", fs, .number 1])] b
      let fs ← go s
      let xn ← binderNames [x] ebody
      let yn ← binderNames [y] obody
      let eb ← extractExpr opts td ((x, et) :: ctx) (scope.bind [x]) ebody
      let ob ← extractExpr opts td ((y, ot) :: ctx) (scope.bind [y]) obody
      return .block [.atom "pcase", fs] 2 [
        .block [.atom ("`[lgtm-except-error ," ++ xn.head! ++ "]")] 1 [eb],
        .block [.atom ("`[lgtm-except-ok ," ++ yn.head! ++ "]")] 1 [ob]]
    | t => throw s!"an except match needs an except, but its scrutinee has type {t}"
  | .lnil _ => return .atom "nil"
  | .lcons h t => call "cons" [h, t]
  | .listMatch s nbody hd tl cbody => do
    match ← infer s with
    | .list t =>
      if drop && (nbody.isUnreachable || cbody.isUnreachable) then
        if nbody.isUnreachable && cbody.isUnreachable then
          throw "both branches of a list match are `unreachable`"
        if cbody.isUnreachable then
          let fs ← go s
          return evalThen s fs (← go nbody)
        let useHd := cbody.mentions hd
        let useTl := tl != hd && cbody.mentions tl
        if !useHd && !useTl then
          let fs ← go s
          return evalThen s fs
            (← extractExpr opts td ((hd, t) :: (tl, .list t) :: ctx) (scope.bind [hd, tl]) cbody)
        let (sv, sb) ← destructured s
        let cb ← extractExpr opts td ((hd, t) :: (tl, .list t) :: ctx) (scope.bind [hd, tl]) cbody
        let binds := (if useHd then [binding (localName hd) (.list [.atom "car", sv])] else []) ++
          (if useTl then [binding (localName tl) (.list [.atom "cdr", sv])] else [])
        -- `let`, not `let*`: the head may shadow the scrutinee's name.
        return if sb.isEmpty then letForm "let" binds cb else letStar (sb ++ binds) cb
      let (sv, wrap) ← scrutinee s
      let nb ← go nbody
      let cb ← extractExpr opts td ((hd, t) :: (tl, .list t) :: ctx) (scope.bind [hd, tl]) cbody
      -- The head shadows a tail of the same name.
      let binds := (if cbody.mentions hd then [binding (localName hd) (.list [.atom "car", sv])]
          else []) ++
        (if tl != hd && cbody.mentions tl then [binding (localName tl) (.list [.atom "cdr", sv])]
          else [])
      let cb := if binds.isEmpty then cb else letForm "let" binds cb
      return wrap (.block [.atom "if", sv] 4 [cb, nb])
    | t => throw s!"a list match needs a list, but its scrutinee has type {t}"
  | .listIndex l i => do
    match ← infer l with
    | .list t =>
      let r ← call "lgtm--list-index" [l, i]
      return if t.optionBoxed then r else .list [.atom "car", r]
    | t => throw s!"a list index needs a list, but what is indexed here has type {t}"
  | .listFilter l f | .listMap l f | .listFlatMap l f => do
    let ops := [(← go l, l.isAtomic), (← go f, f.isAtomic)]
    sequenced ops [1, 0] fun
      | [fl, ff] => match e with
        | .listFilter .. => .list [.atom "seq-filter", ff, fl]
        | .listMap .. => .list [.atom "mapcar", ff, fl]
        | _ => .list [.atom "apply", fnRef "append", .list [.atom "mapcar", ff, fl]]
      | _ => .atom "nil"
  | .listLength l => call "length" [l]
  | .listFindIndex l f => call "lgtm--list-find-idx" [l, f]
  | .listReverse l => call "reverse" [l]
  | .listSortOn l f => do
    match ← infer f with
    | .fn _ r => return .list [.atom "lgtm--sort-on", ← go l, ← go f, ← liftExcept (cmpFn r)]
    | t => throw s!"`sortOn` needs a projection, but its second operand has type {t}"
  -- `EListSortBy` evaluates the comparison on every pair; error mode does too, so that one
  -- reaching `unreachable` signals.
  | .listSortBy l f =>
    call (if opts.unreachableAsError then "lgtm--sort-by-checked" else "lgtm--sort-by") [l, f]
  -- `seq-reduce` calls its function with the accumulator first, as `EListFoldl` does.
  | .listFoldl l i f => do
    let ops := [(← go l, l.isAtomic), (← go i, i.isAtomic), (← go f, f.isAtomic)]
    sequenced ops [2, 0, 1] fun
      | [fl, fi, ff] => .list [.atom "seq-reduce", ff, fl, fi]
      | _ => .atom "nil"
  | .arrayIndex a i => do
    match ← infer a with
    | .array t =>
      let r ← call "lgtm--array-index" [a, i]
      return if t.optionBoxed then r else .list [.atom "car", r]
    | t => throw s!"an array index needs an array, but what is indexed here has type {t}"
  | .arrayToList a => return .list [.atom "append", ← go a, .atom "nil"]
  | .arrayFromList l => call "vconcat" [l]
  | .hashmapEmpty .. => return .list [.atom "make-hash-table", .atom ":test", fnRef "equal"]
  | .hashmapPut m k v => call "lgtm--hash-map-insert" [m, k, v]
  | .hashmapGet m k => do
    match ← infer m with
    | .hashmap _ vt =>
      call (if vt.optionBoxed then "lgtm--hash-map-get-boxed" else "lgtm--hash-map-get") [m, k]
    | t => throw s!"`m[k]` needs a hashmap, but what is looked up in here has type {t}"
  | .hashmapMap m f => call "lgtm--hash-map-map" [m, f]
  | .hashmapToList m => call "lgtm--hash-map-to-list" [m]
  | .tupleNew es => call "vector" es
  | .tupleGet a i => return .list [.atom "aref", ← go a, .number i]
  | .unreachable _ why =>
    if drop then
      throw s!"`unreachable` (\"{why}\") is not a branch of a match or `if`, so it cannot be \
        dropped"
    return unreachableForm why

/-- Run a translation with temporaries numbered from 0. -/
def ExtractM.run' {α : Type} (m : ExtractM α) : Except String α :=
  (StateT.run' m 0)

end Extract

end
