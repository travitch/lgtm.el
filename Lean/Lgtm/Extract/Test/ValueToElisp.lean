module

public import Lgtm.Extract.Test.Gen
public import Lgtm.Extract.Names
public import Lgtm.Extract.Repr
public import Lgtm.Extract.SExpr

/-! # Values as elisp

Written straight from the runtime representation, not through `extractExpr`, so a
translator bug cannot cancel itself out.  Hash tables are built by the harness's
`lgtm-test--hash-table`, which puts bindings in the order given; they are given oldest first, so the
table's iteration order is the `Value`'s. -/

@[expose] public section

namespace Extract.Test

def elCall (f : String) (args : List SExpr) : SExpr := .list (.atom f :: args)

def elQuote (s : String) : SExpr := .atom ("'" ++ s)

def elStructName (td : TypeDecls) (n : String) : Except String String :=
  match td.ss.lookup n with
  | some sd => .ok (globalName sd.isPublic sd.name)
  | none => .error s!"no struct named {n}"

def elIndName (td : TypeDecls) (n : String) : Except String String :=
  match td.is.lookup n with
  | some d => .ok (globalName d.isPublic d.name)
  | none => .error s!"no inductive named {n}"

/-- A literal subexpression of a generated function body, as its value. -/
def litValue (td : TypeDecls) (e : Expression) : Except String Value :=
  match e.interp 1000 td {} with
  | .value v => .ok v
  | _ => .error "a generated function body holds something other than a literal"

mutual

/-- `v` at type `t` as an elisp form that evaluates to its representation.  Closures must be of the
shape `GenFn.body` builds; with `strictFn` false any other closure becomes `#'ignore` (non-nil, so
an unboxed option of it is still `some`), which is fine where the comparison ignores functions. -/
partial def _root_.Value.toElisp (td : TypeDecls) (strictFn : Bool) : Ty → Value → Except String SExpr
  | .bool, .bool b => .ok (.atom (if b then "t" else "nil"))
  | .int, .int n => .ok (.number n)
  | .string, .string s => .ok (.string s)
  | .opaque, .opaque n => .ok (elCall "list" [elQuote "lgtm-test-opaque", .number n])
  | .option _, .option none => .ok (.atom "nil")
  | .option t, .option (some v) => do
    let e ← Value.toElisp td strictFn t v
    return if t.optionBoxed then elCall "list" [e] else e
  | .except _ a, .except (.ok v) => do
    return elCall "vector" [elQuote "lgtm-except-ok", ← Value.toElisp td strictFn a v]
  | .except e _, .except (.error v) => do
    return elCall "vector" [elQuote "lgtm-except-error", ← Value.toElisp td strictFn e v]
  | .list _, .list [] => .ok (.atom "nil")
  | .list t, .list vs => do return elCall "list" (← vs.mapM (Value.toElisp td strictFn t))
  | .array t, .array vs => do return elCall "vector" (← vs.toList.mapM (Value.toElisp td strictFn t))
  | .tuple ts, .tuple vs =>
    if ts.length != vs.length then .error "a tuple of the wrong length"
    else do return elCall "vector" (← (ts.zip vs).mapM fun (t, v) => Value.toElisp td strictFn t v)
  | .hashmap kt vt, .hashmap kvs => do
    let pairs ← kvs.reverse.mapM fun (k, v) => do
      return elCall "cons" [← Value.toElisp td strictFn kt k, ← Value.toElisp td strictFn vt v]
    return elCall "lgtm-test--hash-table" [elCall "list" pairs]
  | .struct n, .struct m fvs => do
    if n != m then .error s!"a {m} value at type struct {n}"
    let some sd := td.ss.lookup n | .error s!"no struct named {n}"
    let el ← elStructName td n
    let slots ← sd.fields.mapM fun (f, t) => do
      let some v := fvs.lookup f | .error s!"{n} value without field {f}"
      Value.toElisp td strictFn t v
    return elCall (structCtorName el) slots
  | .ind n, .ind m c vs => do
    if n != m then .error s!"a {m} value at type inductive {n}"
    let some d := td.is.lookup n | .error s!"no inductive named {n}"
    let some ts := d.constructors.lookup c | .error s!"no constructor {n}.{c}"
    if ts.length != vs.length then .error s!"{n}.{c} with the wrong number of values"
    let tag := elQuote (ctorTagName (← elIndName td n) c)
    if ts.isEmpty then return tag
    return elCall "vector" (tag :: (← (ts.zip vs).mapM fun (t, v) => Value.toElisp td strictFn t v))
  | .fn _ r, .closure cb cg ps body =>
    match (do
      if !cb.isEmpty || !cg.isEmpty then throw "a closure that captures an environment"
      let b ← fnBody td ps r body
      return .list [.atom "lambda", .list (ps.map (.atom ·.1)), b] : Except String SExpr) with
    | .ok e => .ok e
    | .error m => if strictFn then .error m else .ok (.atom "#'ignore")
  | t, v => .error s!"value {v.show} does not have type {t}"

/-- A `GenFn.body`: an `if` chain on equalities with literal results. -/
partial def fnBody (td : TypeDecls) (ps : List (String × Ty)) (r : Ty) :
    Expression → Except String SExpr
  | .ite c a b => do
    return .list [.atom "if", ← fnCond td ps c, ← fnBody td ps r a, ← fnBody td ps r b]
  | e => do Value.toElisp td true r (← litValue td e)

partial def fnCond (td : TypeDecls) (ps : List (String × Ty)) : Expression → Except String SExpr
  | .boolLit b => .ok (.atom (if b then "t" else "nil"))
  | .boolAnd a b => do return .list [.atom "and", ← fnCond td ps a, ← fnCond td ps b]
  | .equals (.varRef x) k => do
    let some t := ps.lookup x | .error s!"unknown parameter {x}"
    return .list [.atom "equal", .atom x, ← Value.toElisp td true t (← litValue td k)]
  | _ => .error "a generated function condition of an unexpected shape"

end

end Extract.Test

end
