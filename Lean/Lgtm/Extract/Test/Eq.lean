module

public import Lgtm.Extract.Test.ValueToElisp

/-! # Type-directed comparison of elisp values

`eqAt t` is an elisp comparator for values of type `t`.  It hands a description of `t` to the
harness's `lgtm-test--eq`, which walks both values along it:
- `equal` at `bool`, `int`, `string` and `opaque`;
- options by their boxing (`Ty.optionBoxed`), lists and tuples element-wise;
- hash tables entry by entry, in iteration order;
- records slot-wise, inductives and excepts by their tags and data;
- `fn` positions always compare equal.

Struct and inductive descriptions name the type; `typeRegistry` tells the harness their slot and
constructor types, which is what lets recursive types be described finitely. -/

@[expose] public section

namespace Extract.Test

/-- The description of `t` that `lgtm-test--eq` reads (as quoted data). -/
partial def Ty.desc (td : TypeDecls) : Ty → Except String SExpr
  | .bool => .ok (.atom "bool")
  | .int => .ok (.atom "int")
  | .string => .ok (.atom "string")
  | .opaque => .ok (.atom "opaque")
  | .option t => do
    return .list [.atom "option", .atom (if t.optionBoxed then "t" else "nil"), ← Ty.desc td t]
  | .list t => do return .list [.atom "list", ← Ty.desc td t]
  | .array t => do return .list [.atom "array", ← Ty.desc td t]
  | .tuple ts => do return .list (.atom "tuple" :: (← ts.mapM (Ty.desc td)))
  | .hashmap k v => do return .list [.atom "hashmap", ← Ty.desc td k, ← Ty.desc td v]
  | .except e a => do return .list [.atom "except", ← Ty.desc td e, ← Ty.desc td a]
  | .fn .. => .ok (.atom "fn")
  | .struct n => do return .list [.atom "struct", .atom (← elStructName td n)]
  | .ind n => do return .list [.atom "ind", .atom (← elIndName td n)]

def quoteData (d : SExpr) : SExpr := .list [.atom "quote", d]

/-- A comparator `(lambda (a b) ...)` for values of type `t`. -/
def eqAt (td : TypeDecls) (t : Ty) : Except String SExpr := do
  return .list [.atom "lambda", .list [.atom "a", .atom "b"],
    .list [.atom "lgtm-test--eq", quoteData (← Ty.desc td t), .atom "a", .atom "b"]]

/-- Registers every struct's slot types and every inductive's constructors with the harness. -/
def typeRegistry (td : TypeDecls) : Except String (List SExpr) := do
  let ss ← td.ss.mapM fun (n, sd) => do
    return .list [.atom "lgtm-test--register-struct", elQuote (← elStructName td n),
      quoteData (.list (← sd.fields.mapM fun (_, t) => Ty.desc td t))]
  let is ← td.is.mapM fun (n, d) => do
    let el ← elIndName td n
    return .list [.atom "lgtm-test--register-ind", elQuote el,
      quoteData (.list (← d.constructors.mapM fun (c, ts) => do
        return .list (.atom (ctorTagName el c) :: (← ts.mapM (Ty.desc td)))))]
  return ss ++ is

end Extract.Test

end
