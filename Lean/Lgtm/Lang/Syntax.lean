module

public import Lgtm.Lang.IR
public import Lgtm.Lang.TypeCheck
meta import Lgtm.Lang.IR
meta import Lgtm.Lang.TypeCheck
public meta import Lgtm.Lang.IR.ToExpr
public meta import Lgtm.Lang.Syntax.Scope

/-! # Surface syntax for the IR

Notation for `Ty`, `Expression` and the declarations, e.g. `fun (x : int) => x + 1`, `g(x)`,
`x :: xs`.

Entry points:

* `[lgtm_ty| (int) -> string]` elaborates to a `Ty`.
* `[lgtm| fun (x : int) => x + 1]` elaborates to an `Expression`.
* `@[lgtm] def` is a command that declares a `FuncDecl`.
* `@[lgtm] structure` is a command that declares a `StructDecl`.
* `@[lgtm] inductive` is a command that declares an `InductiveDecl`.
* `@[lgtm, forward] def` is a command that declares a signature and nothing else, for two
  declarations that call each other.
* `@[lgtm, public_api] def | structure | inductive` is `@[lgtm] ...` with `isPublic` set.
* `@[lgtm, private_api] def` is `@[lgtm] def` with `isExported` set.

The commands are shaped like the Lean declarations they generate (attribute, `def`/`structure`/
`inductive`, fields or constructors one per line under `where`) so that grammar-based Lean tooling
can read them, but signatures and bodies are the DSL's: `(x : int)` is a `FuncDecl` parameter, not a
Lean binder.

`[lgtm_body| ...]` is internal: `@[lgtm] def` generates it so the body is read under the
declaration's own context.  See "What the commands do besides declare".

A bare *term* is not checked: `[lgtm| 1 + "a"]` and `[lgtm| x + 1]` (free `x`) are fine.  A
*declaration* is checked against the declarations in scope, and errors are reported on the offending
token or innermost ill-typed subexpression.  That is why the elaborators build values rather than
syntax: one pass sees both the value and its source.  `Program.check` remains the authority.

Scoping is the IR's: an identifier is a `varRef` of its own name, never a Lean variable.  Splice a
Lean `Expression` or `Ty` with `~(...)`.

[tag:lgtm_dotted_ident] A dotted identifier `Foo.bar` is the IR name `Foo.bar` if an `lgtm` command declared it (in this or
an imported module, see `Lgtm.Lang.Syntax.Scope`), and otherwise the field `bar` of variable `Foo`.

[tag:lgtm_dsl_keywords] The DSL keywords (`bool`, `int`, `string`, `list`, `array`, `option`,
`except`, `hashmap`, `tuple`, `true`, `false`, `some`, `none`, `ok`, `error`, `not`, `unreachable`,
`var`, `struct`, `new`, `as`) are declared with `&` (non-reserved), so they remain usable as Lean
identifiers.  Inside DSL terms they are keywords, not variables; `var "true"` etc. reaches a
variable with such a name.  `@[lgtm]` is a single token and `forward` uses `&`, so `lgtm` stays a
usable name too.  `let`, `with`, `match`, `inductive`, `if`, `then` and `else` are already reserved by
Lean, so they are plain symbols.

[tag:lgtm_builtin_call_names] Builtin operations (`List.map(xs, f)`, `Map.insert(m, k, v)`,
`Comparable.min(a, b)`, ...) are not keywords or grammar forms: they parse as an ordinary call of a
dotted identifier, and `Builtin.ofName?` recognises the name in the call case of
`elabLgtmExprCore`.  So only *calling* such a name is taken: `List.map` alone is an ordinary
identifier, and a declaration with that name is called as `var "List.map"(xs)`.  Being calls, they
bind like application and need no parentheses around operands, including `fun`s:
`List.sortOn(xs, fun (x : int) => 0 - x)`.  The name fixes the operation, so the elaborated
`Expression.prim` never depends on an inferred type (unlike `m[k]`).
-/

/-! `behavior := symbol` makes the category try its `&` symbol parsers on identifiers; without it
`&"int"` would never match. -/

declare_syntax_cat lgtmTy (behavior := symbol)

declare_syntax_cat lgtmExpr (behavior := symbol)

/-! ## Types

Function types are uncurried: `(int, string) -> int`, `() -> int`.

Type arguments of `list`, `option`, `except`, `hashmap` etc. are at `max`, so `hashmap string list int`
maps to lists and a function-typed argument needs parentheses: `option ((int) -> int)`.  These
types carry their parameters rather than naming a declaration, so there is no `lgtm` command or
`TypeDecls` entry for them. -/

syntax :max &"bool" : lgtmTy

syntax :max &"int" : lgtmTy

syntax :max &"string" : lgtmTy

/-- An elisp object the core only stores and passes along; not comparable. -/
syntax :max "opaque" : lgtmTy

syntax :max &"list" lgtmTy:max : lgtmTy

/-- An array, extracted to an elisp vector with constant-time indexing.  Built with
`Array.fromList(xs)`, read back with `Array.toList(a)`. -/
syntax :max &"array" lgtmTy:max : lgtmTy

syntax :max &"option" lgtmTy:max : lgtmTy

/-- `except ε α`: error type first, as in Lean's `Except ε α`. -/
syntax :max &"except" lgtmTy:max lgtmTy:max : lgtmTy

/-- `hashmap k v`: a finite map from `k` keys to `v` values. -/
syntax :max &"hashmap" lgtmTy:max lgtmTy:max : lgtmTy

/-- `tuple(int, string)`; `tuple()` is the empty tuple type.  Parenthesized and comma-separated
because the arity is variable, so components need no parentheses of their own. -/
syntax :max &"tuple" "(" lgtmTy,* ")" : lgtmTy

/-- `struct Point` names a declared struct; `struct "my-struct"` is for names that are not Lean
identifiers. -/
syntax :max &"struct" ident : lgtmTy

syntax :max &"struct" str : lgtmTy

/-- `inductive Color` names a declared inductive type; the string form works as for `struct`. -/
syntax :max "inductive " ident : lgtmTy

syntax :max "inductive " str : lgtmTy

syntax :max "(" lgtmTy ")" : lgtmTy

syntax :20 "(" lgtmTy,* ")" " -> " lgtmTy:20 : lgtmTy

syntax :max "~" "(" term ")" : lgtmTy

syntax :max "[lgtm_ty| " lgtmTy "]" : term

/-! ## Elaborating a DSL term

Forms are elaborated to values (`Ty`, `Expression`) and turned into Lean terms with `ToExpr`
(`Lgtm.Lang.IR.ToExpr`), so the commands can check a declaration while still holding its syntax.

A splice `~(e)` is a Lean term with possibly no value yet (`Eval/Tests.lean` splices free
variables).  It is elaborated to an `Expr`, stands in the value as a marker variable, and is put
back by `plugSplices`.  A declaration containing a splice is not checked inline; `Program.check`
sees it after Lean evaluates it. -/

open Lean

/-- Reserved prefix of splice marker names (`var "~splice#0"`, `struct "~splice#0"`).  `~` starts no
Lean identifier, so a marker can only be written deliberately via the string form. -/
meta def spliceMarker : String := "~splice#"

meta def spliceVar (i : Nat) : String := s!"{spliceMarker}{i}"

private meta def spliceIndex? (s : String) : Option Nat :=
  if s.startsWith spliceMarker then (s.drop spliceMarker.length).toNat? else none

/-- Replace splice markers by the spliced terms.  Done on the `Expr`, where a marker has a single
shape, rather than on the value, which would need a case per IR form. -/
meta def plugSplices (splices : Array Expr) (e : Expr) : Expr :=
  if splices.isEmpty then e
  else
    e.replace fun sub =>
      match sub with
      | .app (.const c _) (.lit (.strVal s)) =>
          if c == ``Expression.varRef || c == ``Ty.struct then
            (spliceIndex? s).bind fun i => splices[i]?
          else
            none
      | _ => none

meta structure LgtmElabState where
  splices : Array Expr := #[]
  /-- Set once an error is reported; the term is then not type checked, since the type checker would
  re-report the same mistake one form further out. -/
  reported : Bool := false
  /-- Every subexpression with its source syntax and context, in completion order (children before
  parents), so the first ill-typed entry is the innermost.  `Expression.inferE` does not know source
  positions; this maps its failure back.  Recorded only for declarations. -/
  nodes : Array (Syntax × Expression × Context) := #[]

/-- Names are always resolved (a dotted identifier's meaning depends on it), but unknown names are
reported only when `report` is set, i.e. for declarations; fragments may mention anything. -/
meta structure LgtmElabCtx where
  scope : LgtmScope
  /-- The declaration being elaborated, so it can refer to itself (recursion, self-referential
  struct fields).  Holds only what has been read so far (signature, type name), which is all a
  mention needs. -/
  extra : LgtmScope := {}
  report : Bool
  /-- A `[lgtm| ...]` fragment: nothing checks it afterwards, so a literal whose type cannot be
  inferred is an error even though `report` is off [ref:lgtm_expected_types]. -/
  fragment : Bool := false

meta def LgtmElabCtx.allGlobals (ctx : LgtmElabCtx) : Globals := ctx.scope.globals ++ ctx.extra.globals

meta def LgtmElabCtx.allStructs (ctx : LgtmElabCtx) : Structs := ctx.scope.structs ++ ctx.extra.structs

meta def LgtmElabCtx.allInductives (ctx : LgtmElabCtx) : Inductives :=
  ctx.scope.inductives ++ ctx.extra.inductives

meta def LgtmElabCtx.allTypeDecls (ctx : LgtmElabCtx) : TypeDecls where
  ss := ctx.allStructs
  is := ctx.allInductives

/-- `TermElabM` underneath because splices are elaborated as Lean terms. -/
meta abbrev LgtmElabM :=
  ReaderT LgtmElabCtx (StateRefT LgtmElabState Elab.TermElabM)

/-- Record a const info node linking `ref` to the Lean constant generated for `irName`, giving
goto-definition and hover docs.  No-op for names no command declared (parameters, `let`s). -/
private meta def addIrNameInfo (ref : Syntax) (irName : String) : LgtmElabM Unit := do
  let ctx ← read
  let some entry := (ctx.extra.find? irName).orElse fun _ => ctx.scope.find? irName | return
  if (← getEnv).contains entry.leanName then
    Elab.addConstInfo ref entry.leanName

/-- Make hovering `ref` show its DSL type `t`.

Uses `DelabTermInfo` because its `mkDocString?` allows arbitrary hover text; a `TermInfo` would show
the Lean type, which is just `Ty`. -/
meta def addTyInfo (ref : Syntax) (t : Ty) : Elab.TermElabM Unit := do
  -- This hover replaces the form's parser docstring, so keep that docstring below the type.
  let formDoc? ← findDocString? (← getEnv) ref.getKind
  let text := s!"```lgtm\n{t.render}\n```" ++ (formDoc?.map (s!"\n***\n" ++ ·)).getD ""
  Elab.pushInfoLeaf <| .ofDelabTermInfo {
    elaborator := `Lgtm.tyInfo
    stx := ref
    lctx := .empty
    expectedType? := none
    expr := toExpr t
    mkDocString? := some fun _ => return text
  }

/-- Placeholder type for a binder whose bound expression has no type (ill-typed `let` value or
`match` scrutinee).  Harmless: that expression is an earlier ill-typed node and is what gets
reported.  Also what a literal whose type could not be inferred is annotated with.

A struct no declaration names, so a type inferred through it is recognisably not a real one
(`Ty.mentionsUnknown`) and is not used as an expected type [ref:lgtm_expected_types]. -/
meta def unknownTy : Ty := .struct "<unknown type>"

meta partial def Ty.mentionsUnknown : Ty → Bool
  | .option t | .list t | .array t => t.mentionsUnknown
  | .except a b | .hashmap a b => a.mentionsUnknown || b.mentionsUnknown
  | .tuple ts => ts.any Ty.mentionsUnknown
  | .fn ps r => ps.any Ty.mentionsUnknown || r.mentionsUnknown
  | t => t == unknownTy
private meta def reportAt (ref : Syntax) (message : String) : LgtmElabM Unit := do
  if (← read).report then
    logErrorAt ref message
    modify fun s => { s with reported := true }

/-- Elaborate the spliced term `t` at type `ty`; returns its marker name. -/
private meta def elabSplice (t : Term) (ty : Name) : LgtmElabM String := do
  let e ← Elab.Term.elabTerm t (mkConst ty)
  let i := (← get).splices.size
  modify fun s => { s with splices := s.splices.push e }
  return spliceVar i

/-- Report at `ref` unless `name` is a struct in scope (with a hint if it is an inductive). -/
private meta def checkStructName (ref : Syntax) (name : String) : LgtmElabM Unit := do
  let ctx ← read
  if (ctx.allStructs.lookup name).isSome then
    addIrNameInfo ref name
    return
  if (ctx.allInductives.lookup name).isSome then
    reportAt ref s!"'{name}' is an inductive type, not a struct: write `inductive {name}`"
  else
    reportAt ref
      (withSuggestion name (ctx.allStructs.map Prod.fst) s!"no struct named '{name}' is declared")

/-- Dual of `checkStructName`. -/
private meta def checkIndName (ref : Syntax) (name : String) : LgtmElabM Unit := do
  let ctx ← read
  if (ctx.allInductives.lookup name).isSome then
    addIrNameInfo ref name
    return
  if (ctx.allStructs.lookup name).isSome then
    reportAt ref s!"'{name}' is a struct, not an inductive type: write `struct {name}`"
  else
    reportAt ref
      (withSuggestion name (ctx.allInductives.map Prod.fst)
        s!"no inductive named '{name}' is declared")

meta partial def elabLgtmTy (stx : TSyntax `lgtmTy) : LgtmElabM Ty := do
  match stx with
  | `(lgtmTy| bool) => return .bool
  | `(lgtmTy| int) => return .int
  | `(lgtmTy| string) => return .string
  | `(lgtmTy| opaque) => return .opaque
  | `(lgtmTy| list $t) => return .list (← elabLgtmTy t)
  | `(lgtmTy| array $t) => return .array (← elabLgtmTy t)
  | `(lgtmTy| option $t) => return .option (← elabLgtmTy t)
  | `(lgtmTy| except $e $t) => return .except (← elabLgtmTy e) (← elabLgtmTy t)
  | `(lgtmTy| hashmap $k $v) => return .hashmap (← elabLgtmTy k) (← elabLgtmTy v)
  | `(lgtmTy| tuple($ts,*)) => return .tuple (← ts.getElems.toList.mapM elabLgtmTy)
  | `(lgtmTy| struct $n:ident) => do
      let name := n.getId.toString
      checkStructName n name
      return .struct name
  | `(lgtmTy| struct $n:str) => do
      checkStructName n n.getString
      return .struct n.getString
  | `(lgtmTy| inductive $n:ident) => do
      let name := n.getId.toString
      checkIndName n name
      return .ind name
  | `(lgtmTy| inductive $n:str) => do
      checkIndName n n.getString
      return .ind n.getString
  | `(lgtmTy| ($t)) => elabLgtmTy t
  | `(lgtmTy| ($ts,*) -> $r) =>
      return .fn (← ts.getElems.toList.mapM elabLgtmTy) (← elabLgtmTy r)
  | `(lgtmTy| ~($t)) => return .struct (← elabSplice t ``Ty)
  | _ => throwErrorAt stx "not a type of the `lgtm` language"

/-- Run `x` against the current scope, returning the final state too. -/
meta def LgtmElabM.run' (report : Bool) (x : LgtmElabM α) (extra : LgtmScope := {}) :
    Elab.TermElabM (α × LgtmElabState) := do
  let scope ← getLgtmScope
  StateRefT'.run (x.run { scope, extra, report }) {}

/-- `toExpr v` with splices plugged back in. -/
meta def lgtmTerm [ToExpr α] (v : α) (st : LgtmElabState) : Expr :=
  plugSplices st.splices (toExpr v)

elab_rules : term
  | `([lgtm_ty| $t]) => do
      let (v, st) : Ty × LgtmElabState ← LgtmElabM.run' (report := false) (elabLgtmTy t)
      return lgtmTerm v st

/-! ## Expressions

Precedence, loosest first: `||`, `&&`, comparisons (`==`, `<`, `<=`), `::`, `+`/`-`, application.
So `1 + 2 :: xs` is `(1 + 2) :: xs` and `x :: xs == ys` compares lists.  Comparisons are
non-associative: `a == b == c` is a parse error.

A list literal may carry its element type, as `listNil` does: `[1, 2 : int]`, and `[: int]` for
empty.

[tag:lgtm_type_annotations] Forms may annotate exactly the types their contents cannot determine:
`none : int`, `[: int]`, `hashmap(string, int)`, `unreachable "why" : int`, and for `ok(1) : string`
/ `error("no") : int` the *other* half of the `except` type.  `some(e)` and `tuple(...)` need
none.  Annotations are types at `max`, so a function type needs parentheses
(`none : ((int) -> int)`).  Inside a list literal a trailing `: T` annotates the last element if it
can: `[none : int]` is a list of `none : int`, so write `[(none) : option int]` for the other
reading.

[tag:lgtm_expected_types] The annotation on `none`, lists, `ok`, `error` and `unreachable` can be
left off; the elaborator then fills it in, so the `Expression` is the same as for the annotated
form.  It is
bidirectional: each form is elaborated with the type its position expects, if one is known (the
declared result type, a parameter or field type, a sibling branch or `==` operand, a builtin's
scheme as far as the other operands fix it).  Siblings that need an expected type are elaborated
after those that do not (`needsExpected`), so `if c then (none) else (some(1))` works.  Where
nothing fixes the type, the literal is reported with a request for the annotation.

For later full unification: expected types are only decomposed by the `expected*` helpers and
literal types are only decided by `literalTy`, which are what holes and a solver would replace.

Struct forms: `new Point { x = 1, y = 2 }`, `p.x`, `{ p with x := 1 }`.  A dotted identifier `p.x`
is one Lean token, split into a `varRef` plus `structGet`s unless it is a declared IR name
[ref:lgtm_dotted_ident].  The postfix `.` reads fields of non-names (`f(1).x`, `(var "s").x`) and of
declared names (`(var "Foo.bar").baz`). -/

syntax :max ident : lgtmExpr

syntax :max num : lgtmExpr

syntax :max str : lgtmExpr

/-- A `bool` literal.  Keyword [ref:lgtm_dsl_keywords]. -/
syntax :max &"true" : lgtmExpr

syntax :max &"false" : lgtmExpr

syntax :max "(" lgtmExpr ")" : lgtmExpr

syntax :max "~" "(" term ")" : lgtmExpr

/-- `var "x"` is the variable `x`, for IR names that are not Lean identifiers. -/
syntax :max &"var" str : lgtmExpr

syntax :max "[" lgtmExpr,* " : " lgtmTy "]" : lgtmExpr

/-- `[1, 2]`, and `[]` for empty: the element type is inferred [ref:lgtm_expected_types]. -/
syntax :max "[" lgtmExpr,* "]" : lgtmExpr

/-- Boolean negation.  Binds like application: `not b && c` is `(not b) && c`.  The only prefix
keyword operation [ref:lgtm_dsl_keywords]. -/
syntax :max &"not" lgtmExpr:max : lgtmExpr

syntax :max lgtmExpr:max noWs "(" lgtmExpr,* ")" : lgtmExpr

/-- `new Point { x = 1, y = 2 }`: all fields, in any order. -/
syntax :max &"new" ident "{" (ident " = " lgtmExpr),* "}" : lgtmExpr

syntax :max &"new" str "{" (ident " = " lgtmExpr),* "}" : lgtmExpr

/-- `e.field` for an `e` that is not a bare name [ref:lgtm_dotted_ident]. -/
syntax :max lgtmExpr:max noWs "." noWs ident : lgtmExpr

/-- Struct update `{ p with x := 1, y := 2 }`.  Uses `:=` like Lean's update syntax (whereas `new`
uses `=`). -/
syntax :max "{" lgtmExpr " with " (ident " := " lgtmExpr),* "}" : lgtmExpr

/-- Constructor application `new Color.Rgb(255, 0, 0)`; parentheses are required even when empty
(`new Color.Red()`).  The identifier must have exactly two components; `new "my-type" "Red"(1)` is
for names that are not Lean identifiers. -/
syntax :max &"new" ident "(" lgtmExpr,* ")" : lgtmExpr

syntax :max &"new" str str "(" lgtmExpr,* ")" : lgtmExpr

/-- The option holding `e` [ref:lgtm_type_annotations]. -/
syntax :max &"some" "(" lgtmExpr ")" : lgtmExpr

/-- The empty option at the given type [ref:lgtm_type_annotations]. -/
syntax :max &"none" " : " lgtmTy:max : lgtmExpr

/-- The empty option at the expected type [ref:lgtm_expected_types]. -/
syntax :max &"none" : lgtmExpr

/-- `ok(1) : string` is a successful `except string int`; `error("no") : int` a failed one.  The
annotation is the half the value does not determine [ref:lgtm_type_annotations]. -/
syntax :max &"ok" "(" lgtmExpr ")" " : " lgtmTy:max : lgtmExpr

syntax :max &"error" "(" lgtmExpr ")" " : " lgtmTy:max : lgtmExpr

/-- `ok(e)` and `error(e)` with the other half taken from the expected type
[ref:lgtm_expected_types]. -/
syntax :max &"ok" "(" lgtmExpr ")" : lgtmExpr

syntax :max &"error" "(" lgtmExpr ")" : lgtmExpr

/-- A branch that is never reached, at the type its sibling branches have
[ref:lgtm_type_annotations].  `Eval` has no rule for it; proofs rule it out with
`Eval.not_unreachable`. -/
syntax :max &"unreachable" str " : " lgtmTy:max : lgtmExpr

/-- `unreachable "why"` at the expected type, usually its sibling branch's
[ref:lgtm_expected_types]. -/
syntax :max &"unreachable" str : lgtmExpr

/-- `hashmap(string, int)` is the empty map from `string` to `int` [ref:lgtm_type_annotations]. -/
syntax :max &"hashmap" "(" lgtmTy ", " lgtmTy ")" : lgtmExpr

/-- `m[k]` is a map lookup (`Map.get?`), `xs[i]` a list or array index (`List.get?`, `Array.get?`);
all return an `option`.

The only form whose elaboration depends on an inferred type: a `list` or `array` operand is indexed,
anything else (including an operand with no type, e.g. a free variable in a fragment) is looked up.

No space is allowed before `[` (`m [1 : int]` is a list literal).  Chained `xs[i][j]` over a
`list list int` does not check: the first index returns an `option`, so the second is a lookup. -/
syntax :max lgtmExpr:max noWs "[" lgtmExpr "]" : lgtmExpr

/-! ### Builtin operations

All written as calls [ref:lgtm_builtin_call_names]; types are checked by the type checker.

Lists:
- `List.reverse(xs)`, `List.length(xs)` (an `int`).
- `List.map(xs, f)` with `f : (a) -> b`; `List.flatMap(xs, f)` with `f : (a) -> list b`, results
  concatenated.
- `List.filter(xs, f)` and `List.findIndex(xs, f)` with `f : (a) -> bool`; `findIndex` returns the
  first matching position as `option int` and stops at the first match.
- `List.sortOn(xs, f)` with `f : (a) -> k`, `k` orderable [ref:orderable_types];
  `List.sortBy(xs, f)` with a less-than `f : (a, a) -> bool`, so any element type works.  Both are
  stable.
- `List.foldl(xs, init, f)` with `f : (acc, a) -> acc`.

Hashmaps:
- `Map.insert(m, k, v)` replaces any existing binding; keys must be comparable.
- `Map.map(m, f)` with `f : (k, v) -> w` (takes the key too).
- `Map.toList(m)`: one `tuple(k, v)` per binding, in the map's order [ref:hashmap_binding_order].

Arrays: `Array.fromList(xs)`, `Array.toList(a)`, and `a[i]` (indexing as for lists).

Paths: `FilePath.fileName(s)`, the last POSIX path component as `option string`; `none` if it is
empty, `.` or `..` (`String.posixFileName`).

Ints: `Comparable.min(a, b)`, `Comparable.max(a, b)`, `int`-only despite the name. -/

/-- `tuple(1, "a")`; `tuple()` is the empty tuple.  Needs no annotation
[ref:lgtm_type_annotations]. -/
syntax :max &"tuple" "(" lgtmExpr,* ")" : lgtmExpr

/-- Tuple projection `t.0`.  The index is a literal, so an out-of-range index is a type error.
Projections do not chain without parentheses (`(t.0).1`), since Lean tokenizes `0.1` as a
decimal. -/
syntax :max lgtmExpr:max noWs "." noWs num : lgtmExpr

/-- One alternative of a `match`: `| Ctor(x, y) => e`, or `| Ctor => e` for no arguments.

`none`, `some`, `error` and `ok` are parsed as keywords so the editor highlights them; `elabLgtmExpr`
converts them back to identifiers. -/
public syntax lgtmAlt :=
  " | " (&"none" <|> &"some" <|> &"error" <|> &"ok" <|> ident) ("(" ident,* ")")? " => " lgtmExpr

/-- `match c with | Red => 0 | Rgb(r, g, b) => r` matches on an inductive value; alternatives list the
constructors in declaration order.  Alternatives extend as far right as possible, so a nested
`match` needs parentheses.

[tag:lgtm_two_case_match] Alternatives `none`/`some` make an `optionMatch` and `error`/`ok` an
`exceptMatch`.  These forms hold exactly two cases, so both are required, in that order.
Consequently an inductive with a constructor named `none`, `some`, `error` or `ok` cannot be matched
with this syntax; splice `~(Expression.indMatch ...)` instead. -/
syntax :10 "match " lgtmExpr " with" lgtmAlt* : lgtmExpr

/-! List-match alternatives (`[]`, `hd :: tl`) are a separate category from `lgtmAlt`, so a list
match is recognised by the parser and cannot clash with constructor names. -/
declare_syntax_cat lgtmListAlt

syntax " | " "[" "]" " => " lgtmExpr : lgtmListAlt

/-- `| hd :: tl => e` binds the head at the element type and the tail at the list type. -/
syntax " | " ident " :: " ident " => " lgtmExpr : lgtmListAlt

/-- `match xs with | [] => 0 | hd :: tl => hd`.  Both alternatives are required, in that order
[ref:lgtm_two_case_match]; nesting needs parentheses as for other matches. -/
syntax :10 "match " lgtmExpr " with" lgtmListAlt+ : lgtmExpr

/-- `if b then ( 1 ) else ( 2 )`.  The branch parentheses are mandatory, so the form is an atom:
`if b then ( 1 ) else ( 2 ) + 1` adds to the whole conditional (unlike `let` and `match`). -/
syntax :max "if " lgtmExpr " then " "(" lgtmExpr ")" " else " "(" lgtmExpr ")" : lgtmExpr

syntax :65 lgtmExpr:65 " + " lgtmExpr:66 : lgtmExpr

syntax :65 lgtmExpr:65 " - " lgtmExpr:66 : lgtmExpr

syntax :55 lgtmExpr:56 " :: " lgtmExpr:55 : lgtmExpr

/-- Deep structural equality, on comparable types [ref:comparable_types].  Non-associative. -/
syntax :50 lgtmExpr:51 " == " lgtmExpr:51 : lgtmExpr

/-- Ordering on orderable types [ref:orderable_types], lexicographic on compound ones.  Same level
as `==` and non-associative.  There is no `>`; write `b < a`. -/
syntax :50 lgtmExpr:51 " < " lgtmExpr:51 : lgtmExpr

syntax :50 lgtmExpr:51 " <= " lgtmExpr:51 : lgtmExpr

/-- Short-circuiting boolean operators, left-associative. -/
syntax :40 lgtmExpr:40 " && " lgtmExpr:41 : lgtmExpr

syntax :35 lgtmExpr:35 " || " lgtmExpr:36 : lgtmExpr

syntax :10 "fun" ("(" ident " : " lgtmTy ")")* " => " lgtmExpr:10 : lgtmExpr

/-- `let x := e; body`, unannotated.  The body extends as far right as possible. -/
syntax :10 "let " ident " := " lgtmExpr "; " lgtmExpr:10 : lgtmExpr

syntax :max "[lgtm| " lgtmExpr "]" : term

/-- Split `match` alternatives into an option match's pieces.  `none` if no alternative is named
`none` or `some` (an `indMatch`); an error if one is but the shape is wrong
[ref:lgtm_two_case_match].  Returns syntax so all recursion stays in `elabLgtmExpr`. -/
meta def optionMatchAlts
    (alts : Array (Ident × Array Ident × TSyntax `lgtmExpr)) :
    LgtmElabM (Option (TSyntax `lgtmExpr × Ident × TSyntax `lgtmExpr)) := do
  let isOptionCtor (c : Ident) : Bool := c.getId == `none || c.getId == `some
  let some (named, _, _) := alts.find? (fun (c, _, _) => isOptionCtor c) | return none
  let #[(nc, nxs, nbody), (sc, sxs, sbody)] := alts
    |
    throwErrorAt named
        "a match on an option has two alternatives: `| none => ... | some(x) => ...`"
  unless nc.getId == `none && sc.getId == `some do
    throwErrorAt named "a match on an option takes `none` first and `some` second"
  unless nxs.isEmpty do
    throwErrorAt nc "`none` holds nothing, so its alternative binds no names"
  let #[x] := sxs
    |
    throwErrorAt sc
        "`some` holds one value, so its alternative binds one name: `| some(x) => ...`"
  return some (nbody, x, sbody)

/-- As `optionMatchAlts`, for `error`/`ok`. -/
meta def exceptMatchAlts
    (alts : Array (Ident × Array Ident × TSyntax `lgtmExpr)) :
    LgtmElabM (Option (Ident × TSyntax `lgtmExpr × Ident × TSyntax `lgtmExpr)) := do
  let isExceptCtor (c : Ident) : Bool := c.getId == `error || c.getId == `ok
  let some (named, _, _) := alts.find? (fun (c, _, _) => isExceptCtor c) | return none
  let #[(ec, exs, ebody), (oc, oxs, obody)] := alts
    |
    throwErrorAt named
        "a match on an except has two alternatives: `| error(e) => ... | ok(x) => ...`"
  unless ec.getId == `error && oc.getId == `ok do
    throwErrorAt named "a match on an except takes `error` first and `ok` second"
  let #[x] := exs
    |
    throwErrorAt ec
        "`error` holds one value, so its alternative binds one name: `| error(e) => ...`"
  let #[y] := oxs
    |
    throwErrorAt oc "`ok` holds one value, so its alternative binds one name: `| ok(x) => ...`"
  return some (x, ebody, y, obody)

/-- As `optionMatchAlts`, for list alternatives.  Not optional: the parser already decided this is a
list match.  Shape errors are reported at the first alternative. -/
meta def listMatchAlts (ref : Syntax) (alts : Array (TSyntax `lgtmListAlt)) :
    LgtmElabM (TSyntax `lgtmExpr × Ident × Ident × TSyntax `lgtmExpr) := do
  let shape := "a match on a list has two alternatives: `| [] => ... | hd :: tl => ...`"
  let at? := (alts[0]?.map TSyntax.raw).getD ref
  let #[nilAlt, consAlt] := alts | throwErrorAt at? shape
  match nilAlt, consAlt with
  | `(lgtmListAlt| | [] => $nbody), `(lgtmListAlt| | $hd:ident :: $tl:ident => $cbody) =>
      return (nbody, hd, tl, cbody)
  | `(lgtmListAlt| | $_:ident :: $_:ident => $_), `(lgtmListAlt| | [] => $_) =>
      throwErrorAt at? "a match on a list takes `[]` first and `::` second"
  | _, _ => throwErrorAt at? shape

/-! ## Resolving names

Unknown names are reported on their own token, with a suggestion, rather than by `inferE` one form
out.  Only what the name alone decides is checked here (variables, type names, constructors of a
named type, `new` fields, arity of a declared function); anything needing an inferred type (match
alternatives, `p.x` fields) is left to the type checker. -/

/-- Report at `ref` unless `name` is bound locally or a global in scope. -/
private meta def checkVarName (ref : Syntax) (bound : List String) (name : String) :
    LgtmElabM Unit := do
  if bound.contains name then
    addIrNameInfo ref name
    return
  let ctx ← read
  if (ctx.allGlobals.lookup name).isSome then
    addIrNameInfo ref name
    return
  reportAt ref
    (withSuggestion name (bound ++ ctx.allGlobals.map Prod.fst)
      s!"no variable named '{name}' is in scope")

/-- Report at `ref` unless `root` (the first component of the undeclared dotted `name`) is a
variable.  Suggestions are for the whole name, since a misspelled declaration name is the likelier
mistake. -/
private meta def checkDottedName (ref : Syntax) (bound : List String) (name root : String) :
    LgtmElabM Unit := do
  if bound.contains root then return
  let ctx ← read
  if (ctx.allGlobals.lookup root).isSome then return
  reportAt ref
    (withSuggestion name (ctx.scope.names ++ ctx.extra.names ++ bound)
      s!"nothing named '{name}' is declared, and '{root}' is not a variable in scope")

/-- Report at `ref` unless `ctor` is a constructor of `tyName` taking `arity` values.  Silent if
`tyName` is unknown, which `checkIndName` already reported. -/
private meta def checkCtorArity (ref : Syntax) (tyName ctor : String) (arity : Nat) :
    LgtmElabM Unit := do
  let some d := (← read).allInductives.lookup tyName | return
  match d.constructors.lookup ctor with
  | none =>
      reportAt ref
        (withSuggestion ctor (d.constructors.map Prod.fst)
          s!"inductive '{tyName}' has no constructor named '{ctor}'")
  | some ts =>
      unless ts.length == arity do
        reportAt ref
          s!"constructor '{ctor}' of inductive '{tyName}' carries {ts.length} value(s), but \
            {arity} are given here"

private meta def checkFieldName (ref : Syntax) (name field : String) : LgtmElabM Unit := do
  let some d := (← read).allStructs.lookup name | return
  if (d.fields.lookup field).isSome then return
  reportAt ref
    (withSuggestion field (d.fields.map Prod.fst) s!"struct '{name}' has no field named '{field}'")

/-- Arity check for calls of a global by name; other callees are left to the type checker. -/
private meta def checkCallArity (ref : Syntax) (f : Expression) (arity : Nat) : LgtmElabM Unit := do
  let .varRef name := f | return
  let some d := (← read).allGlobals.lookup name | return
  unless d.parameters.length == arity do
    reportAt ref
      s!"'{name}' takes {d.parameters.length} argument(s), but {arity} are given here"

/-- Hover type for a binder name, which `addNodeTyInfo` misses since binders are not expressions.
Skipped for fragments and for `unknownTy`. -/
private meta def addBinderTyInfo (x : Ident) (t : Ty) : LgtmElabM Unit := do
  if (← read).report && t != unknownTy then
    addTyInfo x t

/-! ### Expected types [ref:lgtm_expected_types] -/

meta def expectedOption? : Option Ty → Option Ty
  | some (.option t) => some t
  | _ => none

meta def expectedList? : Option Ty → Option Ty
  | some (.list t) => some t
  | _ => none

/-- The error half of an expected `except`. -/
meta def expectedError? : Option Ty → Option Ty
  | some (.except e _) => some e
  | _ => none

/-- The success half of an expected `except`. -/
meta def expectedOk? : Option Ty → Option Ty
  | some (.except _ t) => some t
  | _ => none

meta def expectedResult? : Option Ty → Option Ty
  | some (.fn _ r) => some r
  | _ => none

meta def expectedParams : Option Ty → List Ty
  | some (.fn ps _) => ps
  | _ => []

meta def expectedTuple : Option Ty → List Ty
  | some (.tuple ts) => ts
  | _ => []

/-- `p` with every type variable replaced, or `none` if `σ` leaves one unfixed. -/
meta partial def PTy.substFixed? (σ : TySubst) : PTy → Option Ty
  | .var n => σ.lookup n
  | .bool => some .bool
  | .int => some .int
  | .string => some .string
  | .option p => .option <$> p.substFixed? σ
  | .except e p => .except <$> e.substFixed? σ <*> p.substFixed? σ
  | .list p => .list <$> p.substFixed? σ
  | .array p => .array <$> p.substFixed? σ
  | .hashmap k v => .hashmap <$> k.substFixed? σ <*> v.substFixed? σ
  | .tuple ps => .tuple <$> ps.mapM (·.substFixed? σ)
  | .fn ps r => .fn <$> ps.mapM (·.substFixed? σ) <*> r.substFixed? σ
  | .struct n => some (.struct n)
  | .ind n => some (.ind n)

/-- The body of a `lgtmAlt` or `lgtmListAlt`, its last argument. -/
meta def altBody (alt : Syntax) : TSyntax `lgtmExpr := ⟨alt[alt.getNumArgs - 1]⟩

/-- Whether `stx` has no type without an expected one: a literal left unannotated, or a form all of
whose results are.  Only decides elaboration order, so an approximation is harmless. -/
meta partial def needsExpected (stx : TSyntax `lgtmExpr) : Bool :=
  match stx with
  | `(lgtmExpr| none) => true
  | `(lgtmExpr| ok($_)) => true
  | `(lgtmExpr| error($_)) => true
  | `(lgtmExpr| unreachable $_:str) => true
  | `(lgtmExpr| [$es,*]) => es.getElems.all needsExpected
  -- Any component missing makes the whole type unknown.
  | `(lgtmExpr| tuple($es,*)) => es.getElems.any needsExpected
  | `(lgtmExpr| ($e)) => needsExpected e
  | `(lgtmExpr| some($e)) => needsExpected e
  | `(lgtmExpr| $a :: $b) => needsExpected a && needsExpected b
  | `(lgtmExpr| let $_:ident := $_; $b) => needsExpected b
  | `(lgtmExpr| if $_ then ( $a ) else ( $b )) => needsExpected a && needsExpected b
  | `(lgtmExpr| match $_ with $alts:lgtmAlt*) => alts.all (needsExpected <| altBody ·)
  | `(lgtmExpr| match $_ with $alts:lgtmListAlt*) => alts.all (needsExpected <| altBody ·)
  | _ => false

/-- A type the elaborator could not find: reported in declarations, thrown in fragments, ignored
(as `unknownTy`) otherwise, since the declaration's own run reports it.  With `quiet`, reported
only in fragments: in a declaration something inside is ill-typed and will be reported. -/
meta def noTyFound (ref : Syntax) (msg : String) (quiet : Bool := false) : LgtmElabM Ty := do
  if (← read).fragment then throwErrorAt ref msg
  unless quiet do reportAt ref msg
  return unknownTy

/-- The type an unannotated literal's annotation stands for: `part` of the expected type.  `what`
names the literal and `annotated` shows the annotated form, for the messages. -/
meta def literalTy (ref : Syntax) (what annotated : String) (expected : Option Ty)
    (part : Option Ty → Option Ty) : LgtmElabM Ty := do
  if let some t := part expected then return t
  match expected with
  | some t => noTyFound ref s!"{what} cannot have type {t}, which is what is expected here"
  | none => noTyFound ref s!"the type of {what} cannot be inferred here; write `{annotated}`"

/-- Inferred type of `e`, if it has one that does not go through `unknownTy`. -/
meta def inferredTy? (ctx : Context) (e : Expression) : LgtmElabM (Option Ty) := do
  return (e.inferE (← read).allTypeDecls ctx).toOption.filter (!·.mentionsUnknown)

/-- Inferred type of `e`, or `unknownTy`. -/
meta def inferredTy (ctx : Context) (e : Expression) : LgtmElabM Ty :=
  return (← inferredTy? ctx e).getD unknownTy

/-- A struct's declared field types, if `t` is a declared struct. -/
meta def structFieldTys (t : Option Ty) : LgtmElabM (List (FieldName × Ty)) := do
  let some (.struct name) := t | return []
  return (((← read).allStructs.lookup name).map StructDecl.fields).getD []

/-- A constructor's declared argument types, if it is declared. -/
meta def ctorArgTys (ty ctor : String) : LgtmElabM (List Ty) := do
  return (((← read).allInductives.lookup ty).bind (·.constructors.lookup ctor)).getD []

mutual
/-- Elaborate `stx` under `ctx`, recording the node for later type checking.  `expected` is the type
the position calls for, if known [ref:lgtm_expected_types]; it is a hint, the type checker still
decides.

`ctx` mirrors what `FuncDecl.check` would have at this point (parameters, globals, local binders),
except that binders may be at `unknownTy`. -/
meta partial def elabLgtmExpr (ctx : Context) (stx : TSyntax `lgtmExpr)
    (expected : Option Ty := none) : LgtmElabM Expression := do
  let e ← elabLgtmExprCore ctx stx expected
  if (← read).report then
    modify fun st => { st with nodes := st.nodes.push (stx, e, ctx) }
  return e

/-- Elaborate expressions that must have one type (branches, list elements, `==` operands), each
under its own context, in place.  Those that `needsExpected` go last, taking the type the others
inferred when `expected` is `none`.  Returns the shared type if one was found. -/
meta partial def elabSiblings (sibs : Array (Context × TSyntax `lgtmExpr))
    (expected : Option Ty) : LgtmElabM (List Expression × Option Ty) := do
  let mut known := expected
  let mut out : Array (Option Expression) := Array.replicate sibs.size none
  for late in [false, true] do
    for h : i in [0:sibs.size] do
      let (c, s) := sibs[i]
      if needsExpected s == late then
        let e ← elabLgtmExpr c s known
        if known.isNone then
          known ← inferredTy? c e
        out := out.set! i (some e)
  return (out.toList.filterMap id, known)

/-- A builtin's operands, each expected at its parameter type as far as the expected result and the
operands already elaborated fix the scheme's variables. -/
meta partial def elabOperands (ctx : Context) (s : Scheme) (as : Array (TSyntax `lgtmExpr))
    (expected : Option Ty) : LgtmElabM (List Expression) := do
  let ps := s.params.toArray
  let mut σ : TySubst := match expected with
    | some t => (s.result.unify t []).getD []
    | none => []
  let mut out : Array (Option Expression) := Array.replicate as.size none
  for late in [false, true] do
    for h : i in [0:as.size] do
      let a := as[i]
      if needsExpected a == late then
        let p := ps[i]?
        let e ← elabLgtmExpr ctx a (p.bind (·.substFixed? σ))
        if let (some p, some t) := (p, ← inferredTy? ctx e) then
          σ := (p.unify t σ).getD σ
        out := out.set! i (some e)
  return out.toList.filterMap id

/-- `elabLgtmExpr` without the recording. -/
meta partial def elabLgtmExprCore (ctx : Context) (stx : TSyntax `lgtmExpr)
    (expected : Option Ty) : LgtmElabM Expression := do
  let names := ctx.map Prod.fst
  let elabList (es : Array (TSyntax `lgtmExpr)) : LgtmElabM (List Expression) :=
    es.toList.mapM (elabLgtmExpr ctx)
  -- Each element at its own expected type, if there is one.
  let elabAt (tys : List Ty) (es : Array (TSyntax `lgtmExpr)) : LgtmElabM (List Expression) :=
    es.toList.zipIdx.mapM fun (e, i) => elabLgtmExpr ctx e tys[i]?
  let elabFields (owner : Option String) (fieldTys : List (FieldName × Ty)) (fs : Array Ident)
      (es : Array (TSyntax `lgtmExpr)) : LgtmElabM (List (FieldName × Expression)) :=
    (fs.zip es).toList.mapM fun (f, e) => do
      let field := f.getId.toString
      if let some name := owner then
        checkFieldName f name field
      return (field, ← elabLgtmExpr ctx e (fieldTys.lookup field))
  -- Exactly two siblings, as for `==` and the two-case matches.
  let elabTwo (a b : Context × TSyntax `lgtmExpr) (expected : Option Ty) :
      LgtmElabM (Expression × Expression) := do
    match ← elabSiblings #[a, b] expected with
    | ([a', b'], _) => return (a', b')
    | _ => throwErrorAt stx "internal error: siblings lost"
  match stx with
  | `(lgtmExpr| $x:ident) => do
      -- [ref:lgtm_dotted_ident]
      let name := x.getId.toString
      if ((← read).scope.find? name).isSome then
        addIrNameInfo x name
        return .varRef name
      match name.splitOn "." with
      | [] => throwErrorAt x "an identifier with no name"
      | root :: fields => do
          if fields.isEmpty then
            checkVarName x names root
          else
            checkDottedName x names name root
          return fields.foldl (init := .varRef root) fun acc f => .structGet acc f
  | `(lgtmExpr| var $s:str) => do
      checkVarName s names s.getString
      return .varRef s.getString
  | `(lgtmExpr| true) => return .boolLit true
  | `(lgtmExpr| false) => return .boolLit false
  | `(lgtmExpr| $n:num) => return .intLit n.getNat
  | `(lgtmExpr| $s:str) => return .stringLit s.getString
  | `(lgtmExpr| ($e)) => elabLgtmExpr ctx e expected
  | `(lgtmExpr| ~($e)) => return .varRef (← elabSplice e ``Expression)
  | `(lgtmExpr| $a + $b) => return .plus (← elabLgtmExpr ctx a) (← elabLgtmExpr ctx b)
  | `(lgtmExpr| $a - $b) => return .minus (← elabLgtmExpr ctx a) (← elabLgtmExpr ctx b)
  | `(lgtmExpr| $a :: $b) => do
      let elem := expectedList? expected
      if elem.isNone && needsExpected a && !needsExpected b then
        -- Only the tail can say what the head is.
        let tl ← elabLgtmExpr ctx b
        let hd ← elabLgtmExpr ctx a (expectedList? (← inferredTy? ctx tl))
        return .listCons hd tl
      let hd ← elabLgtmExpr ctx a elem
      let elem := elem <|> (← inferredTy? ctx hd)
      return .listCons hd (← elabLgtmExpr ctx b (elem.map .list))
  | `(lgtmExpr| $a == $b) => do
      let (a, b) ← elabTwo (ctx, a) (ctx, b) none
      return .equals a b
  | `(lgtmExpr| $a < $b) => do
      let (a, b) ← elabTwo (ctx, a) (ctx, b) none
      return .lt a b
  | `(lgtmExpr| $a <= $b) => do
      let (a, b) ← elabTwo (ctx, a) (ctx, b) none
      return .le a b
  | `(lgtmExpr| $a && $b) => return .boolAnd (← elabLgtmExpr ctx a) (← elabLgtmExpr ctx b)
  | `(lgtmExpr| $a || $b) => return .boolOr (← elabLgtmExpr ctx a) (← elabLgtmExpr ctx b)
  | `(lgtmExpr| not $e) => return .boolNot (← elabLgtmExpr ctx e)
  | `(lgtmExpr| [$es,* : $t]) => do
      let t ← elabLgtmTy t
      let es ← es.getElems.toList.mapM (elabLgtmExpr ctx · (some t))
      return es.foldr (init := .listNil t) .listCons
  | `(lgtmExpr| [$es,*]) => do
      let (es', t?) ← elabSiblings (es.getElems.map (ctx, ·)) (expectedList? expected)
      let t ← match t? with
        | some t => pure t
        | none =>
            if es.getElems.isEmpty then
              literalTy stx "the empty list" "[: T]" expected expectedList?
            else
              -- An element is ill-typed, or itself could not be inferred; either is reported.
              noTyFound stx "the element type of this list cannot be inferred; write `[e, ... : T]`"
                (quiet := true)
      return es'.foldr (init := .listNil t) .listCons
  | `(lgtmExpr| $f($args,*)) => do
      -- Builtins are recognised by name here [ref:lgtm_builtin_call_names].
      if let `(lgtmExpr| $n:ident) := f then
        if let some b := Builtin.ofName? n.getId.toString then
          let as := args.getElems
          let arity := b.sig.scheme.params.length
          if as.size == arity then
            return .prim (.builtin b) [] (← elabOperands ctx b.sig.scheme as expected)
          -- Reported, not thrown, like other arity errors; setting `reported` skips type checking
          -- of the placeholder `app` built here.
          reportAt stx s!"'{n.getId}' takes {arity} argument(s), but {as.size} are given here"
          return .app (.varRef n.getId.toString) (← elabList as)
      let f' ← elabLgtmExpr ctx f
      let as ← elabAt (expectedParams (← inferredTy? ctx f')) args.getElems
      checkCallArity stx f' as.length
      return .app f' as
  | `(lgtmExpr| fun $[($xs:ident : $ts:lgtmTy)]* => $b) => do
      let ps ← (xs.zip ts).toList.mapM fun (x, t) => do
        let t ← elabLgtmTy t
        addBinderTyInfo x t
        return (x.getId.toString, t)
      return .lam ps (← elabLgtmExpr (ps ++ ctx) b (expectedResult? expected))
  | `(lgtmExpr| let $x:ident := $e; $b) => do
      let bnd ← elabLgtmExpr ctx e
      let t ← inferredTy ctx bnd
      addBinderTyInfo x t
      let name := x.getId.toString
      return .let_ name bnd (← elabLgtmExpr ((name, t) :: ctx) b expected)
  | `(lgtmExpr| if $c then ( $thn ) else ( $els )) => do
      let c ← elabLgtmExpr ctx c (some .bool)
      let (thn, els) ← elabTwo (ctx, thn) (ctx, els) expected
      return .ite c thn els
  | `(lgtmExpr| new $n:ident { $[$fs:ident = $es:lgtmExpr],* }) => do
      let name := n.getId.toString
      checkStructName n name
      let fts ← structFieldTys (some (.struct name))
      return .structNew name (← elabFields (some name) fts fs es)
  | `(lgtmExpr| new $n:str { $[$fs:ident = $es:lgtmExpr],* }) => do
      let name := n.getString
      checkStructName n name
      let fts ← structFieldTys (some (.struct name))
      return .structNew name (← elabFields (some name) fts fs es)
  | `(lgtmExpr| $e.$f:ident) => do
      let e ← elabLgtmExpr ctx e
      return (f.getId.toString.splitOn ".").foldl (init := e) fun acc g => .structGet acc g
  | `(lgtmExpr| { $e with $[$fs:ident := $es:lgtmExpr],* }) => do
      -- Field names depend on the inferred type, so the type checker checks them.
      let e ← elabLgtmExpr ctx e expected
      let fts ← structFieldTys (← inferredTy? ctx e)
      return .structUpdate e (← elabFields none fts fs es)
  | `(lgtmExpr| new $n:ident($args,*)) => do
      match n.getId.toString.splitOn "." with
      | [ty, c] => do
          checkIndName n ty
          let as ← elabAt (← ctorArgTys ty c) args
          checkCtorArity n ty c as.length
          return .indNew ty c as
      | _ =>
          throwErrorAt n
            "a constructor is written `new Type.Ctor(...)`, with the type and the constructor it \
             belongs to"
  | `(lgtmExpr| new $ty:str $c:str($args,*)) => do
      checkIndName ty ty.getString
      let as ← elabAt (← ctorArgTys ty.getString c.getString) args
      checkCtorArity c ty.getString c.getString as.length
      return .indNew ty.getString c.getString as
  | `(lgtmExpr| hashmap($k, $v)) =>
      return .prim (.builtin .hashmapEmpty) [← elabLgtmTy k, ← elabLgtmTy v] []
  | `(lgtmExpr| $m[$k]) => do
      -- Disambiguated by the inferred operand type (see the syntax docstring).
      let m ← elabLgtmExpr ctx m
      let mTy ← inferredTy ctx m
      let keyTy : Option Ty := match mTy with
        | .list _ | .array _ => some .int
        | .hashmap k _ => some k
        | _ => none
      let k ← elabLgtmExpr ctx k keyTy
      match mTy with
      | .list _ => return .prim (.builtin .listIndex) [] [m, k]
      | .array _ => return .prim (.builtin .arrayIndex) [] [m, k]
      | _ => return .prim (.builtin .hashmapGet) [] [m, k]
  | `(lgtmExpr| tuple($es,*)) => return .tupleNew (← elabAt (expectedTuple expected) es.getElems)
  | `(lgtmExpr| $e.$i:num) => return .tupleGet (← elabLgtmExpr ctx e) i.getNat
  | `(lgtmExpr| some($e)) => return .optionSome (← elabLgtmExpr ctx e (expectedOption? expected))
  | `(lgtmExpr| none : $t) => return .optionNone (← elabLgtmTy t)
  | `(lgtmExpr| none) => return .optionNone (← literalTy stx "`none`" "none : T" expected
      expectedOption?)
  | `(lgtmExpr| ok($e) : $t) =>
      return .exceptOk (← elabLgtmTy t) (← elabLgtmExpr ctx e (expectedOk? expected))
  | `(lgtmExpr| error($e) : $t) =>
      return .exceptError (← elabLgtmTy t) (← elabLgtmExpr ctx e (expectedError? expected))
  | `(lgtmExpr| ok($e)) => do
      let et ← literalTy stx "`ok(...)`" "ok(e) : E" expected expectedError?
      return .exceptOk et (← elabLgtmExpr ctx e (expectedOk? expected))
  | `(lgtmExpr| error($e)) => do
      let t ← literalTy stx "`error(...)`" "error(e) : T" expected expectedOk?
      return .exceptError t (← elabLgtmExpr ctx e (expectedError? expected))
  | `(lgtmExpr| unreachable $why:str : $t) => return .unreachable (← elabLgtmTy t) why.getString
  | `(lgtmExpr| unreachable $why:str) => do
      let t ← literalTy stx "`unreachable`" "unreachable \"...\" : T" expected id
      return .unreachable t why.getString
  | `(lgtmExpr| match $e with $alts:lgtmListAlt*) => do
      let scrut ← elabLgtmExpr ctx e
      let scrutTy ← inferredTy ctx scrut
      let (nbody, hd, tl, cbody) ← listMatchAlts stx alts
      -- Binder types as `Expression.inferE` assigns them.
      let (hdTy, tlTy) := match scrutTy with
        | .list t => (t, Ty.list t)
        | _ => (unknownTy, unknownTy)
      addBinderTyInfo hd hdTy
      addBinderTyInfo tl tlTy
      let hdName := hd.getId.toString
      let tlName := tl.getId.toString
      let (nbody, cbody) ←
        elabTwo (ctx, nbody) ((hdName, hdTy) :: (tlName, tlTy) :: ctx, cbody) expected
      return .listMatch scrut nbody hdName tlName cbody
  | `(lgtmExpr| match $e with $alts:lgtmAlt*) => do
      -- Replace keyword heads (`none`, `some`, `error`, `ok`) with identifiers at the same position.
      let withIdentHead (alt : TSyntax `lgtmAlt) : TSyntax `lgtmAlt :=
        let head := alt.raw[1]
        if head.isIdent then alt
        else ⟨alt.raw.setArg 1 (mkIdentFrom head[0] (.mkSimple head[0].getAtomVal))⟩
      let parsed ← alts.mapM fun alt =>
        match withIdentHead alt with
        | `(lgtmAlt| | $c:ident $[($xs:ident,*)]? => $b:lgtmExpr) =>
            return (c, (xs.map (·.getElems)).getD #[], b)
        | _ => throwErrorAt alt "not an alternative of a match"
      let scrut ← elabLgtmExpr ctx e
      let scrutTy ← inferredTy ctx scrut
      if let some (nbody, x, sbody) ← optionMatchAlts parsed then
        let elemTy := match scrutTy with
          | .option t => t
          | _ => unknownTy
        addBinderTyInfo x elemTy
        let name := x.getId.toString
        let (nbody, sbody) ← elabTwo (ctx, nbody) ((name, elemTy) :: ctx, sbody) expected
        return .optionMatch scrut nbody name sbody
      if let some (x, ebody, y, obody) ← exceptMatchAlts parsed then
        let (errTy, okTy) := match scrutTy with
          | .except e t => (e, t)
          | _ => (unknownTy, unknownTy)
        addBinderTyInfo x errTy
        addBinderTyInfo y okTy
        let errName := x.getId.toString
        let okName := y.getId.toString
        let (ebody, obody) ←
          elabTwo ((errName, errTy) :: ctx, ebody) ((okName, okTy) :: ctx, obody) expected
        return .exceptMatch scrut errName ebody okName obody
      let inds := (← read).allInductives
      let ctors : List (CtorName × List Ty) := match scrutTy with
        | .ind name => ((inds.lookup name).map InductiveDecl.constructors).getD []
        | _ => []
      let heads ← parsed.mapM fun (c, xs, b) => do
        let ns := xs.toList.map fun x => x.getId.toString
        let ts := (ctors.lookup c.getId.toString).getD []
        let binders := ns.zip (ts ++ List.replicate ns.length unknownTy)
        for (x, (_, t)) in xs.toList.zip binders do
          addBinderTyInfo x t
        return ((c.getId.toString, ns), (binders ++ ctx, b))
      let (bodies, _) ← elabSiblings (heads.map (·.2)) expected
      return .indMatch scrut ((heads.toList.zip bodies).map fun (((c, ns), _), b) => (c, ns, b))
  | _ => throwErrorAt stx "not an expression of the `lgtm` language"
end

/-- The innermost ill-typed node and its error.  Can be `none` for an ill-typed declaration whose
body merely disagrees with its declared return type. -/
meta def firstIllTyped? (td : TypeDecls) (nodes : Array (Syntax × Expression × Context)) :
    Option (Syntax × String) :=
  nodes.findSome? fun (stx, e, ctx) =>
    match e.inferE td ctx with
    | .ok _ => none
    | .error m => some (stx, m)

/-- Hover types for every well-typed node, from the same `nodes` and `inferE` the check uses. -/
meta def addNodeTyInfo (td : TypeDecls) (nodes : Array (Syntax × Expression × Context)) :
    Elab.TermElabM Unit :=
  nodes.forM fun (stx, e, ctx) => do
    if let .ok t := e.inferE td ctx then
      addTyInfo stx t

elab_rules : term
  | `([lgtm| $e]) => do
      let (v, st) : Expression × LgtmElabState ←
        LgtmElabM.run' (report := false)
          (withReader ({ · with fragment := true }) (elabLgtmExpr [] e))
      return lgtmTerm v st

/-! ## Declarations -/

/-- `public` because the command syntax below refers to it, and `module` would otherwise hide it. -/
public syntax lgtmVis := "private "

/-- `@[lgtm] def f (x : int) : int := body` declares `f : FuncDecl`.

The IR name defaults to the Lean name; `as "f-name"` overrides it.  A doc comment becomes both
`FuncDecl.docstring` and the Lean docstring.  `private` makes the Lean declaration private. -/
syntax (docComment)? "@[lgtm] " (lgtmVis)? "def " ident (&"as" str)? ("(" ident " : " lgtmTy ")")*
  " : " lgtmTy " := " lgtmExpr : command

/-! ## What the commands do besides declare

Each command checks its declaration in place, instead of leaving errors to `Lgtm.Model.Tests` at
the top of the import graph.  After making the Lean declaration it:

1. adds the declaration to the scope (for later commands and importing modules);
2. type checks it against the scope (including itself), reporting on the innermost ill-typed
   subexpression or else the body.  Skipped if name resolution already reported an error, or if
   the body contains a splice.

[tag:lgtm_body_same_pass] The Lean value and the checked declaration come from the same elaboration,
`elabFuncDecl`, run once by the command and again (silently) by the generated `[lgtm_body| ...]`.
Elaborating the value as a context-free fragment would be wrong: `m[k]` depends on the inferred
operand type, so a fragment could read an index as a lookup.

This check is not the authority; see [ref:lgtm_scope_prefix]. -/

/-- The full Lean constant name `n` declared.  Resolved rather than built from the namespace because
`private` names are mangled.  `none` only loses navigation. -/
meta def resolveDeclName (n : Ident) : Elab.Command.CommandElabM (Option Name) := do
  try
    return some (← Elab.Command.liftCoreM <| Elab.realizeGlobalConstNoOverloadWithInfo n)
  catch _ =>
    return none

/-- A doc comment syntax node with `text`.  A doc-comment terminator in `text` (e.g. from a splice)
is broken up with a space. -/
meta def mkDocComment (text : String) : TSyntax ``Lean.Parser.Command.docComment :=
  let text := text.replace "-/" "- /"
  ⟨mkNode ``Lean.Parser.Command.docComment #[mkAtom "/--", mkAtom (text ++ "-/")]⟩

/-- Lean docstring for an `@[lgtm] def`: the DSL signature (source text, so splices show as written),
then the doc comment, separated by `***` as in Lean's hovers.  Mentions of the IR name hover to this
constant, so this is where the signature is shown. -/
meta def declDocString (irName : String) (xs : Array Ident) (ts : Array (TSyntax `lgtmTy))
    (rt : TSyntax `lgtmTy) (docText : String) : String :=
  let src (stx : Syntax) : String := (stx.reprint.getD "").trimAscii.toString
  let ps := (xs.zip ts).toList.map fun (x, t) => s!" ({x.getId} : {src t})"
  let sig := s!"@[lgtm] def {irName}{String.join ps} : {src rt}"
  s!"```lgtm\n{sig}\n```" ++ if docText.isEmpty then "" else s!"\n***\n{docText}"

/-- Elaborate an `@[lgtm] def` with its body under the context `FuncDecl.check` uses (parameters,
globals, and a provisional entry for itself).  Shared by the command and `[lgtm_body| ...]`
[ref:lgtm_body_same_pass]. -/
meta def elabFuncDecl (docstring : String) (irName : String) (leanName : Name) (xs : Array Ident)
    (ts : Array (TSyntax `lgtmTy)) (rt : TSyntax `lgtmTy) (body : TSyntax `lgtmExpr) :
    LgtmElabM (FuncDecl × TypeDecls) := do
  let parameters ← (xs.zip ts).toList.mapM fun (x, t) => do
    return (x.getId.toString, ← elabLgtmTy t)
  let resultType ← elabLgtmTy rt
  let self : FuncDecl :=
    { docstring, name := irName, parameters, resultType,
      body := .unreachable resultType "the declaration being elaborated" }
  let entry : LgtmEntry := { irName, leanName, decl := .fn self }
  withReader (fun ctx => { ctx with extra := ctx.extra.addEntry entry }) do
    let ctx := parameters ++ Globals.types (← read).allGlobals
    let bodyExpr ← elabLgtmExpr ctx body (some resultType)
    return ({ self with body := bodyExpr }, (← read).allTypeDecls)

/-- Internal: the body of `@[lgtm] def f as "ir-name" ...`, elaborated under the declaration's
context [ref:lgtm_body_same_pass].  Reports nothing; the command does that. -/
syntax :max "[lgtm_body| " ident str ("(" ident " : " lgtmTy ")")* " : " lgtmTy " := "
  lgtmExpr "]" : term

elab_rules : term
  | `([lgtm_body| $n:ident $ir:str $[($xs:ident : $ts:lgtmTy)]* : $rt:lgtmTy := $b:lgtmExpr]) => do
      let ((d, _), st) : (FuncDecl × TypeDecls) × LgtmElabState ←
        LgtmElabM.run' (report := false) (elabFuncDecl "" ir.getString n.getId xs ts rt b)
      return lgtmTerm d.body st

/-- `@[lgtm] def` with `FuncDecl.isPublic` set. -/
syntax (docComment)? "@[" &"lgtm" ", " &"public_api" "] " (lgtmVis)? "def " ident (&"as" str)?
  ("(" ident " : " lgtmTy ")")* " : " lgtmTy " := " lgtmExpr : command

/-- `@[lgtm] def` with `FuncDecl.isExported` set: an extraction root that is not public. -/
syntax (docComment)? "@[" &"lgtm" ", " &"private_api" "] " (lgtmVis)? "def " ident (&"as" str)?
  ("(" ident " : " lgtmTy ")")* " : " lgtmTy " := " lgtmExpr : command

/-- Shared elaborator for the `@[lgtm] def` variants. -/
meta def elabLgtmDefCommand (isPublic isExported : Bool)
    (doc : Option (TSyntax ``Lean.Parser.Command.docComment)) (vis : Option (TSyntax `lgtmVis))
    (n : Ident) (ir : Option StrLit) (xs : Array Ident) (ts : Array (TSyntax `lgtmTy))
    (rt : TSyntax `lgtmTy) (body : TSyntax `lgtmExpr) : Elab.Command.CommandElabM Unit := do
      let irName := (ir.map (·.getString)).getD n.getId.toString
      let docText := match doc with
        | some d => d.getDocString.trimAscii.toString
        | none => ""
      -- `[lgtm_body| ...]`, not `[lgtm| ...]` [ref:lgtm_body_same_pass].
      let ps ← (xs.zip ts).mapM fun (x, t) =>
        `(($(Lean.quote x.getId.toString), [lgtm_ty| $t]))
      let val ← `({ docstring := $(Lean.quote docText)
                    name := $(Lean.quote irName)
                    parameters := [$ps,*]
                    body :=
                      [lgtm_body| $n $(Lean.quote irName) $[($xs : $ts)]* : $rt := $body]
                    resultType := [lgtm_ty| $rt]
                    isPublic := $(Lean.quote isPublic)
                    isExported := $(Lean.quote isExported) : FuncDecl })
      let leanDoc := mkDocComment (declDocString irName xs ts rt docText)
      Elab.Command.elabCommand <| ←
        match vis with
        | some _ => `($leanDoc:docComment private def $n : FuncDecl := $val)
        | none => `($leanDoc:docComment def $n : FuncDecl := $val)
      let leanName := (← resolveDeclName n).getD n.getId
      -- Elaborate again as a value, to check it and add it to the scope.
      Elab.Command.liftTermElabM do
        let ((d, td), st) : (FuncDecl × TypeDecls) × LgtmElabState ←
          LgtmElabM.run' (report := true) (elabFuncDecl docText irName leanName xs ts rt body)
        let d := { d with isPublic, isExported }
        addLgtmEntry { irName, leanName, decl := .fn d }
        addNodeTyInfo td st.nodes
        unless st.reported || !st.splices.isEmpty do
          let gs := (← getLgtmScope).globals
          match d.body.check td (d.parameters ++ Globals.types gs) d.resultType with
          | .ok _ => pure ()
          | .error m =>
              -- Innermost ill-typed node, else the body (return type mismatch).
              match firstIllTyped? td st.nodes with
              | some (stx, m') => logErrorAt stx m'
              | none => logErrorAt body m

elab_rules : command
  | `($[$doc:docComment]? @[lgtm] $[$vis:lgtmVis]? def $n:ident $[as $ir:str]?
        $[($xs:ident : $ts:lgtmTy)]* : $rt:lgtmTy := $body:lgtmExpr) =>
      elabLgtmDefCommand false false doc vis n ir xs ts rt body
  | `($[$doc:docComment]? @[lgtm, public_api] $[$vis:lgtmVis]? def $n:ident $[as $ir:str]?
        $[($xs:ident : $ts:lgtmTy)]* : $rt:lgtmTy := $body:lgtmExpr) =>
      elabLgtmDefCommand true false doc vis n ir xs ts rt body
  | `($[$doc:docComment]? @[lgtm, private_api] $[$vis:lgtmVis]? def $n:ident $[as $ir:str]?
        $[($xs:ident : $ts:lgtmTy)]* : $rt:lgtmTy := $body:lgtmExpr) =>
      elabLgtmDefCommand false true doc vis n ir xs ts rt body

/-- `@[lgtm, forward] def f (x : int) : int` adds only a signature to the scope, so earlier
declarations can call `f` (mutual recursion, [ref:lgtm_scope_prefix]).  No Lean declaration is
generated; if the real `@[lgtm] def` is missing, `Program.check` catches it. -/
syntax (docComment)? "@[" &"lgtm" ", " &"forward" "] " "def " ident (&"as" str)?
  ("(" ident " : " lgtmTy ")")* " : " lgtmTy : command

elab_rules : command
  | `($[$doc:docComment]? @[lgtm, forward] def $n:ident $[as $ir:str]?
        $[($xs:ident : $ts:lgtmTy)]* : $rt:lgtmTy) => do
      let irName := (ir.map (·.getString)).getD n.getId.toString
      let docText := match doc with
        | some d => d.getDocString.trimAscii.toString
        | none => ""
      Elab.Command.liftTermElabM do
        let (d, _) ← LgtmElabM.run' (report := true) do
          let parameters ← (xs.zip ts).toList.mapM fun (x, t) => do
            return (x.getId.toString, ← elabLgtmTy t)
          let resultType ← elabLgtmTy rt
          return ({ docstring := docText, name := irName, parameters, resultType,
                    body := .unreachable resultType "forward declaration" } : FuncDecl)
        addLgtmEntry { irName, leanName := n.getId, decl := .fn d }

/-- Fail at the first repeated name in `ns` (`what` is "field" or "constructor").  Enforces
[ref:struct_field_names_unique] and [ref:inductive_constructor_names_unique] at the offending
token, earlier than `Program.check`. -/
meta def throwOnRepeatedName (what : String) (ns : Array Ident) :
    Elab.Command.CommandElabM Unit := do
  let mut seen : Array String := #[]
  for n in ns do
    let s := n.getId.toString
    if seen.contains s then
      throwErrorAt n s!"duplicate {what} `{s}`: a declaration names each {what} once"
    seen := seen.push s

/-- `public` for the same reason as `lgtmVis`. -/
public syntax lgtmField := ident " : " lgtmTy

meta def lgtmFieldParts (f : TSyntax `lgtmField) :
    Elab.Command.CommandElabM (Ident × TSyntax `lgtmTy) := do
  match f with
  | `(lgtmField| $fn:ident : $t:lgtmTy) => return (fn, t)
  | _ => throwErrorAt f "not a field of an `@[lgtm] structure`"

/-- ```
@[lgtm] structure Point where
  x : int
  y : int
```
declares `Point : StructDecl`.

`as` and `private` work as for `@[lgtm] def`.  `new` may give the fields in any order.  Field names
must be unique.  The doc comment documents only the Lean declaration (`StructDecl` has no docstring
field). -/
syntax (docComment)? "@[lgtm] " (lgtmVis)? "structure " ident (&"as" str)? " where "
  manyIndent(ppLine lgtmField) : command

/-- `@[lgtm] structure` with `StructDecl.isPublic` set. -/
syntax (docComment)? "@[" &"lgtm" ", " &"public_api" "] " (lgtmVis)? "structure " ident
  (&"as" str)? " where " manyIndent(ppLine lgtmField) : command

meta def elabLgtmStructureCommand (isPublic : Bool)
    (doc : Option (TSyntax ``Lean.Parser.Command.docComment)) (vis : Option (TSyntax `lgtmVis))
    (n : Ident) (ir : Option StrLit) (fieldStxs : Array (TSyntax `lgtmField)) :
    Elab.Command.CommandElabM Unit := do
      let parts ← fieldStxs.mapM lgtmFieldParts
      let fs := parts.map Prod.fst
      let ts := parts.map Prod.snd
      throwOnRepeatedName "field" fs
      let irName := (ir.map (·.getString)).getD n.getId.toString
      let fields ← (fs.zip ts).mapM fun (f, t) =>
        `(($(Lean.quote f.getId.toString), [lgtm_ty| $t]))
      let val ← `({ name := $(Lean.quote irName), fields := [$fields,*],
                    isPublic := $(Lean.quote isPublic) : StructDecl })
      Elab.Command.elabCommand <| ←
        match vis with
        | some _ => `($[$doc:docComment]? private def $n : StructDecl := $val)
        | none => `($[$doc:docComment]? def $n : StructDecl := $val)
      let leanName := (← resolveDeclName n).getD n.getId
      -- Own name in scope, for recursive field types like `kids : list (struct Tree)`.
      Elab.Command.liftTermElabM do
        let (d, _) ← LgtmElabM.run' (report := true)
            (extra := LgtmScope.addEntry {}
              { irName, leanName, decl := .st { name := irName, fields := [] } }) do
          let fields ← (fs.zip ts).toList.mapM fun (f, t) => do
            return (f.getId.toString, ← elabLgtmTy t)
          return ({ name := irName, fields, isPublic } : StructDecl)
        addLgtmEntry { irName, leanName, decl := .st d }

elab_rules : command
  | `($[$doc:docComment]? @[lgtm] $[$vis:lgtmVis]? structure $n:ident $[as $ir:str]?
        where $[$fieldStxs:lgtmField]*) =>
      elabLgtmStructureCommand false doc vis n ir fieldStxs
  | `($[$doc:docComment]? @[lgtm, public_api] $[$vis:lgtmVis]? structure $n:ident $[as $ir:str]?
        where $[$fieldStxs:lgtmField]*) =>
      elabLgtmStructureCommand true doc vis n ir fieldStxs

/-- A constructor name and its (unnamed, positional) argument types; parentheses omitted if none. -/
public syntax lgtmCtor := ident ("(" lgtmTy,* ")")?

/-- ```
@[lgtm] inductive Color where
  | Red
  | Green
  | Rgb(int, int, int)
```
declares `Color : InductiveDecl`.

`as` and `private` work as for `@[lgtm] def`.  Constructor order is the order `match` requires.
Constructor names must be unique.  The doc comment documents only the Lean declaration. -/
syntax (docComment)? "@[lgtm] " (lgtmVis)? "inductive " ident (&"as" str)? " where "
  manyIndent(ppLine "| " lgtmCtor) : command

meta def lgtmCtorParts (c : TSyntax `lgtmCtor) :
    Elab.Command.CommandElabM (Ident × Array (TSyntax `lgtmTy)) := do
  match c with
  | `(lgtmCtor| $cn:ident $[($ts:lgtmTy,*)]?) => return (cn, (ts.map (·.getElems)).getD #[])
  | _ => throwErrorAt c "not a constructor of an `@[lgtm] inductive`"

/-- `@[lgtm] inductive` with `InductiveDecl.isPublic` set. -/
syntax (docComment)? "@[" &"lgtm" ", " &"public_api" "] " (lgtmVis)? "inductive " ident
  (&"as" str)? " where " manyIndent(ppLine "| " lgtmCtor) : command

meta def elabLgtmInductiveCommand (isPublic : Bool)
    (doc : Option (TSyntax ``Lean.Parser.Command.docComment)) (vis : Option (TSyntax `lgtmVis))
    (n : Ident) (ir : Option StrLit) (cs : Array (TSyntax `lgtmCtor)) :
    Elab.Command.CommandElabM Unit := do
      let parts ← cs.mapM lgtmCtorParts
      throwOnRepeatedName "constructor" (parts.map Prod.fst)
      let irName := (ir.map (·.getString)).getD n.getId.toString
      let ctors ← parts.mapM fun (cn, ts) => do
        let tys ← ts.mapM fun t => `([lgtm_ty| $t])
        `(($(Lean.quote cn.getId.toString), [$tys,*]))
      let val ← `({ name := $(Lean.quote irName), constructors := [$ctors,*],
                    isPublic := $(Lean.quote isPublic) : InductiveDecl })
      Elab.Command.elabCommand <| ←
        match vis with
        | some _ => `($[$doc:docComment]? private def $n : InductiveDecl := $val)
        | none => `($[$doc:docComment]? def $n : InductiveDecl := $val)
      let leanName := (← resolveDeclName n).getD n.getId
      Elab.Command.liftTermElabM do
        let (d, _) ← LgtmElabM.run' (report := true)
            (extra := LgtmScope.addEntry {}
              { irName, leanName, decl := .ind { name := irName, constructors := [] } }) do
          let constructors ← parts.toList.mapM fun (cn, ts) => do
            return (cn.getId.toString, ← ts.toList.mapM elabLgtmTy)
          return ({ name := irName, constructors, isPublic } : InductiveDecl)
        addLgtmEntry { irName, leanName, decl := .ind d }

elab_rules : command
  | `($[$doc:docComment]? @[lgtm] $[$vis:lgtmVis]? inductive $n:ident $[as $ir:str]?
        where $[| $cs:lgtmCtor]*) =>
      elabLgtmInductiveCommand false doc vis n ir cs
  | `($[$doc:docComment]? @[lgtm, public_api] $[$vis:lgtmVis]? inductive $n:ident $[as $ir:str]?
        where $[| $cs:lgtmCtor]*) =>
      elabLgtmInductiveCommand true doc vis n ir cs
