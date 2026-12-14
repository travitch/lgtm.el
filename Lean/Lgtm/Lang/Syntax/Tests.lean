module

import Lgtm.Lang.Syntax
meta import Lgtm.Lang.Syntax

/-! # Tests for the surface syntax

Each form against the `Ty`/`Expression` it elaborates to, precedence, the declarations the commands
build, and the errors they report. -/

-- Types.
example : [lgtm_ty| int] = Ty.int :=
  rfl

example : [lgtm_ty| list bool] = Ty.list .bool :=
  rfl

example : [lgtm_ty| (bool, int) -> bool] = Ty.fn [.bool, .int] .bool :=
  rfl

example : [lgtm_ty| opaque] = Ty.opaque :=
  rfl

example : [lgtm_ty| option opaque] = Ty.option .opaque :=
  rfl

example : [lgtm_ty| list list int] = Ty.list (.list .int) :=
  rfl

example : [lgtm_ty| () -> int] = Ty.fn [] .int :=
  rfl

example : [lgtm_ty| list((int) -> int)] = Ty.list (.fn [.int] .int) :=
  rfl

example : [lgtm_ty| (int) -> (string) -> int] = Ty.fn [.int] (.fn [.string] .int) :=
  rfl

-- Leaves.
example : [lgtm| x] = Expression.varRef "x" :=
  rfl

example : [lgtm| var"my-var"] = Expression.varRef "my-var" :=
  rfl

example : [lgtm| 3] = Expression.intLit 3 :=
  rfl

example : [lgtm| "hi"] = Expression.stringLit "hi" :=
  rfl

example : [lgtm| true] = Expression.boolLit true :=
  rfl

-- Keywords inside the DSL, ordinary identifiers outside [ref:lgtm_dsl_keywords].
example : [lgtm| var"true"] = Expression.varRef "true" :=
  rfl

example : (true : Bool) = Bool.true :=
  rfl

-- `bool` literals as operands.
example :
    [lgtm| [true, false : bool]] =
      Expression.listCons (.boolLit true) (.listCons (.boolLit false) (.listNil .bool)) :=
  rfl

-- Arithmetic is left-associative.
example : [lgtm| x + y - 1] = Expression.minus (.plus (.varRef "x") (.varRef "y")) (.intLit 1) :=
  rfl

example : [lgtm| x + (y - 1)] = Expression.plus (.varRef "x") (.minus (.varRef "y") (.intLit 1)) :=
  rfl

-- `Comparable.min`/`max` are builtin calls [ref:lgtm_builtin_call_names].
example : [lgtm| Comparable.min(x, y)] = Expression.prim (.builtin .intMin) []
    [.varRef "x", .varRef "y"] :=
  rfl

example : [lgtm| Comparable.max(x, y)] = Expression.prim (.builtin .intMax) []
    [.varRef "x", .varRef "y"] :=
  rfl

-- They bind like a call.
example :
    [lgtm| Comparable.min(x, y) + 1] =
      Expression.plus (.prim (.builtin .intMin) [] [.varRef "x", .varRef "y"]) (.intLit 1) :=
  rfl

-- `min` and `max` are ordinary variable names.
example : [lgtm| min] = Expression.varRef "min" :=
  rfl

-- Uncalled, the name is a field read; `var` calls a declaration of that name.
example : [lgtm| Comparable.min] = Expression.structGet (.varRef "Comparable") "min" :=
  rfl

example : [lgtm| var"Comparable.min"(a, b)] =
    Expression.app (.varRef "Comparable.min") [.varRef "a", .varRef "b"] :=
  rfl

/-- `x` held between `lo` and `hi`: the shortest declaration the two operations both appear in. -/
@[lgtm] def clampTo as"clamp-to"(x : int)(lo : int)(hi : int) : int :=
  Comparable.min(Comparable.max(x, lo), hi)

#guard (clampTo.check {} []).isOk

#guard !(({ clampTo with resultType := [lgtm_ty| string] } : FuncDecl).check {} []).isOk

-- `::` binds looser than `+`.
example : [lgtm| x + 1 :: xs] = Expression.listCons (.plus (.varRef "x") (.intLit 1)) (.varRef "xs") :=
  rfl

-- `==` binds looser than both.
example : [lgtm| x + 1 == y] = Expression.equals (.plus (.varRef "x") (.intLit 1)) (.varRef "y") :=
  rfl

example :
    [lgtm| x :: xs == ys] =
      Expression.equals (.listCons (.varRef "x") (.varRef "xs")) (.varRef "ys") :=
  rfl

-- `==` is non-associative; comparisons are `bool` operands.
example :
    [lgtm| (x == y) == b] = Expression.equals (.equals (.varRef "x") (.varRef "y")) (.varRef "b") :=
  rfl

-- `<` and `<=` are at `==`'s level.
example : [lgtm| x <= y] = Expression.le (.varRef "x") (.varRef "y") :=
  rfl

example : [lgtm| x + 1 < y] = Expression.lt (.plus (.varRef "x") (.intLit 1)) (.varRef "y") :=
  rfl

-- Comparisons are non-associative; nesting needs parentheses.
example :
    [lgtm| (x < y) == b] = Expression.equals (.lt (.varRef "x") (.varRef "y")) (.varRef "b") :=
  rfl

-- `&&` and `||` bind looser than `==`, and `||` looser than `&&`.
example :
    [lgtm| x == y && b] = Expression.boolAnd (.equals (.varRef "x") (.varRef "y")) (.varRef "b") :=
  rfl

example :
    [lgtm| b && x == y] = Expression.boolAnd (.varRef "b") (.equals (.varRef "x") (.varRef "y")) :=
  rfl

example :
    [lgtm| a || b && c] = Expression.boolOr (.varRef "a") (.boolAnd (.varRef "b") (.varRef "c")) :=
  rfl

example :
    [lgtm| a && b || c] = Expression.boolOr (.boolAnd (.varRef "a") (.varRef "b")) (.varRef "c") :=
  rfl

example :
    [lgtm| (a || b) && c] =
      Expression.boolAnd (.boolOr (.varRef "a") (.varRef "b")) (.varRef "c") :=
  rfl

-- Both are left-associative.
example :
    [lgtm| a && b && c] = Expression.boolAnd (.boolAnd (.varRef "a") (.varRef "b")) (.varRef "c") :=
  rfl

example :
    [lgtm| a || b || c] = Expression.boolOr (.boolOr (.varRef "a") (.varRef "b")) (.varRef "c") :=
  rfl

-- `not` binds like application.
example :
    [lgtm| not b && c] = Expression.boolAnd (.boolNot (.varRef "b")) (.varRef "c") :=
  rfl

example :
    [lgtm| not (b && c)] = Expression.boolNot (.boolAnd (.varRef "b") (.varRef "c")) :=
  rfl

example : [lgtm| not x == y] = Expression.equals (.boolNot (.varRef "x")) (.varRef "y") :=
  rfl

-- Its operand is at `max`.
example : [lgtm| not f(x)] = Expression.boolNot (.app (.varRef "f") [.varRef "x"]) :=
  rfl

example : [lgtm| not not b] = Expression.boolNot (.boolNot (.varRef "b")) :=
  rfl

-- `var` escapes the keyword.
example : [lgtm| var "not"] = Expression.varRef "not" :=
  rfl

-- List literals.
example : [lgtm| [ : int]] = Expression.listNil .int :=
  rfl

example :
    [lgtm| ["!", s : string]] =
      Expression.listCons (.stringLit "!") (.listCons (.varRef "s") (.listNil .string)) :=
  rfl

-- `[]`/`::` alternatives make a `listMatch`.
example :
    [lgtm| match xs with | [] => 0 | hd :: tl => hd] =
      Expression.listMatch (.varRef "xs") (.intLit 0) "hd" "tl" (.varRef "hd") :=
  rfl

-- Alternatives extend as far right as possible.
example :
    [lgtm| match xs with | [] => 0 | hd :: tl => match tl with | [] => 1 | a :: b => a] =
      Expression.listMatch (.varRef "xs") (.intLit 0) "hd" "tl"
        (.listMatch (.varRef "tl") (.intLit 1) "a" "b" (.varRef "a")) :=
  rfl

example :
    [lgtm| (match xs with | [] => 0 | hd :: tl => hd) + 1] =
      Expression.plus (.listMatch (.varRef "xs") (.intLit 0) "hd" "tl" (.varRef "hd"))
        (.intLit 1) :=
  rfl

-- Other alternatives are not a `listMatch`.
example :
    [lgtm| match c with | Red => 0 | Rgb(r, g, b) => r] =
      Expression.indMatch (.varRef "c")
        [("Red", [], .intLit 0), ("Rgb", ["r", "g", "b"], .varRef "r")] :=
  rfl

example :
    [lgtm| match o with | none => 0 | some(x) => x] =
      Expression.optionMatch (.varRef "o") (.intLit 0) "x" (.varRef "x") :=
  rfl

/-- The head of `xs`, or `d` if empty. -/
@[lgtm] def headOr as"head-or"(xs : list int)(d : int) : int :=
  match xs with | [] => d | hd :: tl => hd

#guard (headOr.check {} []).isOk

-- Branches share a type; `hd : int`, `tl : list int`.
#guard
  !(({ headOr with body := [lgtm| match xs with | [] => d | hd :: tl => "a"] } : FuncDecl).check {}
        []).isOk

-- The scrutinee must be a list.
#guard
  !(({ headOr with parameters := [("xs", [lgtm_ty| option int]), ("d", .int)] } : FuncDecl).check {}
        []).isOk

-- [ref:lgtm_two_case_match]
/-- error: a match on a list takes `[]` first and `::` second -/
#guard_msgs (error) in
#check [lgtm| match xs with | hd :: tl => hd | [] => 0]

/-- error: a match on a list has two alternatives: `| [] => ... | hd :: tl => ...` -/
#guard_msgs (error) in
#check [lgtm| match xs with | [] => 0]

-- Bound names are scoped to their alternative.
/-- error: no variable named 'hd' is in scope -/
#guard_msgs (error) in
@[lgtm] def headOfEmpty as"head-of-empty"(xs : list int) : int :=
  match xs with | [] => hd | hd :: tl => hd

-- Builtin calls elaborate to `prim` [ref:lgtm_builtin_call_names].
example : [lgtm| List.reverse(xs)] = Expression.prim (.builtin .listReverse) [] [.varRef "xs"] :=
  rfl

example : [lgtm| List.length(xs)] = Expression.prim (.builtin .listLength) [] [.varRef "xs"] :=
  rfl

example : [lgtm| String.length(s)] = Expression.prim (.builtin .stringLength) [] [.varRef "s"] :=
  rfl

example : [lgtm| FilePath.fileName(s)] = Expression.prim (.builtin .filePathFileName) []
    [.varRef "s"] :=
  rfl

-- Application is uncurried.
example : [lgtm| f(1, "a")] = Expression.app (.varRef "f") [.intLit 1, .stringLit "a"] :=
  rfl

example : [lgtm| f()] = Expression.app (.varRef "f") [] :=
  rfl

example : [lgtm| f(1)(2)] = Expression.app (.app (.varRef "f") [.intLit 1]) [.intLit 2] :=
  rfl

example :
    [lgtm| fun(x : int)(y : string) => y] =
      Expression.lam [("x", .int), ("y", .string)] (.varRef "y") :=
  rfl

example : [lgtm| fun => 1] = Expression.lam [] (.intLit 1) :=
  rfl

-- Lambda bodies extend as far right as possible.
example :
    [lgtm| fun(x : int) => x + 1] =
      Expression.lam [("x", .int)] (.plus (.varRef "x") (.intLit 1)) :=
  rfl

-- `let` bodies extend as far right as possible.
example :
    [lgtm| let x := 1; let y := 2; x + y] =
      Expression.let_ "x" (.intLit 1) (.let_ "y" (.intLit 2) (.plus (.varRef "x") (.varRef "y"))) :=
  rfl

example :
    [lgtm| fun(n : int) => let m := n + 1; m + m] =
      Expression.lam [("n", .int)]
        (.let_ "m" (.plus (.varRef "n") (.intLit 1)) (.plus (.varRef "m") (.varRef "m"))) :=
  rfl

-- The bound expression ends at `;`.
example :
    [lgtm| let f := fun(x : int) => x; f(1)] =
      Expression.let_ "f" (.lam [("x", .int)] (.varRef "x")) (.app (.varRef "f") [.intLit 1]) :=
  rfl

example :
    [lgtm| (let x := 1; x) + 2] =
      Expression.plus (.let_ "x" (.intLit 1) (.varRef "x")) (.intLit 2) :=
  rfl

example : [lgtm| if b then (1) else (2)] = Expression.ite (.varRef "b") (.intLit 1) (.intLit 2) :=
  rfl

-- The mandatory branch parentheses make `if` an atom.
example :
    [lgtm| if b then (1) else (2) + 1] =
      Expression.plus (.ite (.varRef "b") (.intLit 1) (.intLit 2)) (.intLit 1) :=
  rfl

example :
    [lgtm| if b then (let x := 1; x) else (match c with | Red => 0)] =
      Expression.ite (.varRef "b") (.let_ "x" (.intLit 1) (.varRef "x"))
        (.indMatch (.varRef "c") [("Red", [], .intLit 0)]) :=
  rfl

example :
    [lgtm| if if b then (c) else (d) then (1) else (2)] =
      Expression.ite (.ite (.varRef "b") (.varRef "c") (.varRef "d")) (.intLit 1) (.intLit 2) :=
  rfl

-- Identifiers are IR names, never Lean ones.
private def n : Expression :=
  .intLit 99

example : [lgtm| n] = Expression.varRef "n" :=
  rfl

example : [lgtm| ~(n) + 1] = Expression.plus (.intLit 99) (.intLit 1) :=
  rfl

example : [lgtm_ty| list~(Ty.int)] = Ty.list .int :=
  rfl

/-- Add `x` to one less than `y`. -/
@[lgtm] def addPred as"add-pred"(x : int)(y : int) : int := x + (y - 1)

example :
    addPred =
      { docstring := "Add `x` to one less than `y`."
        name := "add-pred"
        parameters := [("x", .int), ("y", .int)]
        body := .plus (.varRef "x") (.minus (.varRef "y") (.intLit 1))
        resultType := .int } :=
  rfl

#guard (addPred.check {} []).isOk

/-- Put `s` after an exclamation mark. -/
@[lgtm] def bang(s : string) : list string := ["!", s : string]

-- With no `as`, the IR name is the Lean name.
example : bang.name = "bang" :=
  rfl

#guard (bang.check {} []).isOk

/-- Every element of `xs` plus one. -/
@[lgtm] def bumpAll as "bump-all" (xs : list int) : list int :=
  List.map(xs, fun (x : int) => x + 1)

#guard (bumpAll.check {} []).isOk

example :
    bumpAll.body = Expression.prim (.builtin .listMap) [] [.varRef "xs", .lam [("x", .int)]
      (.plus (.varRef "x") (.intLit 1))] :=
  rfl

-- Operand type errors come from the type checker, via the builtin's scheme.
/-- error: operand 1 of `List.map` has type int where list 'a was expected -/
#guard_msgs (error) in
@[lgtm] def chkMapInt(n : int) : list int :=
  List.map(n, fun (x : int) => x)

-- Builtin arity is checked by the elaborator.
/-- error: 'List.map' takes 2 argument(s), but 1 are given here -/
#guard_msgs (error) in
@[lgtm] def chkMapArity(xs : list int) : list int :=
  List.map(xs)

/-- Whether `xs` is empty or is `ys`. -/
@[lgtm] def emptyOrEqual as"empty-or-equal"(xs : list int)(ys : list int) : bool :=
  List.length(xs) == 0 || xs == ys

#guard (emptyOrEqual.check {} []).isOk

-- No truthiness: operands must be `bool`.
#guard !(({ emptyOrEqual with body := [lgtm| List.length(xs) || xs == ys] } : FuncDecl).check {} []).isOk

/-- Whether `x` and `y` are equal. -/
@[lgtm] def same(x : int)(y : int) : bool := x == y

#guard (same.check {} []).isOk

-- Operands share a type; functions (and lists of them) are not comparable [ref:comparable_types].
#guard !(({ same with body := [lgtm| x == "a"] } : FuncDecl).check {} []).isOk

private def fnTy : Ty :=
  [lgtm_ty| (int) -> int]

private def sameFns : FuncDecl :=
  { same with
    parameters := [("g", fnTy), ("h", fnTy)], body := [lgtm| g == h] }

private def sameFnLists : FuncDecl :=
  { sameFns with parameters := [("g", .list fnTy), ("h", .list fnTy)] }

#guard !(sameFns.check {} []).isOk

#guard !(sameFnLists.check {} []).isOk

@[lgtm] def three : int := 3

#guard (three.check {} []).isOk

-- A declared dotted name is one IR name [ref:lgtm_dotted_ident].  Nullary calls still need `()`.
@[lgtm] def Nested.one : int := 1

example : [lgtm| Nested.one] = Expression.varRef "Nested.one" :=
  rfl

example : [lgtm| Nested.one()] = Expression.app (.varRef "Nested.one") [] :=
  rfl

#guard
  (({ three with body := [lgtm| Nested.one()] } : FuncDecl).check {}
      [("Nested.one", Nested.one)]).isOk

#guard
  !(({ three with body := [lgtm| Nested.one] } : FuncDecl).check {}
        [("Nested.one", Nested.one)]).isOk

-- An undeclared dotted name is field reads; postfix `.` reads a field of a declared one.
example : [lgtm| Nested.two] = Expression.structGet (.varRef "Nested") "two" :=
  rfl

example : [lgtm| (var"Nested.one").x] = Expression.structGet (.varRef "Nested.one") "x" :=
  rfl

-- `private` affects only the Lean declaration.
/-- One more than `x`. -/
@[lgtm] private def succ as"succ-one"(x : int) : int := x + 1

example : succ.name = "succ-one" :=
  rfl

#guard (succ.check {} []).isOk

-- Fragments may be ill typed; `check` rejects them.
#guard !(({ three with body := [lgtm| 1 + "a"] } : FuncDecl).check {} []).isOk

/-! ### Structs -/

example : [lgtm_ty| struct Point] = Ty.struct "Point" :=
  rfl

example : [lgtm_ty| struct"my-struct"] = Ty.struct "my-struct" :=
  rfl

example :
    [lgtm| new Point{x = 1, y = 2}] =
      Expression.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)] :=
  rfl

-- Fields may be given in any order; the written order is kept.
example :
    [lgtm| new Point{y = 2, x = 1}] =
      Expression.structNew "Point" [("y", .intLit 2), ("x", .intLit 1)] :=
  rfl

example : [lgtm| new"my-struct"{f = n}] = Expression.structNew "my-struct" [("f", .varRef "n")] :=
  rfl

example : [lgtm| new Point{}] = Expression.structNew "Point" [] :=
  rfl

-- Field reads: dotted identifier [ref:lgtm_dotted_ident] or postfix `.`.
example : [lgtm| p.x] = Expression.structGet (.varRef "p") "x" :=
  rfl

example : [lgtm| p.origin.x] = Expression.structGet (.structGet (.varRef "p") "origin") "x" :=
  rfl

example : [lgtm| f(1).x] = Expression.structGet (.app (.varRef "f") [.intLit 1]) "x" :=
  rfl

example :
    [lgtm| (new Point{x = 1, y = 2}).x] =
      Expression.structGet (.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)]) "x" :=
  rfl

example : [lgtm| (var"my-struct").x] = Expression.structGet (.varRef "my-struct") "x" :=
  rfl

-- Updates name any subset of fields, in any order.
example : [lgtm| {p with x := 1}] = Expression.structUpdate (.varRef "p") [("x", .intLit 1)] :=
  rfl

example :
    [lgtm| {new Point { x = 1, y = 2 } with x := 3}] =
      Expression.structUpdate (.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)])
        [("x", .intLit 3)] :=
  rfl

example :
    [lgtm| {p with y := 2, x := 1}] =
      Expression.structUpdate (.varRef "p") [("y", .intLit 2), ("x", .intLit 1)] :=
  rfl

example :
    [lgtm| {{p with x := 1} with y := 2}] =
      Expression.structUpdate (.structUpdate (.varRef "p") [("x", .intLit 1)]) [("y", .intLit 2)] :=
  rfl

/-- A point in the plane. -/
@[lgtm] structure Point where
  x : int
  y : int

example : Point = { name := "Point", fields := [("x", .int), ("y", .int)] } :=
  rfl

@[lgtm] structure Renamed as"my-struct" where
  f : list int

example : Renamed.name = "my-struct" :=
  rfl

@[lgtm] structure Nothing where

example : Nothing.fields = [] :=
  rfl

@[lgtm] private structure Box where
  label : string
  origin : struct Point
  step : (int) -> int

example :
    Box.fields = [("label", .string), ("origin", .struct "Point"), ("step", .fn [.int] .int)] :=
  rfl

-- [ref:struct_field_names_unique]
/-- error: duplicate field `x`: a declaration names each field once -/
#guard_msgs in
@[lgtm] structure TwoXs where
  x : int
  x : string

-- Field names are per-struct.
@[lgtm] private structure OtherX where
  x : string

example : OtherX.fields = [("x", .string)] :=
  rfl

/-- `fun (p : Point) => new Point { x = p.y, y = p.x }` -/
@[lgtm] def swap(p : struct Point) : struct Point := new Point{x = p.y, y = p.x}

#guard (swap.check { ss := Structs.ofDecls [Point] } []).isOk

#guard !(swap.check {} []).isOk

/-- Whether two points are equal. -/
@[lgtm] def samePoint as"same-point"(p : struct Point)(q : struct Point) : bool := p == q

#guard (samePoint.check { ss := Structs.ofDecls [Point] } []).isOk

#guard !(samePoint.check {} []).isOk

private def sameBox : FuncDecl :=
  { samePoint with parameters := [("p", .struct "Box"), ("q", .struct "Box")] }

-- `Box` has a function field, so is not comparable.
#guard !(sameBox.check { ss := Structs.ofDecls [Point, Box] } []).isOk

/-! ### Inductive types -/

example : [lgtm_ty| inductive Color] = Ty.ind "Color" :=
  rfl

example : [lgtm_ty| inductive "my-type"] = Ty.ind "my-type" :=
  rfl

example : [lgtm| new Color.Red()] = Expression.indNew "Color" "Red" [] :=
  rfl

example :
    [lgtm| new Color.Rgb(1, 2, 3)] =
      Expression.indNew "Color" "Rgb" [.intLit 1, .intLit 2, .intLit 3] :=
  rfl

example : [lgtm| new"my-type""my-ctor"(n)] = Expression.indNew "my-type" "my-ctor" [.varRef "n"] :=
  rfl

example :
    [lgtm| new Tree.Node(new Tree.Leaf(), new Tree.Leaf())] =
      Expression.indNew "Tree" "Node" [.indNew "Tree" "Leaf" [], .indNew "Tree" "Leaf" []] :=
  rfl

example :
    [lgtm| match f(1) with | Circle(r) => r] =
      Expression.indMatch (.app (.varRef "f") [.intLit 1]) [("Circle", ["r"], .varRef "r")] :=
  rfl

-- Alternatives extend to the next `|`.
example :
    [lgtm| match c with | Red => 1 + 2 | Green => let x := 1; x + x] =
      Expression.indMatch (.varRef "c")
        [("Red", [], .plus (.intLit 1) (.intLit 2)),
          ("Green", [], .let_ "x" (.intLit 1) (.plus (.varRef "x") (.varRef "x")))] :=
  rfl

example :
    [lgtm| (match c with | Red => 1) + 2] =
      Expression.plus (.indMatch (.varRef "c") [("Red", [], .intLit 1)]) (.intLit 2) :=
  rfl

-- Exhaustiveness is the type checker's job.
example : [lgtm| match c with] = Expression.indMatch (.varRef "c") [] :=
  rfl

/-- A colour. -/
@[lgtm] inductive Color where
  | Red
  | Green
  | Blue

example : Color = { name := "Color", constructors := [("Red", []), ("Green", []), ("Blue", [])] } :=
  rfl

@[lgtm] inductive Shape where
  | Circle(int)
  | Rect(int, int)

example : Shape.constructors = [("Circle", [.int]), ("Rect", [.int, .int])] :=
  rfl

-- Constructor arguments may have any type, including the type being declared.
@[lgtm] inductive Tree where
  | Leaf
  | Node(inductive Tree, inductive Tree)

example : Tree.constructors = [("Leaf", []), ("Node", [.ind "Tree", .ind "Tree"])] :=
  rfl

@[lgtm] inductive Wrapped where
  | C(list int, struct Point, (int) -> int)

example : Wrapped.constructors = [("C", [.list .int, .struct "Point", .fn [.int] .int])] :=
  rfl

@[lgtm] inductive RenamedInd as"my-type" where
  | C

example : RenamedInd.name = "my-type" :=
  rfl

@[lgtm] private inductive NoCtors where

example : NoCtors.constructors = [] :=
  rfl

-- [ref:inductive_constructor_names_unique]
/-- error: duplicate constructor `Red`: a declaration names each constructor once -/
#guard_msgs in
@[lgtm] inductive TwoReds where
  | Red
  | Green
  | Red(int)

-- Constructor names are per-type.
@[lgtm] private inductive Hue where
  | Red
  | Green

example : Hue.constructors = [("Red", []), ("Green", [])] :=
  rfl

/-- The perimeter of `s`. -/
@[lgtm] def perimeter(s : inductive Shape) : int :=
  match s with | Circle(r) => r + r + r + r + r + r | Rect(w, h) => w + w + h + h

#guard (perimeter.check { is := Inductives.ofDecls [Shape] } []).isOk

/-- Whether two trees are equal.  Recursive types are comparable. -/
@[lgtm] def sameTree as"same-tree"(a : inductive Tree)(b : inductive Tree) : bool := a == b

#guard (sameTree.check { is := Inductives.ofDecls [Tree] } []).isOk

#guard !(sameTree.check {} []).isOk

/-- Not comparable: `Wrapped` carries a function. -/
private def sameWrapped : FuncDecl :=
  { sameTree with parameters := [("a", .ind "Wrapped"), ("b", .ind "Wrapped")] }

#guard
  !(sameWrapped.check { ss := Structs.ofDecls [Point], is := Inductives.ofDecls [Wrapped] } []).isOk

/-! ### Options -/

example : [lgtm_ty| option int] = Ty.option .int :=
  rfl

example : [lgtm_ty| option list int] = Ty.option (.list .int) :=
  rfl

example : [lgtm_ty| option((int) -> int)] = Ty.option (.fn [.int] .int) :=
  rfl

example : [lgtm_ty| (option int) -> option string] = Ty.fn [.option .int] (.option .string) :=
  rfl

-- [ref:lgtm_type_annotations]
example : [lgtm| some(1)] = Expression.optionSome (.intLit 1) :=
  rfl

example : [lgtm| none : int] = Expression.optionNone .int :=
  rfl

example : [lgtm| none : ((int) -> int)] = Expression.optionNone (.fn [.int] .int) :=
  rfl

example : [lgtm| some(none : int)] = Expression.optionSome (.optionNone .int) :=
  rfl

-- [tag:lgtm_parenthesized_ascription] DSL code writes `(none : T)` so the text looks like a Lean
-- ascription; it is just the `(e)` form.
example : [lgtm| (none : int)] = Expression.optionNone .int :=
  rfl

-- [ref:lgtm_dsl_keywords]
example : [lgtm| var"some"] = Expression.varRef "some" :=
  rfl

example : (some 1 : Option Nat) = Option.some 1 :=
  rfl

-- As operands; the annotation ends at the type.
example :
    [lgtm| some(1) == none : int] =
      Expression.equals (.optionSome (.intLit 1)) (.optionNone .int) :=
  rfl

example :
    [lgtm| f(some(1), none : int)] =
      Expression.app (.varRef "f") [.optionSome (.intLit 1), .optionNone .int] :=
  rfl

-- Inside a list literal, parenthesize to disambiguate the `:`.
example :
    [lgtm| [(none : int) : option int]] =
      Expression.listCons (.optionNone .int) (.listNil (.option .int)) :=
  rfl

-- `none`/`some` alternatives make an `optionMatch`.
example :
    [lgtm| match o with | none => 0 | some(x) => x + 1] =
      Expression.optionMatch (.varRef "o") (.intLit 0) "x" (.plus (.varRef "x") (.intLit 1)) :=
  rfl

-- Alternatives extend as far right as possible.
example :
    [lgtm| match o with | none => 0 | some(x) => match x with | none => 1 | some(y) => y] =
      Expression.optionMatch (.varRef "o") (.intLit 0) "x"
        (.optionMatch (.varRef "x") (.intLit 1) "y" (.varRef "y")) :=
  rfl

example :
    [lgtm| (match o with | none => 0 | some(x) => x) + 1] =
      Expression.plus (.optionMatch (.varRef "o") (.intLit 0) "x" (.varRef "x")) (.intLit 1) :=
  rfl

-- Keyword heads match only exactly, not as prefixes.
example :
    [lgtm| match c with | noneOfThese => 0 | someThing(y) => y] =
      Expression.indMatch (.varRef "c")
        [("noneOfThese", [], .intLit 0), ("someThing", ["y"], .varRef "y")] :=
  rfl

/-- One more than what `o` holds, or zero. -/
@[lgtm] def succOrZero as"succ-or-zero"(o : option int) : int :=
  match o with | none => 0 | some(x) => x + 1

#guard (succOrZero.check {} []).isOk

-- Branches share a type; `x` is at the option's element type.
#guard
  !(({ succOrZero with body := [lgtm| match o with | none => 0 | some(x) => "a"] } : FuncDecl).check
        {} []).isOk

-- The scrutinee must be an option.
#guard
  !(({ succOrZero with parameters := [("o", [lgtm_ty| list int])] } : FuncDecl).check {} []).isOk

/-- Whether two options are equal. -/
@[lgtm] def sameOpt as"same-opt"(a : option int)(b : option int) : bool := a == b

#guard (sameOpt.check {} []).isOk

-- Not comparable when the element type is not.
#guard
  !(({ sameOpt with parameters := [("a", .option fnTy), ("b", .option fnTy)] } : FuncDecl).check {}
        []).isOk

-- [ref:lgtm_two_case_match]
/-- error: a match on an option takes `none` first and `some` second -/
#guard_msgs (error) in
#check [lgtm| match o with | some(x) => x | none => 0]

/-- error: a match on an option has two alternatives: `| none => ... | some(x) => ...` -/
#guard_msgs (error) in
#check [lgtm| match o with | none => 0]

/-- error: `some` holds one value, so its alternative binds one name: `| some(x) => ...` -/
#guard_msgs (error) in
#check [lgtm| match o with | none => 0 | some(x, y) => x]

/-- error: `none` holds nothing, so its alternative binds no names -/
#guard_msgs (error) in
#check [lgtm| match o with | none(x) => 0 | some(y) => y]

/-! ### Excepts -/

example : [lgtm_ty| except string int] = Ty.except .string .int :=
  rfl

example : [lgtm_ty| except string list int] = Ty.except .string (.list .int) :=
  rfl

example : [lgtm_ty| except list string int] = Ty.except (.list .string) .int :=
  rfl

example : [lgtm_ty| except string((int) -> int)] = Ty.except .string (.fn [.int] .int) :=
  rfl

-- [ref:lgtm_type_annotations]
example : [lgtm| ok(1) : string] = Expression.exceptOk .string (.intLit 1) :=
  rfl

example : [lgtm| error("no") : int] = Expression.exceptError .int (.stringLit "no") :=
  rfl

example :
    [lgtm| ok(ok(1) : string) : string] =
      Expression.exceptOk .string (.exceptOk .string (.intLit 1)) :=
  rfl

-- [ref:lgtm_parenthesized_ascription]
example : [lgtm| (ok(1) : string)] = Expression.exceptOk .string (.intLit 1) :=
  rfl

-- [ref:lgtm_dsl_keywords]
example : [lgtm| var"ok"] = Expression.varRef "ok" :=
  rfl

example : (Except.ok 1 : Except String Nat) = .ok 1 :=
  rfl

-- As operands; the annotation ends at the type.
example :
    [lgtm| ok(1) : string == error("no") : int] =
      Expression.equals (.exceptOk .string (.intLit 1)) (.exceptError .int (.stringLit "no")) :=
  rfl

example :
    [lgtm| f(ok(1) : string, error("no") : int)] =
      Expression.app (.varRef "f")
        [.exceptOk .string (.intLit 1), .exceptError .int (.stringLit "no")] :=
  rfl

-- Inside a list literal, parenthesize to disambiguate the `:`.
example :
    [lgtm| [(ok(1) : string) : except string int]] =
      Expression.listCons (.exceptOk .string (.intLit 1)) (.listNil (.except .string .int)) :=
  rfl

-- `error`/`ok` alternatives make an `exceptMatch`.
example :
    [lgtm| match r with | error(e) => 0 | ok(x) => x + 1] =
      Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x"
        (.plus (.varRef "x") (.intLit 1)) :=
  rfl

-- Alternatives extend as far right as possible.
example :
    [lgtm| match r with | error(e) => 0 | ok(x) => match x with | error(e2) => 1 | ok(y) => y] =
      Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x"
        (.exceptMatch (.varRef "x") "e2" (.intLit 1) "y" (.varRef "y")) :=
  rfl

example :
    [lgtm| (match r with | error(e) => 0 | ok(x) => x) + 1] =
      Expression.plus (.exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.varRef "x")) (.intLit 1) :=
  rfl

-- Keyword heads match only exactly, not as prefixes.
example :
    [lgtm| match c with | errorish => 0 | okish(y) => y] =
      Expression.indMatch (.varRef "c")
        [("errorish", [], .intLit 0), ("okish", ["y"], .varRef "y")] :=
  rfl

/-- What `r` holds, or zero on failure. -/
@[lgtm] def intOrZero as"int-or-zero"(r : except string int) : int :=
  match r with | error(e) => 0 | ok(x) => x

#guard (intOrZero.check {} []).isOk

-- Branches share a type; `e : string`, `x : int`.
#guard
  !(({ intOrZero with body := [lgtm| match r with | error(e) => 0 | ok(x) => "a"] } :
        FuncDecl).check {} []).isOk

#guard
  !(({ intOrZero with body := [lgtm| match r with | error(e) => e | ok(x) => x] } :
        FuncDecl).check {} []).isOk

/-- Whether two excepts are equal. -/
@[lgtm] def sameExcept as"same-except"(a : except string int)(b : except string int) : bool :=
  a == b

#guard (sameExcept.check {} []).isOk

-- Not comparable when either half is not.
#guard
  !(({ sameExcept with
        parameters := [("a", .except fnTy .int), ("b", .except fnTy .int)] } : FuncDecl).check {}
        []).isOk

-- Excepts are not orderable [ref:orderable_types].
#guard
  !(({ sameExcept with body := [lgtm| a <= b] } : FuncDecl).check {} []).isOk

-- [ref:lgtm_two_case_match]
/-- error: a match on an except takes `error` first and `ok` second -/
#guard_msgs (error) in
#check [lgtm| match r with | ok(x) => x | error(e) => 0]

/-- error: a match on an except has two alternatives: `| error(e) => ... | ok(x) => ...` -/
#guard_msgs (error) in
#check [lgtm| match r with | error(e) => 0]

/-- error: `ok` holds one value, so its alternative binds one name: `| ok(x) => ...` -/
#guard_msgs (error) in
#check [lgtm| match r with | error(e) => 0 | ok(x, y) => x]

/-- error: `error` holds one value, so its alternative binds one name: `| error(e) => ...` -/
#guard_msgs (error) in
#check [lgtm| match r with | error() => 0 | ok(y) => y]

/-! ### Hashmaps -/

example : [lgtm_ty| hashmap string int] = Ty.hashmap .string .int :=
  rfl

example : [lgtm_ty| hashmap string list int] = Ty.hashmap .string (.list .int) :=
  rfl

example : [lgtm_ty| hashmap list string int] = Ty.hashmap (.list .string) .int :=
  rfl

example : [lgtm_ty| hashmap string((int) -> int)] = Ty.hashmap .string (.fn [.int] .int) :=
  rfl

-- [ref:lgtm_type_annotations]
example : [lgtm| hashmap(string, int)] = Expression.prim (.builtin .hashmapEmpty) [.string, .int]
    [] :=
  rfl

example :
    [lgtm| hashmap(string, (int) -> int)] = Expression.prim (.builtin .hashmapEmpty) [.string, (.fn [.int] .int)] [] :=
  rfl

-- [ref:lgtm_dsl_keywords]
example : [lgtm| var"hashmap"] = Expression.varRef "hashmap" :=
  rfl

-- Lookup (no space before `[`).
example : [lgtm| m[k]] = Expression.prim (.builtin .hashmapGet) [] [.varRef "m", .varRef "k"] :=
  rfl

-- Binds like a field read.
example :
    [lgtm| m[a][b]] =
      Expression.prim (.builtin .hashmapGet) []
          [.prim (.builtin .hashmapGet) [] [(.varRef "m"), (.varRef "a")], .varRef "b"] :=
  rfl

example : [lgtm| p.m[k]] = Expression.prim (.builtin .hashmapGet) []
    [.structGet (.varRef "p") "m", .varRef "k"] :=
  rfl

-- As an operand.
example :
    [lgtm| m[k] == none : int] =
      Expression.equals (.prim (.builtin .hashmapGet) []
          [.varRef "m", .varRef "k"]) (.optionNone .int) :=
  rfl

example :
    [lgtm| Map.insert(m, k, 1)] =
      Expression.prim (.builtin .hashmapPut) [] [.varRef "m", .varRef "k", .intLit 1] :=
  rfl

-- `{ ... with ... }` is always a struct update.
example : [lgtm| {p with }] = Expression.structUpdate (.varRef "p") [] :=
  rfl

example :
    [lgtm| Map.insert(m, "a", 1)["a"]] =
      Expression.prim (.builtin .hashmapGet) []
          [.prim (.builtin .hashmapPut) [] [(.varRef "m"), (.stringLit "a"), (.intLit 1)],
           .stringLit "a"] :=
  rfl

-- Brackets dispatch on the inferred operand type.  A list literal is typed even in a fragment.
example :
    [lgtm| [1, 2 : int][0]] =
      Expression.prim (.builtin .listIndex) []
          [.listCons (.intLit 1) (.listCons (.intLit 2) (.listNil .int)), .intLit 0] :=
  rfl

example :
    [lgtm| Map.toList(hashmap(string, int))[0]] =
      Expression.prim (.builtin .listIndex) []
          [.prim (.builtin .hashmapToList) [] [(.prim (.builtin .hashmapEmpty) [.string, .int] [])],
           .intLit 0] :=
  rfl

-- An operand whose type is a hashmap is a lookup.
example :
    [lgtm| hashmap(string, int)["a"]] =
      Expression.prim (.builtin .hashmapGet) []
          [.prim (.builtin .hashmapEmpty) [.string, .int] [], .stringLit "a"] :=
  rfl

-- So is an untyped operand, e.g. a free name in a fragment.
example : [lgtm| xs[0]] = Expression.prim (.builtin .hashmapGet) [] [.varRef "xs", .intLit 0] :=
  rfl

-- Arrays.
example : [lgtm_ty| array int] = Ty.array .int :=
  rfl

example : [lgtm| Array.fromList(xs)] = Expression.prim (.builtin .arrayFromList) []
    [.varRef "xs"] :=
  rfl

example : [lgtm| Array.toList(a)] = Expression.prim (.builtin .arrayToList) [] [.varRef "a"] :=
  rfl

example :
    [lgtm| Array.fromList([1, 2 : int])[0]] =
      Expression.prim (.builtin .arrayIndex) []
          [.prim (.builtin .arrayFromList) []
              [(.listCons (.intLit 1) (.listCons (.intLit 2) (.listNil .int)))],
           .intLit 0] :=
  rfl

/-- The element of `a` at `i`, if any. -/
@[lgtm] def arrayAt as "array-at" (a : array string) (i : int) : option string := a[i]

#guard (arrayAt.check {} []).isOk

example : arrayAt.body = Expression.prim (.builtin .arrayIndex) [] [.varRef "a", .varRef "i"] :=
  rfl

-- Chained indexing: the second bracket is over an `option`, so it is a lookup (see
-- `chkChainedIndex`).
example :
    [lgtm| [[1 : int] : list int][0][0]] =
      Expression.prim (.builtin .hashmapGet) []
          [.prim (.builtin .listIndex) []
              [(.listCons (.listCons (.intLit 1) (.listNil .int)) (.listNil (.list .int))), (.intLit 0)],
           .intLit 0] :=
  rfl

@[lgtm] structure Bag where
  items : list int

/-- The element of `xs` at `i`, or zero.  The parameter type makes the brackets an index. -/
@[lgtm] def elemOr as"elem-or"(xs : list int)(i : int) : int :=
  match xs[i] with | none => 0 | some(x) => x

#guard (elemOr.check {} []).isOk

example :
    elemOr.body =
      Expression.optionMatch (.prim (.builtin .listIndex) []
          [.varRef "xs", .varRef "i"]) (.intLit 0) "x"
        (.varRef "x") :=
  rfl

-- The reading is fixed at elaboration; changing the parameter type afterwards breaks the check.
#guard
  !(({ elemOr with parameters := [("xs", [lgtm_ty| hashmap int int]), ("i", .int)] } :
            FuncDecl).check
        {} []).isOk

/-- Indexing a `let`-bound list. -/
@[lgtm] def firstOrZero as"first-or-zero"(p : struct Point) : int :=
  let ys := [p.x, p.y : int];
  match ys[0] with | none => 0 | some(x) => x

#guard (firstOrZero.check { ss := Structs.ofDecls [Point] } []).isOk

example :
    firstOrZero.body =
      Expression.let_ "ys"
        (.listCons (.structGet (.varRef "p") "x") (.listCons (.structGet (.varRef "p") "y") (.listNil .int)))
        (.optionMatch (.prim (.builtin .listIndex) []
            [.varRef "ys", .intLit 0]) (.intLit 0) "x" (.varRef "x")) :=
  rfl

/-- Indexing a field read (and, below, a call) without parentheses. -/
@[lgtm] def bagAt as"bag-at"(b : struct Bag)(i : int) : option int :=
  b.items[i]

example : bagAt.body = Expression.prim (.builtin .listIndex) []
    [.structGet (.varRef "b") "items", .varRef "i"] :=
  rfl

@[lgtm] def bangAt as"bang-at"(s : string) : option string :=
  bang(s)[0]

example :
    bangAt.body = Expression.prim (.builtin .listIndex) []
        [.app (.varRef "bang") [.varRef "s"], .intLit 0] :=
  rfl

-- Chained indexing does not check: the second bracket is a lookup over an `option`.
/-- error: operand 1 of `Map.get?` has type option list int where hashmap 'a 'b was expected -/
#guard_msgs (error) in
@[lgtm] def chkChainedIndex(xss : list list int) : option int :=
  xss[0][0]

example :
    chkChainedIndex.body =
      Expression.prim (.builtin .hashmapGet) []
          [.prim (.builtin .listIndex) [] [(.varRef "xss"), (.intLit 0)], .intLit 0] :=
  rfl

-- Tuple types.
example : [lgtm_ty| tuple(string, int)] = Ty.tuple [.string, .int] :=
  rfl

example : [lgtm_ty| tuple()] = Ty.tuple [] :=
  rfl

example : [lgtm_ty| tuple(int)] = Ty.tuple [.int] :=
  rfl

example : [lgtm_ty| hashmap tuple(string, int)int] = Ty.hashmap (.tuple [.string, .int]) .int :=
  rfl

-- `Map.toList`.
example : [lgtm| Map.toList(m)] = Expression.prim (.builtin .hashmapToList) [] [.varRef "m"] :=
  rfl

-- `Map.map`; the name alone fixes the operation, whatever the operand's type.
example :
    [lgtm| Map.map(hashmap(string, int), f)] =
      Expression.prim (.builtin .hashmapMap) []
          [.prim (.builtin .hashmapEmpty) [.string, .int] [], .varRef "f"] :=
  rfl

-- The function takes the key, then the value.
example : [lgtm| Map.map(hashmap(string, int), fun (k : string) (v : int) => v + 1)]
    = Expression.prim (.builtin .hashmapMap) []
        [.prim (.builtin .hashmapEmpty) [.string, .int] [],
         .lam [("k", .string), ("v", .int)] (.plus (.varRef "v") (.intLit 1))] := rfl

-- Its result is a map operand.
example :
    [lgtm| Map.map(hashmap(string, int), f)[k]] =
      Expression.prim (.builtin .hashmapGet) []
          [.prim (.builtin .hashmapMap) []
              [(.prim (.builtin .hashmapEmpty) [.string, .int] []), (.varRef "f")],
           .varRef "k"] :=
  rfl

-- `List.map`, over any operand.
example : [lgtm| List.map(xs, f)] = Expression.prim (.builtin .listMap) []
    [.varRef "xs", .varRef "f"] :=
  rfl

-- `map` is an ordinary name; `list` is a keyword and needs `var`.
example : [lgtm| map] = Expression.varRef "map" :=
  rfl

example : [lgtm| var"list"] = Expression.varRef "list" :=
  rfl

-- `List.flatMap`.
example : [lgtm| List.flatMap(xs, f)] = Expression.prim (.builtin .listFlatMap) []
    [.varRef "xs", .varRef "f"] :=
  rfl

example :
    [lgtm| List.flatMap(xs, fun (x : int) => [x, x : int])] =
      Expression.prim (.builtin .listFlatMap) []
          [.varRef "xs",
           .lam [("x", .int)] (.listCons (.varRef "x") (.listCons (.varRef "x") (.listNil .int)))] :=
  rfl

-- `List.filter`.
example : [lgtm| List.filter(xs, f)] = Expression.prim (.builtin .listFilter) []
    [.varRef "xs", .varRef "f"] :=
  rfl

example :
    [lgtm| List.filter(xs, fun (x : int) => x == 0)] =
      Expression.prim (.builtin .listFilter) []
          [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))] :=
  rfl

-- `List.findIndex`.
example : [lgtm| List.findIndex(xs, f)] = Expression.prim (.builtin .listFindIndex) []
    [.varRef "xs", .varRef "f"] :=
  rfl

-- `List.sortOn`.
example : [lgtm| List.sortOn(xs, f)] = Expression.prim (.builtin .listSortOn) []
    [.varRef "xs", .varRef "f"] :=
  rfl

-- `List.sortBy`.
example : [lgtm| List.sortBy(xs, f)] = Expression.prim (.builtin .listSortBy) []
    [.varRef "xs", .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortBy(xs, fun (a : int) (b : int) => b <= a)] =
      Expression.prim (.builtin .listSortBy) []
          [.varRef "xs", .lam [("a", .int), ("b", .int)] (.le (.varRef "b") (.varRef "a"))] :=
  rfl

-- `List.foldl(xs, init, step)`; `step` takes the accumulator, then the element.
example :
    [lgtm| List.foldl(xs, 0, f)] = Expression.prim (.builtin .listFoldl) []
        [.varRef "xs", .intLit 0, .varRef "f"] :=
  rfl

example :
    [lgtm| List.foldl(xs, 0, fun (acc : int) (x : int) => acc + x)] =
      Expression.prim (.builtin .listFoldl) []
          [.varRef "xs", .intLit 0,
           .lam [("acc", .int), ("x", .int)] (.plus (.varRef "acc") (.varRef "x"))] :=
  rfl

-- The accumulator need not be of the element type.
@[lgtm] def countFoldl(xs : list string) : int :=
  List.foldl(xs, 0, fun (n : int) (s : string) => n + 1)

/-- error: operand 3 of `List.foldl` has type (int, string) -> string where (string, int) -> string was expected -/
#guard_msgs (error) in
@[lgtm] def chkFoldlParams(xs : list int) : string :=
  List.foldl(xs, "", fun (x : int) (acc : string) => acc)

-- None of these names needs `var`.
example : [lgtm| reverse] = Expression.varRef "reverse" :=
  rfl

example : [lgtm| filter(xs)] = Expression.app (.varRef "filter") [.varRef "xs"] :=
  rfl

/-- The empty map from `string` to `int`. -/
@[lgtm] def noneBound as"none-bound" : hashmap string int := hashmap(string, int)

#guard (noneBound.check {} []).isOk

/-- What `k` is bound to in `m`, or zero. -/
@[lgtm] def getOr as"get-or"(m : hashmap string int)(k : string) : int :=
  match m[k] with | none => 0 | some(x) => x

#guard (getOr.check {} []).isOk

/-- Every value of `m` plus one. -/
@[lgtm] def bump (m : hashmap string int) : hashmap string int :=
  Map.map(m, fun (k : string) (v : int) => v + 1)

#guard (bump.check {} []).isOk

example :
    bump.body =
      Expression.prim (.builtin .hashmapMap) []
          [.varRef "m", .lam [("k", .string), ("v", .int)] (.plus (.varRef "v") (.intLit 1))] :=
  rfl

-- Parameters must be key then value.
/-- error: operand 2 of `Map.map` has type (int, string) -> int where (string, int) -> 'c was expected -/
#guard_msgs (error) in
@[lgtm] def chkBumpSwapped(m : hashmap string int) : hashmap string int :=
  Map.map(m, fun (v : int) (k : string) => v + 1)

-- Key types must be comparable [ref:comparable_types].
#guard
  !(({ noneBound with
              body := [lgtm| hashmap((int) -> int, int)]
              resultType := [lgtm_ty| hashmap((int) -> int)int] } :
            FuncDecl).check
        {} []).isOk

-- Hashmaps are not comparable [ref:hashmap_not_comparable].
#guard !(({ getOr with body := [lgtm| if m == m then (1) else (0)] } : FuncDecl).check {} []).isOk

-- Tuples.
example : [lgtm| tuple(1, "a")] = Expression.tupleNew [.intLit 1, .stringLit "a"] :=
  rfl

example : [lgtm| tuple()] = Expression.tupleNew [] :=
  rfl

example : [lgtm| tuple(1)] = Expression.tupleNew [.intLit 1] :=
  rfl

example :
    [lgtm| tuple(tuple(1), "a")] = Expression.tupleNew [.tupleNew [.intLit 1], .stringLit "a"] :=
  rfl

-- [ref:lgtm_dsl_keywords]
example : [lgtm| var"tuple"] = Expression.varRef "tuple" :=
  rfl

-- Projection binds like a field read.
example : [lgtm| t.0] = Expression.tupleGet (.varRef "t") 0 :=
  rfl

example : [lgtm| t.10] = Expression.tupleGet (.varRef "t") 10 :=
  rfl

example : [lgtm| p.t.0] = Expression.tupleGet (.structGet (.varRef "p") "t") 0 :=
  rfl

example : [lgtm| f(1).0] = Expression.tupleGet (.app (.varRef "f") [.intLit 1]) 0 :=
  rfl

example : [lgtm| m[k].0] = Expression.tupleGet (.prim (.builtin .hashmapGet) []
    [.varRef "m", .varRef "k"]) 0 :=
  rfl

example : [lgtm| tuple(1, "a").0] = Expression.tupleGet (.tupleNew [.intLit 1, .stringLit "a"]) 0 :=
  rfl

-- Chained projection needs parentheses (`0.1` tokenizes as a decimal).
example : [lgtm| (t.0).1] = Expression.tupleGet (.tupleGet (.varRef "t") 0) 1 :=
  rfl

example : [lgtm| (t.0).x] = Expression.structGet (.tupleGet (.varRef "t") 0) "x" :=
  rfl

-- As an operand.
example : [lgtm| t.0 + 1] = Expression.plus (.tupleGet (.varRef "t") 0) (.intLit 1) :=
  rfl

/-- The pair of `s` and `n`. -/
@[lgtm] def pair(s : string)(n : int) : tuple(string, int) := tuple(s, n)

#guard (pair.check {} []).isOk

/-- The first component of `t`. -/
@[lgtm] def fst(t : tuple(string, int)) : string := t.0

#guard (fst.check {} []).isOk

-- An out-of-range index is a type error.
#guard !(({ fst with body := [lgtm| t.2] } : FuncDecl).check {} []).isOk

-- A tuple is comparable iff its components are.
#guard (({ fst with body := [lgtm| if t == t then (t.0) else (t.0)] } : FuncDecl).check {} []).isOk

#guard
  !(({ fst with
              parameters := [("t", [lgtm_ty| tuple(string, hashmap string int)])]
              body := [lgtm| if t == t then (t.0) else (t.0)] } :
            FuncDecl).check
        {} []).isOk

-- `unreachable` [ref:lgtm_type_annotations].
example : [lgtm| unreachable"why" : int] = Expression.unreachable .int "why" :=
  rfl

example :
    [lgtm| unreachable"why" : ((int) -> int)] = Expression.unreachable (.fn [.int] .int) "why" :=
  rfl

-- As an operand; `var` escapes the keyword.
example :
    [lgtm| if b then (1) else (unreachable"why" : int)] =
      Expression.ite (.varRef "b") (.intLit 1) (.unreachable .int "why") :=
  rfl

example :
    [lgtm| unreachable"why" : int + 1] = Expression.plus (.unreachable .int "why") (.intLit 1) :=
  rfl

example : [lgtm| var"unreachable"] = Expression.varRef "unreachable" :=
  rfl

-- [ref:lgtm_parenthesized_ascription]
example : [lgtm| (unreachable"why" : int)] = Expression.unreachable .int "why" :=
  rfl

/-- One less than a positive `n`. -/
@[lgtm] def pred(n : int) : int := if 0 < n then (n - 1) else (unreachable"n is positive" : int)

#guard (pred.check {} []).isOk

-- The annotation must match the sibling branch.
#guard
  !(({ pred with
              body := [lgtm| if 0 < n then (n - 1) else (unreachable"n is positive" : string)] } :
            FuncDecl).check
        {} []).isOk

/-! ## What a command checks where it is written

Each `#guard_msgs` pins the exact error (or, for correct declarations, the absence of one).
Commands log rather than throw, so the Lean declaration is still made.  See "What the commands do
besides declare" in `Lgtm.Lang.Syntax`. -/

@[lgtm] structure ChkPt where
  x : int
  y : int

@[lgtm] inductive ChkHue where
  | Dark
  | Rgb(int, int, int)

@[lgtm] def chkPtX(p : struct ChkPt) : int := p.x

/-! ### Names -/

/-- error: no variable named 'q' is in scope; did you mean 'p'? -/
#guard_msgs (error) in
@[lgtm] def chkUnbound(p : struct ChkPt) : int := q

-- An unresolved dotted name is reported as a whole.
/-- error: nothing named 'q.x' is declared, and 'q' is not a variable in scope -/
#guard_msgs (error) in
@[lgtm] def chkDotted(p : struct ChkPt) : int := q.x

@[lgtm] def Threads.asAlist.sortThreadLists(n : int) : int := n

-- Suggestions tolerate more edits for long names (renames).
/--
error: nothing named 'Threads.asAlist.sortThreads' is declared, and 'Threads' is not a variable in scope; did you mean 'Threads.asAlist.sortThreadLists'?
-/
#guard_msgs (error) in
@[lgtm] def chkRenamed(n : int) : int := Threads.asAlist.sortThreads(n)

/-- error: 'ChkPt' is a struct, not an inductive type: write `struct ChkPt` -/
#guard_msgs (error) in
@[lgtm] def chkWrongKind(p : inductive ChkPt) : int := 1

/-- error: 'ChkHue' is an inductive type, not a struct: write `inductive ChkHue` -/
#guard_msgs (error) in
@[lgtm] def chkWrongKind2(h : struct ChkHue) : int := 1

-- Only caught here; `Program.check` does not check field types [ref:lgtm_scope_prefix].
/-- error: no struct named 'Nope' is declared -/
#guard_msgs (error) in
@[lgtm] structure ChkNoSuchField where
  f : struct Nope

/-- error: struct 'ChkPt' has no field named 'z'; did you mean 'x'? -/
#guard_msgs (error) in
@[lgtm] def chkBadField : struct ChkPt := new ChkPt{z = 1, y = 2}

/-- error: inductive 'ChkHue' has no constructor named 'Darkk'; did you mean 'Dark'? -/
#guard_msgs (error) in
@[lgtm] def chkBadCtor : inductive ChkHue := new ChkHue.Darkk()

/-- error: constructor 'Rgb' of inductive 'ChkHue' carries 3 value(s), but 1 are given here -/
#guard_msgs (error) in
@[lgtm] def chkBadCtorArity : inductive ChkHue := new ChkHue.Rgb(1)

/-- error: 'chkPtX' takes 1 argument(s), but 2 are given here -/
#guard_msgs (error) in
@[lgtm] def chkBadArity(p : struct ChkPt) : int := chkPtX(p, p)

-- `let` scope ends with its body.
/-- error: no variable named 'm' is in scope; did you mean 'n'? -/
#guard_msgs (error) in
@[lgtm] def chkLetEscapes(n : int) : int := (let m := n + 1; m) + m

/-! ### Types

Errors land on the innermost ill-typed subexpression. -/

/-- error: the left operand of `+` has type struct ChkPt where int was expected -/
#guard_msgs (error) in
@[lgtm] def chkDeepTypeError(p : struct ChkPt)(n : int) : int :=
  let a := n + 1;
  (a + (p + 1)) + 3

/-- error: the `else` branch of an `if` has type string where int was expected -/
#guard_msgs (error) in
@[lgtm] def chkBadBranch(b : bool)(n : int) : int := n + (if b then (1) else ("two"))

-- A return type mismatch is reported on the body.
/-- error: this expression has type int where string was expected -/
#guard_msgs (error) in
@[lgtm] def chkWrongResult(n : int) : string := n + 1

-- After a name error, type checking is skipped, so it is reported once.
/-- error: no variable named 'zzqqxx' is in scope -/
#guard_msgs (error) in
@[lgtm] def chkOneErrorOnly(n : int) : string := zzqqxx + 1

/-! ### What is not reported

Correct declarations and bare `[lgtm| ...]` fragments report nothing. -/

#guard_msgs (error) in
@[lgtm] def chkFine(p : struct ChkPt) : int := chkPtX(p) + p.y

#guard_msgs (error) in
example : [lgtm| anything.at.all + unknownName] =
    Expression.plus (.structGet (.structGet (.varRef "anything") "at") "all")
      (.varRef "unknownName") :=
  rfl

-- Self-recursion.
#guard_msgs (error) in
@[lgtm] def chkCountdown(n : int) : int := chkCountdown(n - 1)

-- Self-referential struct.
#guard_msgs (error) in
@[lgtm] structure ChkNest where
  kids : list (struct ChkNest)

-- Mutual recursion via `@[lgtm, forward]`.
#guard_msgs (error) in
@[lgtm, forward] def chkEvenish(n : int) : bool

#guard_msgs (error) in
@[lgtm] def chkOddish(n : int) : bool := chkEvenish(n - 1)

#guard_msgs (error) in
@[lgtm] def chkEvenish(n : int) : bool := chkOddish(n - 1)

/-! ### A term with a splice in it is not checked here

`Program.check` checks it instead. -/

#guard_msgs (error) in
@[lgtm] def chkSpliced(n : int) : string := ~(Expression.plus (.varRef "n") (.intLit 1))

#guard !(chkSpliced.check {} []).isOk

/-! ## The commands are shaped like the Lean declarations they generate

Ordinary Lean declarations still parse with this syntax imported. -/

@[simp] theorem lgtmAttrLeavesLeanAttrsAlone : 1 + 1 = 2 :=
  rfl

@[inline] private def leanDefStillParses (n : Nat) : Nat :=
  n + 1

example : leanDefStillParses 1 = 2 :=
  rfl

private structure LeanStructStillParses where
  f : Nat

private inductive LeanIndStillParses where
  | a
  | b

example : (LeanStructStillParses.mk 1).f = 1 :=
  rfl

-- `lgtm` is not reserved [ref:lgtm_dsl_keywords].
private def lgtm : Nat :=
  0

example : lgtm = 0 :=
  rfl

-- A field list ends with its indentation (`manyIndent`).
@[lgtm] private structure EndsAtIndent where
  x : int
  y : int

private def notAFieldOfEndsAtIndent : Nat :=
  1

example : EndsAtIndent.fields = [("x", .int), ("y", .int)] :=
  rfl

example : notAFieldOfEndsAtIndent = 1 :=
  rfl

-- An empty `where` does not swallow the next command.
@[lgtm] private structure NoFieldsAtAll where

@[lgtm] private inductive NoCtorsAtAll as"no-ctors-at-all" where

example : NoFieldsAtAll.fields = [] :=
  rfl

example : NoCtorsAtAll = { name := "no-ctors-at-all", constructors := [] } :=
  rfl

/-! ## `@[lgtm, public_api]`

Sets `isPublic` and nothing else.  Orthogonal to Lean `private`. -/

@[lgtm, public_api] def pubF(n : int) : int := n + 1

/-- Documented. -/
@[lgtm, public_api] private def pubPrivF as "pub-private-f"(n : int) : int := n

@[lgtm, public_api] structure PubSt where
  x : int

@[lgtm, public_api] private inductive PubInd as "pub-ind" where
  | A
  | B(int)

#guard pubF.isPublic
#guard pubF.name == "pubF"
#guard pubPrivF.isPublic && pubPrivF.name == "pub-private-f" && pubPrivF.docstring == "Documented."
#guard PubSt.isPublic
#guard PubInd.isPublic && PubInd.name == "pub-ind"
#guard !chkFine.isPublic
#guard !EndsAtIndent.isPublic
#guard !NoCtorsAtAll.isPublic

example : PubSt = { name := "PubSt", fields := [("x", .int)], isPublic := true } :=
  rfl

-- The scope entry carries the flag too.
run_cmd do
  let s ← getLgtmScope
  for n in ["pubF", "pub-private-f", "PubSt", "pub-ind"] do
    let ok := match (s.find? n).map LgtmEntry.decl with
      | some (.fn d) => d.isPublic
      | some (.st d) => d.isPublic
      | some (.ind d) => d.isPublic
      | none => false
    unless ok do throwError "{n} is not public in the scope"
  match (s.find? "chkFine").map LgtmEntry.decl with
  | some (.fn d) => if d.isPublic then throwError "chkFine is public in the scope"
  | _ => throwError "chkFine is missing from the scope"

-- A public declaration is called like any other.
#guard_msgs (error) in
@[lgtm] def callsPub(n : int) : int := pubF(n)

/-! ## `@[lgtm, private_api]`

`@[lgtm] def` with `isExported` set and `isPublic` not; without it the flag is `false`. -/

@[lgtm, private_api] def expF(n : int) : int := n + 1

/-- Documented. -/
@[lgtm, private_api] private def expPrivF as "exp-private-f"(n : int) : int := expF(n)

#guard expF.isExported && !expF.isPublic
#guard expF.name == "expF"
#guard expPrivF.isExported && expPrivF.name == "exp-private-f" && expPrivF.docstring == "Documented."
#guard !pubF.isExported
#guard !chkFine.isExported

example :
    expF =
      { docstring := ""
        name := "expF"
        parameters := [("n", .int)]
        body := .plus (.varRef "n") (.intLit 1)
        resultType := .int
        isExported := true } :=
  rfl

-- The scope entry carries the flag too.
run_cmd do
  let s ← getLgtmScope
  for n in ["expF", "exp-private-f"] do
    match (s.find? n).map LgtmEntry.decl with
    | some (.fn d) => unless d.isExported && !d.isPublic do throwError "{n} is not exported"
    | _ => throwError "{n} is missing from the scope"

/-! ### Inferred annotations [ref:lgtm_expected_types]

Each elaborates to the `Expression` the annotated form would. -/

-- From the contents alone.
example :
    [lgtm| [1, 2]] = Expression.listCons (.intLit 1) (.listCons (.intLit 2) (.listNil .int)) :=
  rfl

-- From a sibling: elements, branches, `::` operands, `==` operands.  Those needing a type go last.
example :
    [lgtm| [none, some(1)]] =
      Expression.listCons (.optionNone .int)
        (.listCons (.optionSome (.intLit 1)) (.listNil (.option .int))) :=
  rfl

example :
    [lgtm| [[], [1]]] =
      Expression.listCons (.listNil .int)
        (.listCons (.listCons (.intLit 1) (.listNil .int)) (.listNil (.list .int))) :=
  rfl

example :
    [lgtm| if b then (none) else (some(1))] =
      Expression.ite (.varRef "b") (.optionNone .int) (.optionSome (.intLit 1)) :=
  rfl

example : [lgtm| 1 :: []] = Expression.listCons (.intLit 1) (.listNil .int) :=
  rfl

example :
    [lgtm| none :: [some(1)]] =
      Expression.listCons (.optionNone .int)
        (.listCons (.optionSome (.intLit 1)) (.listNil (.option .int))) :=
  rfl

example :
    [lgtm| none == some(1)] = Expression.equals (.optionNone .int) (.optionSome (.intLit 1)) :=
  rfl

-- A trailing `: T` in a list literal annotates the last element when it can.
example :
    [lgtm| [none : int]] = Expression.listCons (.optionNone .int) (.listNil (.option .int)) :=
  rfl

example :
    [lgtm| [(none) : option int]] =
      Expression.listCons (.optionNone .int) (.listNil (.option .int)) :=
  rfl

-- From a builtin's scheme, as far as the other operands fix it.
example :
    [lgtm| List.foldl([1], [], fun (acc : list int) (x : int) => x :: acc)] =
      Expression.prim (.builtin .listFoldl) []
        [.listCons (.intLit 1) (.listNil .int), .listNil .int,
          .lam [("acc", .list .int), ("x", .int)] (.listCons (.varRef "x") (.varRef "acc"))] :=
  rfl

-- A tuple with a component needing a type waits for the operands that fix it.
example :
    [lgtm| List.foldl([1], tuple(0, []), fun (s : tuple(int, list int)) (x : int) => s)] =
      Expression.prim (.builtin .listFoldl) []
        [.listCons (.intLit 1) (.listNil .int), .tupleNew [.intLit 0, .listNil .int],
          .lam [("s", .tuple [.int, .list .int]), ("x", .int)] (.varRef "s")] :=
  rfl

-- `unreachable` from its sibling branch.
example :
    [lgtm| if b then (1) else (unreachable "why")] =
      Expression.ite (.varRef "b") (.intLit 1) (.unreachable .int "why") :=
  rfl

/-- error: the type of `unreachable` cannot be inferred here; write `unreachable "..." : T` -/
#guard_msgs (error) in
#check [lgtm| unreachable "why"]

-- A sibling typed only through a binder of unknown type gives nothing to go on.
/-- error: the type of `unreachable` cannot be inferred here; write `unreachable "..." : T` -/
#guard_msgs (error) in
#check [lgtm| match x with | none => unreachable "a" | some(i) => i]

-- From the declared result type, through branches, constructors and lambda bodies.
@[lgtm] def inferNone : option int := none

@[lgtm] def inferOk : except string int := ok(1)

@[lgtm] def inferError : except string int := error("no")

@[lgtm] def inferBranches (o : option int) : except string (list int) :=
  match o with
  | none => error("none")
  | some(v) => ok([v])

@[lgtm] def inferMap (xs : list int) : list (option int) := List.map(xs, fun (x : int) => none)

example : inferNone.body = .optionNone .int :=
  rfl

example : inferOk.body = .exceptOk .string (.intLit 1) :=
  rfl

example : inferError.body = .exceptError .int (.stringLit "no") :=
  rfl

example :
    inferBranches.body =
      .optionMatch (.varRef "o") (.exceptError (.list .int) (.stringLit "none")) "v"
        (.exceptOk .string (.listCons (.varRef "v") (.listNil .int))) :=
  rfl

example :
    inferMap.body =
      .prim (.builtin .listMap) []
        [.varRef "xs", .lam [("x", .int)] (.optionNone .int)] :=
  rfl

-- From parameter, field and constructor argument types.
@[lgtm] structure InferBag where
  first : option int
  rest : list string

@[lgtm] inductive InferBox where
  | Full(option string)

@[lgtm] def inferArg (g : (option int) -> int) : int := g(none)

@[lgtm] def inferFields : struct InferBag := new InferBag { first = none, rest = [] }

@[lgtm] def inferUpdate (b : struct InferBag) : struct InferBag := { b with rest := [] }

@[lgtm] def inferCtor : inductive InferBox := new InferBox.Full(none)

example : inferArg.body = .app (.varRef "g") [.optionNone .int] :=
  rfl

example :
    inferFields.body =
      .structNew "InferBag" [("first", .optionNone .int), ("rest", .listNil .string)] :=
  rfl

example : inferUpdate.body = .structUpdate (.varRef "b") [("rest", .listNil .string)] :=
  rfl

example : inferCtor.body = .indNew "InferBox" "Full" [.optionNone .string] :=
  rfl

-- Nothing fixes the type.
/-- error: the type of `none` cannot be inferred here; write `none : T` -/
#guard_msgs (error) in
@[lgtm] def inferLet as"infer-let" : bool := let x := none; true

/--
error: the type of the empty list cannot be inferred here; write `[: T]`
---
error: the type of the empty list cannot be inferred here; write `[: T]`
-/
#guard_msgs (error) in
@[lgtm] def inferEq as"infer-eq" : bool := [] == []

/-- error: the type of `ok(...)` cannot be inferred here; write `ok(e) : E` -/
#guard_msgs (error) in
#check [lgtm| ok(1)]

/-- error: the element type of this list cannot be inferred; write `[e, ... : T]` -/
#guard_msgs (error) in
#check [lgtm| [x]]

-- The expected type has the wrong shape.
/-- error: `none` cannot have type int, which is what is expected here -/
#guard_msgs (error) in
@[lgtm] def inferWrong as"infer-wrong" : int := none
