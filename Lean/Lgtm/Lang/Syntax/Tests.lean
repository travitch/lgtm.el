module

import Lgtm.Lang.Syntax
meta import Lgtm.Lang.Syntax

/-! # Tests for the surface syntax

Each form against the `Ty`/`Expression` it elaborates to, precedence, the declarations the commands
build, and the errors they report. -/

-- Types.
example : [lgtm_ty| int] = Ty.int :=
  rfl

example : [lgtm_ty| bool] = Ty.bool :=
  rfl

example : [lgtm_ty| list bool] = Ty.list .bool :=
  rfl

example : [lgtm_ty| (bool, int) -> bool] = Ty.fn [.bool, .int] .bool :=
  rfl

example : [lgtm_ty| list string] = Ty.list .string :=
  rfl

example : [lgtm_ty| opaque] = Ty.opaque :=
  rfl

example : [lgtm_ty| option opaque] = Ty.option .opaque :=
  rfl

example : [lgtm_ty| list list int] = Ty.list (.list .int) :=
  rfl

example : [lgtm_ty| (int, string) -> int] = Ty.fn [.int, .string] .int :=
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

example : [lgtm| false] = Expression.boolLit false :=
  rfl

-- Keywords inside the DSL, ordinary identifiers outside [ref:lgtm_dsl_keywords].
example : [lgtm| var"true"] = Expression.varRef "true" :=
  rfl

example : (true : Bool) = Bool.true :=
  rfl

-- `bool` literals as operands.
example :
    [lgtm| [true, false : bool]] =
      Expression.lcons (.boolLit true) (.lcons (.boolLit false) (.lnil .bool)) :=
  rfl

example : [lgtm| f(true, 1)] = Expression.app (.varRef "f") [.boolLit true, .intLit 1] :=
  rfl

example : [lgtm| true :: bs] = Expression.lcons (.boolLit true) (.varRef "bs") :=
  rfl

example : [lgtm| let b := true; b] = Expression.let_ "b" (.boolLit true) (.varRef "b") :=
  rfl

example : [lgtm| fun(b : bool) => true] = Expression.lam [("b", .bool)] (.boolLit true) :=
  rfl

-- Arithmetic is left-associative.
example : [lgtm| x + 1] = Expression.plus (.varRef "x") (.intLit 1) :=
  rfl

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

example :
    [lgtm| Comparable.min(1, f(2))] =
      Expression.prim (.builtin .intMin) [] [.intLit 1, .app (.varRef "f") [.intLit 2]] :=
  rfl

example :
    [lgtm| Comparable.max(List.length(xs), 0)] =
      Expression.prim (.builtin .intMax) []
          [.prim (.builtin .listLength) [] [.varRef "xs"], .intLit 0] :=
  rfl

example :
    [lgtm| Comparable.min(x, Comparable.max(y, z))] =
      Expression.prim (.builtin .intMin) []
          [.varRef "x", .prim (.builtin .intMax) [] [(.varRef "y"), (.varRef "z")]] :=
  rfl

-- They bind like a call.
example :
    [lgtm| Comparable.min(x, y) + 1] =
      Expression.plus (.prim (.builtin .intMin) [] [.varRef "x", .varRef "y"]) (.intLit 1) :=
  rfl

example :
    [lgtm| Comparable.max(x + 1, y)] =
      Expression.prim (.builtin .intMax) [] [.plus (.varRef "x") (.intLit 1), .varRef "y"] :=
  rfl

example :
    [lgtm| Comparable.min(x, y) <= Comparable.max(x, y)] =
      Expression.le (.prim (.builtin .intMin) []
          [.varRef "x", .varRef "y"]) (.prim (.builtin .intMax) [] [.varRef "x", .varRef "y"]) :=
  rfl

-- `min` and `max` are ordinary variable names.
example : [lgtm| var"min"] = Expression.varRef "min" :=
  rfl

example : [lgtm| var"max"] = Expression.varRef "max" :=
  rfl

example : [lgtm| min] = Expression.varRef "min" :=
  rfl

example : [lgtm| max + 1] = Expression.plus (.varRef "max") (.intLit 1) :=
  rfl

-- Uncalled, the name is a field read; `var` calls a declaration of that name.
example : [lgtm| Comparable.min] = Expression.structGet (.varRef "Comparable") "min" :=
  rfl

example : [lgtm| var"Comparable.min"(a, b)] =
    Expression.app (.varRef "Comparable.min") [.varRef "a", .varRef "b"] :=
  rfl

-- Builtin arity is checked by the elaborator.
/-- error: 'Comparable.min' takes 2 argument(s), but 1 are given here -/
#guard_msgs (error) in
@[lgtm] def chkMinArity(x : int) : int :=
  Comparable.min(x)

/-- error: 'Comparable.max' takes 2 argument(s), but 3 are given here -/
#guard_msgs (error) in
@[lgtm] def chkMaxArity(x : int) : int :=
  Comparable.max(x, x, x)

/-- `x` held between `lo` and `hi`: the shortest declaration the two operations both appear in. -/
@[lgtm] def clampTo as"clamp-to"(x : int)(lo : int)(hi : int) : int :=
  Comparable.min(Comparable.max(x, lo), hi)

#guard (clampTo.check {} []).isOk

#guard !(({ clampTo with resultType := [lgtm_ty| string] } : FuncDecl).check {} []).isOk

-- `::` binds looser than `+`.
example : [lgtm| x :: xs] = Expression.lcons (.varRef "x") (.varRef "xs") :=
  rfl

example : [lgtm| x + 1 :: xs] = Expression.lcons (.plus (.varRef "x") (.intLit 1)) (.varRef "xs") :=
  rfl

-- `==` binds looser than both.
example : [lgtm| x == y] = Expression.equals (.varRef "x") (.varRef "y") :=
  rfl

example : [lgtm| x + 1 == y] = Expression.equals (.plus (.varRef "x") (.intLit 1)) (.varRef "y") :=
  rfl

example :
    [lgtm| x :: xs == ys] =
      Expression.equals (.lcons (.varRef "x") (.varRef "xs")) (.varRef "ys") :=
  rfl

example :
    [lgtm| List.reverse(xs) == ys] = Expression.equals (.prim (.builtin .listReverse) []
        [.varRef "xs"]) (.varRef "ys") :=
  rfl

example :
    [lgtm| f(1) == g(2)] =
      Expression.equals (.app (.varRef "f") [.intLit 1]) (.app (.varRef "g") [.intLit 2]) :=
  rfl

example :
    [lgtm| p.x == q.x] =
      Expression.equals (.structGet (.varRef "p") "x") (.structGet (.varRef "q") "x") :=
  rfl

-- `==` is non-associative; comparisons are `bool` operands.
example :
    [lgtm| (x == y) == b] = Expression.equals (.equals (.varRef "x") (.varRef "y")) (.varRef "b") :=
  rfl

example :
    [lgtm| if x == y then (1) else (2)] =
      Expression.ite (.equals (.varRef "x") (.varRef "y")) (.intLit 1) (.intLit 2) :=
  rfl

example :
    [lgtm| let e := x == y; e] =
      Expression.let_ "e" (.equals (.varRef "x") (.varRef "y")) (.varRef "e") :=
  rfl

example :
    [lgtm| fun(q : int) => q == n] =
      Expression.lam [("q", .int)] (.equals (.varRef "q") (.varRef "n")) :=
  rfl

example : [lgtm| f(x == y)] = Expression.app (.varRef "f") [.equals (.varRef "x") (.varRef "y")] :=
  rfl

example :
    [lgtm| [x == y, true : bool]] =
      Expression.lcons (.equals (.varRef "x") (.varRef "y"))
        (.lcons (.boolLit true) (.lnil .bool)) :=
  rfl

-- `<` and `<=` are at `==`'s level.
example : [lgtm| x < y] = Expression.lt (.varRef "x") (.varRef "y") :=
  rfl

example : [lgtm| x <= y] = Expression.le (.varRef "x") (.varRef "y") :=
  rfl

example : [lgtm| x + 1 < y] = Expression.lt (.plus (.varRef "x") (.intLit 1)) (.varRef "y") :=
  rfl

example : [lgtm| x < y + 1] = Expression.lt (.varRef "x") (.plus (.varRef "y") (.intLit 1)) :=
  rfl

example : [lgtm| List.length(xs) <= 0] = Expression.le (.prim (.builtin .listLength) []
    [.varRef "xs"]) (.intLit 0) :=
  rfl

example :
    [lgtm| f(1) <= g(2)] =
      Expression.le (.app (.varRef "f") [.intLit 1]) (.app (.varRef "g") [.intLit 2]) :=
  rfl

example :
    [lgtm| p.x < q.x] =
      Expression.lt (.structGet (.varRef "p") "x") (.structGet (.varRef "q") "x") :=
  rfl

example :
    [lgtm| x :: xs <= ys] = Expression.le (.lcons (.varRef "x") (.varRef "xs")) (.varRef "ys") :=
  rfl

-- `<=` is one token.
example : [lgtm| x <= y] ≠ Expression.lt (.varRef "x") (.varRef "y") := by simp

-- Comparisons are non-associative; nesting needs parentheses.
example :
    [lgtm| (x < y) == b] = Expression.equals (.lt (.varRef "x") (.varRef "y")) (.varRef "b") :=
  rfl

example :
    [lgtm| (x < y) == (x <= y)] =
      Expression.equals (.lt (.varRef "x") (.varRef "y")) (.le (.varRef "x") (.varRef "y")) :=
  rfl

example :
    [lgtm| if x <= y then (1) else (2)] =
      Expression.ite (.le (.varRef "x") (.varRef "y")) (.intLit 1) (.intLit 2) :=
  rfl

example :
    [lgtm| let b := x < y; b] =
      Expression.let_ "b" (.lt (.varRef "x") (.varRef "y")) (.varRef "b") :=
  rfl

example :
    [lgtm| fun(q : int) => q <= n] =
      Expression.lam [("q", .int)] (.le (.varRef "q") (.varRef "n")) :=
  rfl

example : [lgtm| f(x < y)] = Expression.app (.varRef "f") [.lt (.varRef "x") (.varRef "y")] :=
  rfl

-- `&&` and `||` bind looser than `==`, and `||` looser than `&&`.
example : [lgtm| b && c] = Expression.boolAnd (.varRef "b") (.varRef "c") :=
  rfl

example : [lgtm| b || c] = Expression.boolOr (.varRef "b") (.varRef "c") :=
  rfl

example :
    [lgtm| x == y && b] = Expression.boolAnd (.equals (.varRef "x") (.varRef "y")) (.varRef "b") :=
  rfl

example :
    [lgtm| b && x == y] = Expression.boolAnd (.varRef "b") (.equals (.varRef "x") (.varRef "y")) :=
  rfl

example :
    [lgtm| List.length(xs) == 0 || b] =
      Expression.boolOr (.equals (.prim (.builtin .listLength) []
          [.varRef "xs"]) (.intLit 0)) (.varRef "b") :=
  rfl

example :
    [lgtm| x <= y && y <= z] =
      Expression.boolAnd (.le (.varRef "x") (.varRef "y")) (.le (.varRef "y") (.varRef "z")) :=
  rfl

example :
    [lgtm| x < y || x == y] =
      Expression.boolOr (.lt (.varRef "x") (.varRef "y")) (.equals (.varRef "x") (.varRef "y")) :=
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

example :
    [lgtm| a && (b && c)] =
      Expression.boolAnd (.varRef "a") (.boolAnd (.varRef "b") (.varRef "c")) :=
  rfl

-- As operands.
example :
    [lgtm| if b && c then (1) else (2)] =
      Expression.ite (.boolAnd (.varRef "b") (.varRef "c")) (.intLit 1) (.intLit 2) :=
  rfl

example : [lgtm| f(b || c)] = Expression.app (.varRef "f") [.boolOr (.varRef "b") (.varRef "c")] :=
  rfl

example :
    [lgtm| fun(b : bool) => b && true] =
      Expression.lam [("b", .bool)] (.boolAnd (.varRef "b") (.boolLit true)) :=
  rfl

example :
    [lgtm| let e := b || c; e] =
      Expression.let_ "e" (.boolOr (.varRef "b") (.varRef "c")) (.varRef "e") :=
  rfl

example :
    [lgtm| [b && c, true : bool]] =
      Expression.lcons (.boolAnd (.varRef "b") (.varRef "c"))
        (.lcons (.boolLit true) (.lnil .bool)) :=
  rfl

-- `not` binds like application.
example : [lgtm| not b] = Expression.boolNot (.varRef "b") :=
  rfl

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

example : [lgtm| not p.flag] = Expression.boolNot (.structGet (.varRef "p") "flag") :=
  rfl

example : [lgtm| not not b] = Expression.boolNot (.boolNot (.varRef "b")) :=
  rfl

-- As an operand.
example :
    [lgtm| if not b then (1) else (2)] =
      Expression.ite (.boolNot (.varRef "b")) (.intLit 1) (.intLit 2) :=
  rfl

example :
    [lgtm| List.filter(bs, fun(b : bool) => not b)] =
      Expression.prim (.builtin .listFilter) []
          [.varRef "bs", .lam [("b", .bool)] (.boolNot (.varRef "b"))] :=
  rfl

-- `var` escapes the keyword.
example : [lgtm| var "not"] = Expression.varRef "not" :=
  rfl

-- List literals.
example : [lgtm| [ : int]] = Expression.lnil .int :=
  rfl

example : [lgtm| [1 : int]] = Expression.lcons (.intLit 1) (.lnil .int) :=
  rfl

example :
    [lgtm| ["!", s : string]] =
      Expression.lcons (.stringLit "!") (.lcons (.varRef "s") (.lnil .string)) :=
  rfl

-- `[]`/`::` alternatives make a `listMatch`.
example :
    [lgtm| match xs with | [] => 0 | hd :: tl => hd] =
      Expression.listMatch (.varRef "xs") (.intLit 0) "hd" "tl" (.varRef "hd") :=
  rfl

example :
    [lgtm| match xs with | [] => 0 | hd :: tl => List.length(tl)] =
      Expression.listMatch (.varRef "xs") (.intLit 0) "hd" "tl" (.prim (.builtin .listLength) []
          [.varRef "tl"]) :=
  rfl

example :
    [lgtm| match f(1) with | [] => "" | s :: rest => s] =
      Expression.listMatch (.app (.varRef "f") [.intLit 1]) (.stringLit "") "s" "rest"
        (.varRef "s") :=
  rfl

example :
    [lgtm| match x :: xs with | [] => 0 | hd :: tl => hd] =
      Expression.listMatch (.lcons (.varRef "x") (.varRef "xs")) (.intLit 0) "hd" "tl"
        (.varRef "hd") :=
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

example :
    [lgtm| match List.reverse(xs) with | [] => 0 | hd :: tl => hd] =
      Expression.listMatch (.prim (.builtin .listReverse) []
          [.varRef "xs"]) (.intLit 0) "hd" "tl" (.varRef "hd") :=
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

#guard
  !(({ headOr with body := [lgtm| match xs with | [] => d | hd :: tl => tl] } : FuncDecl).check {}
        []).isOk

#guard
  (({ headOr with
            body := [lgtm| match xs with | [] => xs | hd :: tl => tl]
            resultType := [lgtm_ty| list int] } :
          FuncDecl).check
      {} []).isOk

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

/-- error: a match on a list has two alternatives: `| [] => ... | hd :: tl => ...` -/
#guard_msgs (error) in
#check [lgtm| match xs with | hd :: tl => hd]

/-- error: a match on a list has two alternatives: `| [] => ... | hd :: tl => ...` -/
#guard_msgs (error) in
#check [lgtm| match xs with | [] => 0 | [] => 1]

-- Bound names are scoped to their alternative.
/-- error: no variable named 'hd' is in scope -/
#guard_msgs (error) in
@[lgtm] def headOfEmpty as"head-of-empty"(xs : list int) : int :=
  match xs with | [] => hd | hd :: tl => hd

-- Builtin calls elaborate to `prim` [ref:lgtm_builtin_call_names].
example : [lgtm| List.reverse(xs)] = Expression.prim (.builtin .listReverse) [] [.varRef "xs"] :=
  rfl

example : [lgtm| List.reverse(x :: xs)] = Expression.prim (.builtin .listReverse) []
    [.lcons (.varRef "x") (.varRef "xs")] :=
  rfl

example : [lgtm| List.reverse(List.reverse(xs))] = Expression.prim (.builtin .listReverse) []
    [.prim (.builtin .listReverse) [] [.varRef "xs"]] :=
  rfl

example : [lgtm| List.length(xs)] = Expression.prim (.builtin .listLength) [] [.varRef "xs"] :=
  rfl

example : [lgtm| List.length(x :: xs)] = Expression.prim (.builtin .listLength) []
    [.lcons (.varRef "x") (.varRef "xs")] :=
  rfl

example :
    [lgtm| List.length([1, 2 : int])] =
      Expression.prim (.builtin .listLength) []
          [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int))] :=
  rfl

example : [lgtm| List.length(List.reverse(xs))] = Expression.prim (.builtin .listLength) []
    [.prim (.builtin .listReverse) [] [.varRef "xs"]] :=
  rfl

example : [lgtm| List.length(xs) + 1] = Expression.plus (.prim (.builtin .listLength) []
    [.varRef "xs"]) (.intLit 1) :=
  rfl

example :
    [lgtm| List.length(xs) == List.length(ys)] =
      Expression.equals (.prim (.builtin .listLength) []
          [.varRef "xs"]) (.prim (.builtin .listLength) [] [.varRef "ys"]) :=
  rfl

example : [lgtm| String.length(s)] = Expression.prim (.builtin .stringLength) [] [.varRef "s"] :=
  rfl

example : [lgtm| String.length("hi")] = Expression.prim (.builtin .stringLength) []
    [.stringLit "hi"] :=
  rfl

example : [lgtm| String.length(s) + 1] = Expression.plus (.prim (.builtin .stringLength) []
    [.varRef "s"]) (.intLit 1) :=
  rfl

example : [lgtm| FilePath.fileName(s)] = Expression.prim (.builtin .filePathFileName) []
    [.varRef "s"] :=
  rfl

example :
    [lgtm| FilePath.fileName("a/b")] = Expression.prim (.builtin .filePathFileName) []
        [.stringLit "a/b"] :=
  rfl

-- `length` is an ordinary name.
example : [lgtm| var"length"] = Expression.varRef "length" :=
  rfl

-- Application is uncurried.
example : [lgtm| f(x)] = Expression.app (.varRef "f") [.varRef "x"] :=
  rfl

example : [lgtm| f(1, "a")] = Expression.app (.varRef "f") [.intLit 1, .stringLit "a"] :=
  rfl

example : [lgtm| f()] = Expression.app (.varRef "f") [] :=
  rfl

example : [lgtm| f(1)(2)] = Expression.app (.app (.varRef "f") [.intLit 1]) [.intLit 2] :=
  rfl

example : [lgtm| fun(x : int) => x] = Expression.lam [("x", .int)] (.varRef "x") :=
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

example : [lgtm| let x := 1; x] = Expression.let_ "x" (.intLit 1) (.varRef "x") :=
  rfl

example :
    [lgtm| let x := y + 1; x + x] =
      Expression.let_ "x" (.plus (.varRef "y") (.intLit 1)) (.plus (.varRef "x") (.varRef "x")) :=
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
    [lgtm| let xs := List.reverse(ys); x :: xs] =
      Expression.let_ "xs" (.prim (.builtin .listReverse) []
          [.varRef "ys"]) (.lcons (.varRef "x") (.varRef "xs")) :=
  rfl

example :
    [lgtm| (let x := 1; x) + 2] =
      Expression.plus (.let_ "x" (.intLit 1) (.varRef "x")) (.intLit 2) :=
  rfl

example : [lgtm| if b then (1) else (2)] = Expression.ite (.varRef "b") (.intLit 1) (.intLit 2) :=
  rfl

example :
    [lgtm| if true then (1) else (2)] = Expression.ite (.boolLit true) (.intLit 1) (.intLit 2) :=
  rfl

example :
    [lgtm| if b then (true) else (false)] =
      Expression.ite (.varRef "b") (.boolLit true) (.boolLit false) :=
  rfl

example :
    [lgtm| if f(x) then (x + 1) else (x - 1)] =
      Expression.ite (.app (.varRef "f") [.varRef "x"]) (.plus (.varRef "x") (.intLit 1))
        (.minus (.varRef "x") (.intLit 1)) :=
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
    [lgtm| f(if b then (1) else (2))] =
      Expression.app (.varRef "f") [.ite (.varRef "b") (.intLit 1) (.intLit 2)] :=
  rfl

example :
    [lgtm| if b then (if c then (1) else (2)) else (3)] =
      Expression.ite (.varRef "b") (.ite (.varRef "c") (.intLit 1) (.intLit 2)) (.intLit 3) :=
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

@[lgtm] def applyTo as"apply-to"(g : (int) -> int)(x : int) : int := g(x)

#guard (applyTo.check {} []).isOk

/-- Build a function that adds `n` to its argument. -/
@[lgtm] def adder(n : int) : (int) -> int := fun(m : int) => n + m

#guard (adder.check {} []).isOk

/-- Reverse `xs` with `x` on the front. -/
@[lgtm] def revCons as"rev-cons"(x : int)(xs : list int) : list int := List.reverse(x :: xs)

#guard (revCons.check {} []).isOk

/-- Every element of `xs` plus one. -/
@[lgtm] def bumpAll as "bump-all" (xs : list int) : list int :=
  List.map(xs, fun (x : int) => x + 1)

#guard (bumpAll.check {} []).isOk

example :
    bumpAll.body = Expression.prim (.builtin .listMap) [] [.varRef "xs", .lam [("x", .int)]
      (.plus (.varRef "x") (.intLit 1))] :=
  rfl

-- The result element type is the function's return type.
#guard (({ bumpAll with
  body := [lgtm| List.map(xs, fun (x : int) => "a")]
  resultType := [lgtm_ty| list string] } : FuncDecl).check {} []).isOk

#guard
  !(({ bumpAll with body := [lgtm| List.map(xs, fun (x : int) => "a")] } : FuncDecl).check {} []).isOk

-- The function must take exactly one parameter, of the element type.
#guard
  !(({ bumpAll with body := [lgtm| List.map(xs, fun (x : string) => 1)] } : FuncDecl).check {} []).isOk

#guard !(({ bumpAll with body := [lgtm| List.map(xs, fun (x : int) (y : int) => 1)] }
  : FuncDecl).check {} []).isOk

-- Operand type errors come from the type checker, via the builtin's scheme.
/-- error: operand 1 of `List.map` has type int where list 'a was expected -/
#guard_msgs (error) in
@[lgtm] def chkMapInt(n : int) : list int :=
  List.map(n, fun (x : int) => x)

/-- error: operand 1 of `Map.map` has type list int where hashmap 'a 'b was expected -/
#guard_msgs (error) in
@[lgtm] def chkHashmapMapList(xs : list int) : list int :=
  Map.map(xs, fun (x : int) => x)

-- Builtin arity is checked by the elaborator.
/-- error: 'List.map' takes 2 argument(s), but 1 are given here -/
#guard_msgs (error) in
@[lgtm] def chkMapArity(xs : list int) : list int :=
  List.map(xs)

/-- error: 'List.length' takes 1 argument(s), but 2 are given here -/
#guard_msgs (error) in
@[lgtm] def chkLengthArity(xs : list int) : int :=
  List.length(xs, xs)

/-- error: 'String.length' takes 1 argument(s), but 2 are given here -/
#guard_msgs (error) in
@[lgtm] def chkStringLengthArity(s : string) : int :=
  String.length(s, s)

/-- error: 'FilePath.fileName' takes 1 argument(s), but 2 are given here -/
#guard_msgs (error) in
@[lgtm] def chkFileNameArity(s : string) : option string :=
  FilePath.fileName(s, s)

/-- Whether `xs` is empty or is `ys`. -/
@[lgtm] def emptyOrEqual as"empty-or-equal"(xs : list int)(ys : list int) : bool :=
  List.length(xs) == 0 || xs == ys

#guard (emptyOrEqual.check {} []).isOk

#guard
  (({ emptyOrEqual with body := [lgtm| List.length(xs) == 0 && xs == ys] } : FuncDecl).check {} []).isOk

-- No truthiness: operands must be `bool`.
#guard !(({ emptyOrEqual with body := [lgtm| List.length(xs) || xs == ys] } : FuncDecl).check {} []).isOk

#guard !(({ emptyOrEqual with body := [lgtm| xs == ys && List.length(xs)] } : FuncDecl).check {} []).isOk

#guard !(({ emptyOrEqual with resultType := [lgtm_ty| int] } : FuncDecl).check {} []).isOk

/-- Twice one more than `n`. -/
@[lgtm] def letDouble as"let-double"(n : int) : int := let m := n + 1; m + m

#guard (letDouble.check {} []).isOk

/-- `x` when `b`, and `y` otherwise. -/
@[lgtm] def pick(b : bool)(x : int)(y : int) : int := if b then (x) else (y)

#guard (pick.check {} []).isOk

@[lgtm] def firstOf as"first-of"(b : bool)(bs : list bool) : list bool := b :: bs

#guard (firstOf.check {} []).isOk

@[lgtm] def yes : bool := true

#guard (yes.check {} []).isOk

#guard !(({ yes with body := [lgtm| 1] } : FuncDecl).check {} []).isOk

#guard !(({ yes with resultType := [lgtm_ty| int] } : FuncDecl).check {} []).isOk

@[lgtm] def flags : list bool := [true, false, true : bool]

#guard (flags.check {} []).isOk

@[lgtm] def pickFirst as"pick-first"(x : int)(y : int) : int := if true then (x) else (y)

#guard (pickFirst.check {} []).isOk

#guard !(({ pickFirst with body := [lgtm| if 1 then (x) else (y)] } : FuncDecl).check {} []).isOk

/-- Whether `x` and `y` are equal. -/
@[lgtm] def same(x : int)(y : int) : bool := x == y

#guard (same.check {} []).isOk

-- Operands share a type; functions (and lists of them) are not comparable [ref:comparable_types].
#guard !(({ same with body := [lgtm| x == "a"] } : FuncDecl).check {} []).isOk

#guard !(({ same with resultType := [lgtm_ty| int] } : FuncDecl).check {} []).isOk

private def fnTy : Ty :=
  [lgtm_ty| (int) -> int]

private def sameFns : FuncDecl :=
  { same with
    parameters := [("g", fnTy), ("h", fnTy)], body := [lgtm| g == h] }

private def sameFnLists : FuncDecl :=
  { sameFns with parameters := [("g", .list fnTy), ("h", .list fnTy)] }

#guard !(sameFns.check {} []).isOk

#guard !(sameFnLists.check {} []).isOk

-- Other types are comparable.
#guard
  (({ same with parameters := [("x", [lgtm_ty| list string]), ("y", [lgtm_ty| list string])] } :
          FuncDecl).check
      {} []).isOk

#guard
  (({ same with parameters := [("x", [lgtm_ty| bool]), ("y", [lgtm_ty| bool])] } : FuncDecl).check
      {} []).isOk

#guard (({ pick with body := [lgtm| if x == y then (x) else (y)] } : FuncDecl).check {} []).isOk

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

example : succ.docstring = "One more than `x`." :=
  rfl

#guard (succ.check {} []).isOk

-- Fragments may be ill typed; `check` rejects them.
#guard !(({ three with body := [lgtm| 1 + "a"] } : FuncDecl).check {} []).isOk

#guard !(({ revCons with body := [lgtm| List.reverse(x)] } : FuncDecl).check {} []).isOk

#guard !(({ pick with body := [lgtm| if x then (x) else (y)] } : FuncDecl).check {} []).isOk

#guard !(({ pick with body := [lgtm| if b then (x) else ("a")] } : FuncDecl).check {} []).isOk

/-! ### Structs -/

example : [lgtm_ty| struct Point] = Ty.struct "Point" :=
  rfl

example : [lgtm_ty| struct"my-struct"] = Ty.struct "my-struct" :=
  rfl

example : [lgtm_ty| list struct Point] = Ty.list (.struct "Point") :=
  rfl

example : [lgtm_ty| (struct Point) -> struct Point] = Ty.fn [.struct "Point"] (.struct "Point") :=
  rfl

example :
    [lgtm| new Point{x = 1, y = 2}] =
      Expression.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)] :=
  rfl

example : [lgtm| new"my-struct"{f = n}] = Expression.structNew "my-struct" [("f", .varRef "n")] :=
  rfl

example : [lgtm| new Point{}] = Expression.structNew "Point" [] :=
  rfl

example :
    [lgtm| new Point{x = f(1) + 1, y = [2 : int]}] =
      Expression.structNew "Point"
        [("x", .plus (.app (.varRef "f") [.intLit 1]) (.intLit 1)),
          ("y", .lcons (.intLit 2) (.lnil .int))] :=
  rfl

-- Field reads: dotted identifier [ref:lgtm_dotted_ident] or postfix `.`.
example : [lgtm| p.x] = Expression.structGet (.varRef "p") "x" :=
  rfl

example : [lgtm| p.origin.x] = Expression.structGet (.structGet (.varRef "p") "origin") "x" :=
  rfl

example : [lgtm| f(1).x] = Expression.structGet (.app (.varRef "f") [.intLit 1]) "x" :=
  rfl

example :
    [lgtm| f(1).origin.x] =
      Expression.structGet (.structGet (.app (.varRef "f") [.intLit 1]) "origin") "x" :=
  rfl

example :
    [lgtm| (new Point{x = 1, y = 2}).x] =
      Expression.structGet (.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)]) "x" :=
  rfl

example : [lgtm| (var"my-struct").x] = Expression.structGet (.varRef "my-struct") "x" :=
  rfl

example : [lgtm| p.x + 1] = Expression.plus (.structGet (.varRef "p") "x") (.intLit 1) :=
  rfl

example : [lgtm| p :: ps] = Expression.lcons (.varRef "p") (.varRef "ps") :=
  rfl

example :
    [lgtm| g(p.x, p.y)] =
      Expression.app (.varRef "g") [.structGet (.varRef "p") "x", .structGet (.varRef "p") "y"] :=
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

example :
    [lgtm| {p with x := p.x + 1}] =
      Expression.structUpdate (.varRef "p")
        [("x", .plus (.structGet (.varRef "p") "x") (.intLit 1))] :=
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

example : Renamed.fields = [("f", .list .int)] :=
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

@[lgtm] def shift(p : struct Point)(d : int) : struct Point := {p with x := p.x + d}

#guard (shift.check { ss := Structs.ofDecls [Point] } []).isOk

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

example : [lgtm_ty| list inductive Color] = Ty.list (.ind "Color") :=
  rfl

example : [lgtm_ty| (inductive Color) -> struct Point] = Ty.fn [.ind "Color"] (.struct "Point") :=
  rfl

example : [lgtm| new Color.Red()] = Expression.indNew "Color" "Red" [] :=
  rfl

example :
    [lgtm| new Color.Rgb(1, 2, 3)] =
      Expression.indNew "Color" "Rgb" [.intLit 1, .intLit 2, .intLit 3] :=
  rfl

example :
    [lgtm| new Shape.Rect(w + 1, f(2))] =
      Expression.indNew "Shape" "Rect"
        [.plus (.varRef "w") (.intLit 1), .app (.varRef "f") [.intLit 2]] :=
  rfl

example : [lgtm| new"my-type""my-ctor"(n)] = Expression.indNew "my-type" "my-ctor" [.varRef "n"] :=
  rfl

example :
    [lgtm| new Color.Red() :: cs] = Expression.lcons (.indNew "Color" "Red" []) (.varRef "cs") :=
  rfl

example :
    [lgtm| new Tree.Node(new Tree.Leaf(), new Tree.Leaf())] =
      Expression.indNew "Tree" "Node" [.indNew "Tree" "Leaf" [], .indNew "Tree" "Leaf" []] :=
  rfl

example :
    [lgtm| match c with | Red => 0 | Rgb(r, g, b) => r] =
      Expression.indMatch (.varRef "c")
        [("Red", [], .intLit 0), ("Rgb", ["r", "g", "b"], .varRef "r")] :=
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

#guard !(perimeter.check {} []).isOk

/-- `Rect` with both sides `n`. -/
@[lgtm] def square(n : int) : inductive Shape := new Shape.Rect(n, n)

#guard (square.check { is := Inductives.ofDecls [Shape] } []).isOk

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

example : [lgtm_ty| option option int] = Ty.option (.option .int) :=
  rfl

example : [lgtm_ty| option list int] = Ty.option (.list .int) :=
  rfl

example : [lgtm_ty| list option int] = Ty.list (.option .int) :=
  rfl

example : [lgtm_ty| option struct Point] = Ty.option (.struct "Point") :=
  rfl

example : [lgtm_ty| option((int) -> int)] = Ty.option (.fn [.int] .int) :=
  rfl

example : [lgtm_ty| (option int) -> option string] = Ty.fn [.option .int] (.option .string) :=
  rfl

-- [ref:lgtm_type_annotations]
example : [lgtm| some(1)] = Expression.optionSome (.intLit 1) :=
  rfl

example : [lgtm| some(x + 1)] = Expression.optionSome (.plus (.varRef "x") (.intLit 1)) :=
  rfl

example : [lgtm| some(some(1))] = Expression.optionSome (.optionSome (.intLit 1)) :=
  rfl

example : [lgtm| none : int] = Expression.optionNone .int :=
  rfl

example : [lgtm| none : list string] = Expression.optionNone (.list .string) :=
  rfl

example : [lgtm| none : option int] = Expression.optionNone (.option .int) :=
  rfl

example : [lgtm| none : ((int) -> int)] = Expression.optionNone (.fn [.int] .int) :=
  rfl

example : [lgtm| some(none : int)] = Expression.optionSome (.optionNone .int) :=
  rfl

-- [tag:lgtm_parenthesized_ascription] DSL code writes `(none : T)` so the text looks like a Lean
-- ascription; it is just the `(e)` form.
example : [lgtm| (none : int)] = Expression.optionNone .int :=
  rfl

example : [lgtm| (none : list (struct Point))] = Expression.optionNone (.list (.struct "Point")) :=
  rfl

-- [ref:lgtm_dsl_keywords]
example : [lgtm| var"some"] = Expression.varRef "some" :=
  rfl

example : [lgtm| var"none"] = Expression.varRef "none" :=
  rfl

example : (some 1 : Option Nat) = Option.some 1 :=
  rfl

example : (none : Option Nat) = Option.none :=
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

example : [lgtm| some(1) :: os] = Expression.lcons (.optionSome (.intLit 1)) (.varRef "os") :=
  rfl

example :
    [lgtm| let o := some(1); o] = Expression.let_ "o" (.optionSome (.intLit 1)) (.varRef "o") :=
  rfl

example :
    [lgtm| if b then (some(1)) else (none : int)] =
      Expression.ite (.varRef "b") (.optionSome (.intLit 1)) (.optionNone .int) :=
  rfl

example : [lgtm| fun(o : option int) => o] = Expression.lam [("o", .option .int)] (.varRef "o") :=
  rfl

-- Inside a list literal, parenthesize to disambiguate the `:`.
example :
    [lgtm| [(none : int) : option int]] =
      Expression.lcons (.optionNone .int) (.lnil (.option .int)) :=
  rfl

example :
    [lgtm| [some(1), (none : int) : option int]] =
      Expression.lcons (.optionSome (.intLit 1))
        (.lcons (.optionNone .int) (.lnil (.option .int))) :=
  rfl

-- `none`/`some` alternatives make an `optionMatch`.
example :
    [lgtm| match o with | none => 0 | some(x) => x + 1] =
      Expression.optionMatch (.varRef "o") (.intLit 0) "x" (.plus (.varRef "x") (.intLit 1)) :=
  rfl

example :
    [lgtm| match f(1) with | none => "" | some(s) => s] =
      Expression.optionMatch (.app (.varRef "f") [.intLit 1]) (.stringLit "") "s" (.varRef "s") :=
  rfl

example :
    [lgtm| match some(1) with | none => 0 | some(x) => x] =
      Expression.optionMatch (.optionSome (.intLit 1)) (.intLit 0) "x" (.varRef "x") :=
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

-- Otherwise an `indMatch`.
example :
    [lgtm| match c with | Red => 0 | Rgb(r, g, b) => r] =
      Expression.indMatch (.varRef "c")
        [("Red", [], .intLit 0), ("Rgb", ["r", "g", "b"], .varRef "r")] :=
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

#guard
  !(({ succOrZero with parameters := [("o", [lgtm_ty| option string])] } : FuncDecl).check {}
        []).isOk

-- The scrutinee must be an option.
#guard
  !(({ succOrZero with parameters := [("o", [lgtm_ty| list int])] } : FuncDecl).check {} []).isOk

/-- `some(n)`. -/
@[lgtm] def justInt as"just-int"(n : int) : option int := some(n)

#guard (justInt.check {} []).isOk

#guard !(({ justInt with resultType := [lgtm_ty| option string] } : FuncDecl).check {} []).isOk

/-- The empty `option int`. -/
@[lgtm] def noInt as"no-int" : option int := none : int

#guard (noInt.check {} []).isOk

#guard !(({ noInt with resultType := [lgtm_ty| option string] } : FuncDecl).check {} []).isOk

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

example : [lgtm_ty| except int string] = Ty.except .int .string :=
  rfl

example : [lgtm_ty| except string list int] = Ty.except .string (.list .int) :=
  rfl

example : [lgtm_ty| except list string int] = Ty.except (.list .string) .int :=
  rfl

example : [lgtm_ty| except string except string int] = Ty.except .string (.except .string .int) :=
  rfl

example : [lgtm_ty| option except string int] = Ty.option (.except .string .int) :=
  rfl

example : [lgtm_ty| except string struct Point] = Ty.except .string (.struct "Point") :=
  rfl

example : [lgtm_ty| except string((int) -> int)] = Ty.except .string (.fn [.int] .int) :=
  rfl

example : [lgtm_ty| (except string int) -> int] = Ty.fn [.except .string .int] .int :=
  rfl

-- [ref:lgtm_type_annotations]
example : [lgtm| ok(1) : string] = Expression.exceptOk .string (.intLit 1) :=
  rfl

example : [lgtm| error("no") : int] = Expression.exceptError .int (.stringLit "no") :=
  rfl

example :
    [lgtm| ok(x + 1) : string] =
      Expression.exceptOk .string (.plus (.varRef "x") (.intLit 1)) :=
  rfl

example : [lgtm| ok(1) : list string] = Expression.exceptOk (.list .string) (.intLit 1) :=
  rfl

example : [lgtm| ok(1) : ((int) -> int)] = Expression.exceptOk (.fn [.int] .int) (.intLit 1) :=
  rfl

example :
    [lgtm| ok(ok(1) : string) : string] =
      Expression.exceptOk .string (.exceptOk .string (.intLit 1)) :=
  rfl

-- [ref:lgtm_parenthesized_ascription]
example : [lgtm| (ok(1) : string)] = Expression.exceptOk .string (.intLit 1) :=
  rfl

example : [lgtm| (error("no") : int)] = Expression.exceptError .int (.stringLit "no") :=
  rfl

-- [ref:lgtm_dsl_keywords]
example : [lgtm| var"ok"] = Expression.varRef "ok" :=
  rfl

example : [lgtm| var"error"] = Expression.varRef "error" :=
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

example :
    [lgtm| if b then (ok(1) : string) else (error("no") : int)] =
      Expression.ite (.varRef "b") (.exceptOk .string (.intLit 1))
        (.exceptError .int (.stringLit "no")) :=
  rfl

example :
    [lgtm| fun(r : except string int) => r] =
      Expression.lam [("r", .except .string .int)] (.varRef "r") :=
  rfl

-- Inside a list literal, parenthesize to disambiguate the `:`.
example :
    [lgtm| [(ok(1) : string) : except string int]] =
      Expression.lcons (.exceptOk .string (.intLit 1)) (.lnil (.except .string .int)) :=
  rfl

-- `error`/`ok` alternatives make an `exceptMatch`.
example :
    [lgtm| match r with | error(e) => 0 | ok(x) => x + 1] =
      Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x"
        (.plus (.varRef "x") (.intLit 1)) :=
  rfl

example :
    [lgtm| match f(1) with | error(m) => m | ok(s) => s] =
      Expression.exceptMatch (.app (.varRef "f") [.intLit 1]) "m" (.varRef "m") "s"
        (.varRef "s") :=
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

#guard
  !(({ intOrZero with parameters := [("r", [lgtm_ty| except string string])] } : FuncDecl).check {}
        []).isOk

-- The scrutinee must be an except.
#guard
  !(({ intOrZero with parameters := [("r", [lgtm_ty| option int])] } : FuncDecl).check {} []).isOk

/-- `ok(n)`; the annotation is the error type. -/
@[lgtm] def okInt as"ok-int"(n : int) : except string int := ok(n) : string

#guard (okInt.check {} []).isOk

#guard !(({ okInt with resultType := [lgtm_ty| except int int] } : FuncDecl).check {} []).isOk

/-- `error(m)`; the annotation is the payload type. -/
@[lgtm] def failInt as"fail-int"(m : string) : except string int := error(m) : int

#guard (failInt.check {} []).isOk

#guard !(({ failInt with resultType := [lgtm_ty| except string string] } : FuncDecl).check {}
    []).isOk

/-- Whether two excepts are equal. -/
@[lgtm] def sameExcept as"same-except"(a : except string int)(b : except string int) : bool :=
  a == b

#guard (sameExcept.check {} []).isOk

-- Not comparable when either half is not.
#guard
  !(({ sameExcept with
        parameters := [("a", .except fnTy .int), ("b", .except fnTy .int)] } : FuncDecl).check {}
        []).isOk

#guard
  !(({ sameExcept with
        parameters := [("a", .except .string fnTy), ("b", .except .string fnTy)] } :
      FuncDecl).check {} []).isOk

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

example : [lgtm_ty| hashmap int string] = Ty.hashmap .int .string :=
  rfl

example : [lgtm_ty| hashmap string list int] = Ty.hashmap .string (.list .int) :=
  rfl

example : [lgtm_ty| hashmap list string int] = Ty.hashmap (.list .string) .int :=
  rfl

example : [lgtm_ty| hashmap string option int] = Ty.hashmap .string (.option .int) :=
  rfl

example : [lgtm_ty| hashmap string struct Point] = Ty.hashmap .string (.struct "Point") :=
  rfl

example : [lgtm_ty| hashmap string((int) -> int)] = Ty.hashmap .string (.fn [.int] .int) :=
  rfl

example :
    [lgtm_ty| hashmap string hashmap string int] = Ty.hashmap .string (.hashmap .string .int) :=
  rfl

example : [lgtm_ty| list hashmap string int] = Ty.list (.hashmap .string .int) :=
  rfl

example : [lgtm_ty| option hashmap string int] = Ty.option (.hashmap .string .int) :=
  rfl

example : [lgtm_ty| (hashmap string int) -> int] = Ty.fn [.hashmap .string .int] .int :=
  rfl

-- [ref:lgtm_type_annotations]
example : [lgtm| hashmap(string, int)] = Expression.prim (.builtin .hashmapEmpty) [.string, .int]
    [] :=
  rfl

example : [lgtm| hashmap(int, list string)] = Expression.prim (.builtin .hashmapEmpty) [.int, (.list .string)] [] :=
  rfl

example :
    [lgtm| hashmap(string, hashmap string int)] =
      Expression.prim (.builtin .hashmapEmpty) [.string, (.hashmap .string .int)] [] :=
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

example : [lgtm| m["a"]] = Expression.prim (.builtin .hashmapGet) []
    [.varRef "m", .stringLit "a"] :=
  rfl

example :
    [lgtm| m[x + 1]] = Expression.prim (.builtin .hashmapGet) []
        [.varRef "m", .plus (.varRef "x") (.intLit 1)] :=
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

example : [lgtm| f(1)[k]] = Expression.prim (.builtin .hashmapGet) []
    [.app (.varRef "f") [.intLit 1], .varRef "k"] :=
  rfl

-- As an operand.
example :
    [lgtm| m[k] + 1] = Expression.plus (.prim (.builtin .hashmapGet) []
        [.varRef "m", .varRef "k"]) (.intLit 1) :=
  rfl

example :
    [lgtm| m[k] == none : int] =
      Expression.equals (.prim (.builtin .hashmapGet) []
          [.varRef "m", .varRef "k"]) (.optionNone .int) :=
  rfl

example :
    [lgtm| match m[k] with | none => 0 | some(x) => x] =
      Expression.optionMatch (.prim (.builtin .hashmapGet) []
          [.varRef "m", .varRef "k"]) (.intLit 0) "x"
        (.varRef "x") :=
  rfl

example :
    [lgtm| Map.insert(m, k, 1)] =
      Expression.prim (.builtin .hashmapPut) [] [.varRef "m", .varRef "k", .intLit 1] :=
  rfl

example :
    [lgtm| Map.insert(Map.insert(m, "a", 1), "b", 2)] =
      Expression.prim (.builtin .hashmapPut) []
          [.prim (.builtin .hashmapPut) [] [(.varRef "m"), (.stringLit "a"), (.intLit 1)],
           .stringLit "b", .intLit 2] :=
  rfl

example :
    [lgtm| Map.insert(hashmap(string, int), "a", 1)] =
      Expression.prim (.builtin .hashmapPut) []
          [.prim (.builtin .hashmapEmpty) [.string, .int] [], .stringLit "a", .intLit 1] :=
  rfl

example :
    [lgtm| Map.insert(m, k, x + 1)] =
      Expression.prim (.builtin .hashmapPut) []
          [.varRef "m", .varRef "k", .plus (.varRef "x") (.intLit 1)] :=
  rfl

-- `{ ... with ... }` is always a struct update.
example : [lgtm| {p with x := 1}] = Expression.structUpdate (.varRef "p") [("x", .intLit 1)] :=
  rfl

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
          [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int)), .intLit 0] :=
  rfl

example : [lgtm| [ : int][0]] = Expression.prim (.builtin .listIndex) [] [.lnil .int, .intLit 0] :=
  rfl

example :
    [lgtm| [new Point{x = 1, y = 2} : struct Point][0]] =
      Expression.prim (.builtin .listIndex) []
          [.lcons (.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)]) (.lnil (.struct "Point")),
           .intLit 0] :=
  rfl

example :
    [lgtm| (List.reverse([1, 2 : int]))[0]] =
      Expression.prim (.builtin .listIndex) []
          [.prim (.builtin .listReverse) [] [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int))],
           .intLit 0] :=
  rfl

example :
    [lgtm| Map.toList(hashmap(string, int))[0]] =
      Expression.prim (.builtin .listIndex) []
          [.prim (.builtin .hashmapToList) [] [(.prim (.builtin .hashmapEmpty) [.string, .int] [])],
           .intLit 0] :=
  rfl

example :
    [lgtm| List.reverse([1, 2 : int][0])] =
      Expression.prim (.builtin .listReverse) []
          [.prim (.builtin .listIndex) []
              [(.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int))), (.intLit 0)]] :=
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

example : [lgtm| xs[i]] = Expression.prim (.builtin .hashmapGet) [] [.varRef "xs", .varRef "i"] :=
  rfl

-- Arrays.
example : [lgtm_ty| array int] = Ty.array .int :=
  rfl

example : [lgtm_ty| array list string] = Ty.array (.list .string) :=
  rfl

example : [lgtm_ty| list array int] = Ty.list (.array .int) :=
  rfl

example : [lgtm| Array.fromList(xs)] = Expression.prim (.builtin .arrayFromList) []
    [.varRef "xs"] :=
  rfl

example : [lgtm| Array.toList(a)] = Expression.prim (.builtin .arrayToList) [] [.varRef "a"] :=
  rfl

example :
    [lgtm| Array.toList(Array.fromList([1, 2 : int]))] =
      Expression.prim (.builtin .arrayToList) []
          [.prim (.builtin .arrayFromList) []
              [(.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int)))]] :=
  rfl

example :
    [lgtm| Array.fromList([1, 2 : int])[0]] =
      Expression.prim (.builtin .arrayIndex) []
          [.prim (.builtin .arrayFromList) []
              [(.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int)))],
           .intLit 0] :=
  rfl

/-- The element of `a` at `i`, if any. -/
@[lgtm] def arrayAt as "array-at" (a : array string) (i : int) : option string := a[i]

#guard (arrayAt.check {} []).isOk

example : arrayAt.body = Expression.prim (.builtin .arrayIndex) [] [.varRef "a", .varRef "i"] :=
  rfl

/-- `xs` read back through an array. -/
@[lgtm] def roundTrip as "round-trip" (xs : list int) : list int :=
  Array.toList(Array.fromList(xs))

#guard (roundTrip.check {} []).isOk

-- Arrays are not lists.
#guard !(({ roundTrip with body := [lgtm| List.reverse(Array.fromList(xs))] } : FuncDecl).check
  {} []).isOk
#guard !(({ roundTrip with body := [lgtm| Array.toList(xs)] } : FuncDecl).check {} []).isOk

-- Indexing as an operand.
example :
    [lgtm| [1 : int][0] + 1] =
      Expression.plus (.prim (.builtin .listIndex) []
          [.lcons (.intLit 1) (.lnil .int), .intLit 0]) (.intLit 1) :=
  rfl

example :
    [lgtm| [1 : int][0] == none : int] =
      Expression.equals (.prim (.builtin .listIndex) []
          [.lcons (.intLit 1) (.lnil .int), .intLit 0])
        (.optionNone .int) :=
  rfl

example :
    [lgtm| match [1 : int][0] with | none => 0 | some(x) => x] =
      Expression.optionMatch (.prim (.builtin .listIndex) []
          [.lcons (.intLit 1) (.lnil .int), .intLit 0]) (.intLit 0)
        "x" (.varRef "x") :=
  rfl

example :
    [lgtm| [1, 2 : int][i + 1]] =
      Expression.prim (.builtin .listIndex) []
          [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int)), .plus (.varRef "i") (.intLit 1)] :=
  rfl

example :
    [lgtm| [1, 2 : int][List.length([1, 2 : int]) - 1]] =
      Expression.prim (.builtin .listIndex) []
          [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int)),
           .minus (.prim (.builtin .listLength) []
               [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int))]) (.intLit 1)] :=
  rfl

-- Chained indexing: the second bracket is over an `option`, so it is a lookup (see
-- `chkChainedIndex`).
example :
    [lgtm| [[1 : int] : list int][0][0]] =
      Expression.prim (.builtin .hashmapGet) []
          [.prim (.builtin .listIndex) []
              [(.lcons (.lcons (.intLit 1) (.lnil .int)) (.lnil (.list .int))), (.intLit 0)],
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

/-- As `elemOr` over a hashmap, so the brackets are a lookup. -/
@[lgtm] def valueOr as"value-or"(m : hashmap int int)(k : int) : int :=
  match m[k] with | none => 0 | some(x) => x

#guard (valueOr.check {} []).isOk

example :
    valueOr.body =
      Expression.optionMatch (.prim (.builtin .hashmapGet) []
          [.varRef "m", .varRef "k"]) (.intLit 0) "x"
        (.varRef "x") :=
  rfl

/-- Indexing a `let`-bound list. -/
@[lgtm] def firstOrZero as"first-or-zero"(p : struct Point) : int :=
  let ys := [p.x, p.y : int];
  match ys[0] with | none => 0 | some(x) => x

#guard (firstOrZero.check { ss := Structs.ofDecls [Point] } []).isOk

example :
    firstOrZero.body =
      Expression.let_ "ys"
        (.lcons (.structGet (.varRef "p") "x") (.lcons (.structGet (.varRef "p") "y") (.lnil .int)))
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

example : [lgtm_ty| tuple(int, string)] = Ty.tuple [.int, .string] :=
  rfl

example : [lgtm_ty| tuple()] = Ty.tuple [] :=
  rfl

example : [lgtm_ty| tuple(int)] = Ty.tuple [.int] :=
  rfl

example : [lgtm_ty| tuple(int, string, bool)] = Ty.tuple [.int, .string, .bool] :=
  rfl

example : [lgtm_ty| tuple(list int, option string)] = Ty.tuple [.list .int, .option .string] :=
  rfl

example : [lgtm_ty| tuple(string, (int) -> int)] = Ty.tuple [.string, .fn [.int] .int] :=
  rfl

example : [lgtm_ty| tuple(string, tuple(int, bool))] = Ty.tuple [.string, .tuple [.int, .bool]] :=
  rfl

example : [lgtm_ty| list tuple(string, int)] = Ty.list (.tuple [.string, .int]) :=
  rfl

example : [lgtm_ty| hashmap tuple(string, int)int] = Ty.hashmap (.tuple [.string, .int]) .int :=
  rfl

-- `Map.insert`.
example :
    [lgtm| Map.insert(p.m, f(1), x + 1)] =
      Expression.prim (.builtin .hashmapPut) []
          [.structGet (.varRef "p") "m", .app (.varRef "f") [.intLit 1],
           .plus (.varRef "x") (.intLit 1)] :=
  rfl

/-- error: 'Map.insert' takes 3 argument(s), but 2 are given here -/
#guard_msgs (error) in
@[lgtm] def chkInsertArity(m : hashmap string int)(k : string) : hashmap string int :=
  Map.insert(m, k)

-- Uncalled, the name is a field read; `var` calls a declaration of that name.
example : [lgtm| Map.insert] = Expression.structGet (.varRef "Map") "insert" :=
  rfl

example : [lgtm| var"Map.insert"(m, k, v)] =
    Expression.app (.varRef "Map.insert") [.varRef "m", .varRef "k", .varRef "v"] :=
  rfl

-- `Map.toList`.
example : [lgtm| Map.toList(m)] = Expression.prim (.builtin .hashmapToList) [] [.varRef "m"] :=
  rfl

example : [lgtm| Map.toList(p.m)] = Expression.prim (.builtin .hashmapToList) []
    [.structGet (.varRef "p") "m"] :=
  rfl

example : [lgtm| Map.toList(f(1))] = Expression.prim (.builtin .hashmapToList) []
    [.app (.varRef "f") [.intLit 1]] :=
  rfl

example :
    [lgtm| Map.toList(hashmap(string, int))] =
      Expression.prim (.builtin .hashmapToList) []
          [.prim (.builtin .hashmapEmpty) [.string, .int] []] :=
  rfl

example :
    [lgtm| Map.toList(Map.insert(m, k, 1))] =
      Expression.prim (.builtin .hashmapToList) []
          [.prim (.builtin .hashmapPut) [] [(.varRef "m"), (.varRef "k"), (.intLit 1)]] :=
  rfl

-- Its result is a list operand.
example :
    [lgtm| List.reverse(Map.toList(m))] =
      Expression.prim (.builtin .listReverse) []
          [.prim (.builtin .hashmapToList) [] [(.varRef "m")]] :=
  rfl

example :
    [lgtm| Map.toList(m) == [ : tuple(string, int)]] =
      Expression.equals (.prim (.builtin .hashmapToList) []
          [.varRef "m"]) (.lnil (.tuple [.string, .int])) :=
  rfl

-- `toList` is an ordinary name.
example : [lgtm| var"toList"] = Expression.varRef "toList" :=
  rfl

example : [lgtm| toList] = Expression.varRef "toList" :=
  rfl

-- `Map.map`; the name alone fixes the operation, whatever the operand's type.
example :
    [lgtm| Map.map(hashmap(string, int), f)] =
      Expression.prim (.builtin .hashmapMap) []
          [.prim (.builtin .hashmapEmpty) [.string, .int] [], .varRef "f"] :=
  rfl

example :
    [lgtm| Map.map(Map.insert(hashmap(string, int), "a", 1), g(1))] =
      Expression.prim (.builtin .hashmapMap) []
          [.prim (.builtin .hashmapPut) []
              [(.prim (.builtin .hashmapEmpty) [.string, .int] []), (.stringLit "a"), (.intLit 1)],
           .app (.varRef "g") [.intLit 1]] :=
  rfl

-- The function takes the key, then the value.
example : [lgtm| Map.map(hashmap(string, int), fun (k : string) (v : int) => v + 1)]
    = Expression.prim (.builtin .hashmapMap) []
        [.prim (.builtin .hashmapEmpty) [.string, .int] [],
         .lam [("k", .string), ("v", .int)] (.plus (.varRef "v") (.intLit 1))] := rfl

example : [lgtm| Map.map(hashmap(string, int), fun (k : string) (v : int) => k)]
    = Expression.prim (.builtin .hashmapMap) []
        [.prim (.builtin .hashmapEmpty) [.string, .int] [],
         .lam [("k", .string), ("v", .int)] (.varRef "k")] := rfl

-- Its result is a map operand.
example :
    [lgtm| Map.map(hashmap(string, int), f)[k]] =
      Expression.prim (.builtin .hashmapGet) []
          [.prim (.builtin .hashmapMap) []
              [(.prim (.builtin .hashmapEmpty) [.string, .int] []), (.varRef "f")],
           .varRef "k"] :=
  rfl

example :
    [lgtm| Map.insert(Map.map(hashmap(string, int), f), k, 1)] =
      Expression.prim (.builtin .hashmapPut) []
          [.prim (.builtin .hashmapMap) []
              [(.prim (.builtin .hashmapEmpty) [.string, .int] []), (.varRef "f")],
           .varRef "k", .intLit 1] :=
  rfl

example :
    [lgtm| Map.map(Map.map(hashmap(string, int), f), g)] =
      Expression.prim (.builtin .hashmapMap) []
          [.prim (.builtin .hashmapMap) []
              [(.prim (.builtin .hashmapEmpty) [.string, .int] []), (.varRef "f")],
           .varRef "g"] :=
  rfl

example :
    [lgtm| Map.toList(Map.map(hashmap(string, int), f))] =
      Expression.prim (.builtin .hashmapToList) []
          [.prim (.builtin .hashmapMap) []
              [(.prim (.builtin .hashmapEmpty) [.string, .int] []), (.varRef "f")]] :=
  rfl

-- Builtin arity is checked by the elaborator.
/-- error: 'Map.map' takes 2 argument(s), but 1 are given here -/
#guard_msgs (error) in
@[lgtm] def chkHashmapMapArity(m : hashmap string int) : hashmap string int :=
  Map.map(m)

/-- error: 'Map.toList' takes 1 argument(s), but 2 are given here -/
#guard_msgs (error) in
@[lgtm] def chkToListArity(m : hashmap string int) : list tuple(string, int) :=
  Map.toList(m, m)

-- Uncalled, the name is a field read; `var` calls a declaration of that name.
example : [lgtm| Map.map] = Expression.structGet (.varRef "Map") "map" :=
  rfl

example : [lgtm| var"Map.map"(m, f)] =
    Expression.app (.varRef "Map.map") [.varRef "m", .varRef "f"] :=
  rfl

-- `List.map`, over any operand.
example : [lgtm| List.map(xs, f)] = Expression.prim (.builtin .listMap) []
    [.varRef "xs", .varRef "f"] :=
  rfl

example :
    [lgtm| List.map(p.items, f)] =
      Expression.prim (.builtin .listMap) [] [.structGet (.varRef "p") "items", .varRef "f"] :=
  rfl

example :
    [lgtm| List.map(g(1), f)] = Expression.prim (.builtin .listMap) []
        [.app (.varRef "g") [.intLit 1], .varRef "f"] :=
  rfl

example :
    [lgtm| List.map([1, 2 : int], f)] =
      Expression.prim (.builtin .listMap) []
          [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int)), .varRef "f"] :=
  rfl

example : [lgtm| List.map([ : int], f)] = Expression.prim (.builtin .listMap) []
    [.lnil .int, .varRef "f"] :=
  rfl

-- The function takes one parameter (`Map.map`'s takes two).
example : [lgtm| List.map(xs, fun (x : int) => x + 1)]
    = Expression.prim (.builtin .listMap) []
        [.varRef "xs", .lam [("x", .int)] (.plus (.varRef "x") (.intLit 1))]
    := rfl

-- Its result is a list operand.
example :
    [lgtm| List.reverse(List.map(xs, f))] =
      Expression.prim (.builtin .listReverse) []
          [.prim (.builtin .listMap) [] [.varRef "xs", .varRef "f"]] :=
  rfl

example :
    [lgtm| List.length(List.map(xs, f))] =
      Expression.prim (.builtin .listLength) []
          [.prim (.builtin .listMap) [] [.varRef "xs", .varRef "f"]] :=
  rfl

example :
    [lgtm| x :: List.map(xs, f)] =
      Expression.lcons (.varRef "x") (.prim (.builtin .listMap) [] [.varRef "xs", .varRef "f"]) :=
  rfl

example :
    [lgtm| List.map(List.map(xs, f), g)] =
      Expression.prim (.builtin .listMap) []
          [.prim (.builtin .listMap) [] [.varRef "xs", .varRef "f"], .varRef "g"] :=
  rfl

example :
    [lgtm| List.map(Map.toList(hashmap(string, int)), f)] =
      Expression.prim (.builtin .listMap) []
          [.prim (.builtin .hashmapToList) [] [(.prim (.builtin .hashmapEmpty) [.string, .int] [])],
           .varRef "f"] :=
  rfl

-- A hashmap's mapping over a list, and a list's over a hashmap, are both type errors.
#guard !(({ bumpAll with body := [lgtm| Map.map(xs, fun (x : int) => x + 1)] }
  : FuncDecl).check {} []).isOk

-- `map` is an ordinary name; `list` is a keyword and needs `var`.
example : [lgtm| var"map"] = Expression.varRef "map" :=
  rfl

example : [lgtm| map] = Expression.varRef "map" :=
  rfl

example : [lgtm| var"list"] = Expression.varRef "list" :=
  rfl

-- `List.flatMap`.
example : [lgtm| List.flatMap(xs, f)] = Expression.prim (.builtin .listFlatMap) []
    [.varRef "xs", .varRef "f"] :=
  rfl

example :
    [lgtm| List.flatMap(p.items, f)] =
      Expression.prim (.builtin .listFlatMap) [] [.structGet (.varRef "p") "items", .varRef "f"] :=
  rfl

example :
    [lgtm| List.flatMap(g(1), f)] =
      Expression.prim (.builtin .listFlatMap) [] [.app (.varRef "g") [.intLit 1], .varRef "f"] :=
  rfl

example :
    [lgtm| List.flatMap([1, 2 : int], f)] =
      Expression.prim (.builtin .listFlatMap) []
          [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int)), .varRef "f"] :=
  rfl

example : [lgtm| List.flatMap([ : int], f)] = Expression.prim (.builtin .listFlatMap) []
    [.lnil .int, .varRef "f"] :=
  rfl

example :
    [lgtm| List.flatMap(xs, fun (x : int) => [x, x : int])] =
      Expression.prim (.builtin .listFlatMap) []
          [.varRef "xs",
           .lam [("x", .int)] (.lcons (.varRef "x") (.lcons (.varRef "x") (.lnil .int)))] :=
  rfl

-- Nesting with other list forms.
example :
    [lgtm| List.reverse(List.flatMap(xs, f))] =
      Expression.prim (.builtin .listReverse) []
          [.prim (.builtin .listFlatMap) [] [(.varRef "xs"), (.varRef "f")]] :=
  rfl

example :
    [lgtm| List.length(List.flatMap(xs, f))] =
      Expression.prim (.builtin .listLength) []
          [.prim (.builtin .listFlatMap) [] [(.varRef "xs"), (.varRef "f")]] :=
  rfl

example :
    [lgtm| x :: List.flatMap(xs, f)] =
      Expression.lcons (.varRef "x") (.prim (.builtin .listFlatMap) []
          [.varRef "xs", .varRef "f"]) :=
  rfl

example :
    [lgtm| List.map(List.flatMap(xs, f), g)] =
      Expression.prim (.builtin .listMap) []
          [.prim (.builtin .listFlatMap) [] [(.varRef "xs"), (.varRef "f")], .varRef "g"] :=
  rfl

example :
    [lgtm| List.flatMap(List.map(xs, g), f)] =
      Expression.prim (.builtin .listFlatMap) []
          [.prim (.builtin .listMap) [] [.varRef "xs", .varRef "g"], .varRef "f"] :=
  rfl

example :
    [lgtm| List.flatMap(List.flatMap(xs, f), g)] =
      Expression.prim (.builtin .listFlatMap) []
          [.prim (.builtin .listFlatMap) [] [(.varRef "xs"), (.varRef "f")], .varRef "g"] :=
  rfl

example :
    [lgtm| List.flatMap(Map.toList(m), f)] =
      Expression.prim (.builtin .listFlatMap) []
          [.prim (.builtin .hashmapToList) [] [(.varRef "m")], .varRef "f"] :=
  rfl

-- `flatMap` is an ordinary name.
example : [lgtm| var"flatMap"] = Expression.varRef "flatMap" :=
  rfl

-- `List.filter`.
example : [lgtm| List.filter(xs, f)] = Expression.prim (.builtin .listFilter) []
    [.varRef "xs", .varRef "f"] :=
  rfl

example :
    [lgtm| List.filter(p.items, f)] =
      Expression.prim (.builtin .listFilter) [] [.structGet (.varRef "p") "items", .varRef "f"] :=
  rfl

example :
    [lgtm| List.filter(g(1), f)] =
      Expression.prim (.builtin .listFilter) [] [.app (.varRef "g") [.intLit 1], .varRef "f"] :=
  rfl

example :
    [lgtm| List.filter([1, 2 : int], f)] =
      Expression.prim (.builtin .listFilter) []
          [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int)), .varRef "f"] :=
  rfl

example : [lgtm| List.filter([ : int], f)] = Expression.prim (.builtin .listFilter) []
    [.lnil .int, .varRef "f"] :=
  rfl

example :
    [lgtm| List.filter(xs, fun (x : int) => x == 0)] =
      Expression.prim (.builtin .listFilter) []
          [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))] :=
  rfl

-- Nesting with other list forms.
example :
    [lgtm| List.filter(List.reverse(xs), f)] =
      Expression.prim (.builtin .listFilter) []
          [.prim (.builtin .listReverse) [] [.varRef "xs"], .varRef "f"] :=
  rfl

example :
    [lgtm| List.filter(Map.toList(m), f)] =
      Expression.prim (.builtin .listFilter) []
          [.prim (.builtin .hashmapToList) [] [(.varRef "m")], .varRef "f"] :=
  rfl

example :
    [lgtm| List.length(List.filter(xs, f))] =
      Expression.prim (.builtin .listLength) []
          [.prim (.builtin .listFilter) [] [(.varRef "xs"), (.varRef "f")]] :=
  rfl

example :
    [lgtm| List.map(List.filter(xs, f), g)] =
      Expression.prim (.builtin .listMap) []
          [.prim (.builtin .listFilter) [] [(.varRef "xs"), (.varRef "f")], .varRef "g"] :=
  rfl

example :
    [lgtm| List.filter(List.filter(xs, f), g)] =
      Expression.prim (.builtin .listFilter) []
          [.prim (.builtin .listFilter) [] [(.varRef "xs"), (.varRef "f")], .varRef "g"] :=
  rfl

-- `filter` is an ordinary name.
example : [lgtm| var"filter"] = Expression.varRef "filter" :=
  rfl

-- `List.findIndex`.
example : [lgtm| List.findIndex(xs, f)] = Expression.prim (.builtin .listFindIndex) []
    [.varRef "xs", .varRef "f"] :=
  rfl

example :
    [lgtm| List.findIndex(p.items, f)] =
      Expression.prim (.builtin .listFindIndex) []
          [.structGet (.varRef "p") "items", .varRef "f"] :=
  rfl

example :
    [lgtm| List.findIndex(g(1), f)] =
      Expression.prim (.builtin .listFindIndex) [] [.app (.varRef "g") [.intLit 1], .varRef "f"] :=
  rfl

example :
    [lgtm| List.findIndex([1, 2 : int], f)] =
      Expression.prim (.builtin .listFindIndex) []
          [.lcons (.intLit 1) (.lcons (.intLit 2) (.lnil .int)), .varRef "f"] :=
  rfl

example : [lgtm| List.findIndex([ : int], f)] = Expression.prim (.builtin .listFindIndex) []
    [.lnil .int, .varRef "f"] :=
  rfl

example :
    [lgtm| List.findIndex(xs, fun (x : int) => x == 0)] =
      Expression.prim (.builtin .listFindIndex) []
          [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))] :=
  rfl

-- Nesting; its result is an option.
example :
    [lgtm| List.findIndex(List.reverse(xs), f)] =
      Expression.prim (.builtin .listFindIndex) []
          [.prim (.builtin .listReverse) [] [.varRef "xs"], .varRef "f"] :=
  rfl

example :
    [lgtm| List.findIndex(List.flatMap(xs, g), f)] =
      Expression.prim (.builtin .listFindIndex) []
          [.prim (.builtin .listFlatMap) [] [(.varRef "xs"), (.varRef "g")], .varRef "f"] :=
  rfl

example :
    [lgtm| List.findIndex(Map.toList(m), f)] =
      Expression.prim (.builtin .listFindIndex) []
          [.prim (.builtin .hashmapToList) [] [(.varRef "m")], .varRef "f"] :=
  rfl

example :
    [lgtm| match List.findIndex(xs, f) with | none => 0 | some(i) => i] =
      Expression.optionMatch (.prim (.builtin .listFindIndex) []
          [.varRef "xs", .varRef "f"]) (.intLit 0) "i"
        (.varRef "i") :=
  rfl

-- `findIndex` is an ordinary name.
example : [lgtm| var"findIndex"] = Expression.varRef "findIndex" :=
  rfl

-- `List.sortOn`.
example : [lgtm| List.sortOn(xs, f)] = Expression.prim (.builtin .listSortOn) []
    [.varRef "xs", .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortOn(p.items, f)] =
      Expression.prim (.builtin .listSortOn) [] [.structGet (.varRef "p") "items", .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortOn(g(1), f)] = Expression.prim (.builtin .listSortOn) []
        [.app (.varRef "g") [.intLit 1], .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortOn([2, 1 : int], f)] =
      Expression.prim (.builtin .listSortOn) []
          [.lcons (.intLit 2) (.lcons (.intLit 1) (.lnil .int)), .varRef "f"] :=
  rfl

example : [lgtm| List.sortOn([ : int], f)] = Expression.prim (.builtin .listSortOn) []
    [.lnil .int, .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortOn(xs, fun (x : int) => 0 - x)] =
      Expression.prim (.builtin .listSortOn) []
          [.varRef "xs", .lam [("x", .int)] (.minus (.intLit 0) (.varRef "x"))] :=
  rfl

example :
    [lgtm| List.sortOn(ps, fun (p : struct Point) => p.x)] =
      Expression.prim (.builtin .listSortOn) []
          [.varRef "ps", .lam [("p", .struct "Point")] (.structGet (.varRef "p") "x")] :=
  rfl

-- Nesting with other list forms.
example :
    [lgtm| List.reverse(List.sortOn(xs, f))] =
      Expression.prim (.builtin .listReverse) []
          [.prim (.builtin .listSortOn) [] [(.varRef "xs"), (.varRef "f")]] :=
  rfl

example :
    [lgtm| List.length(List.sortOn(xs, f))] = Expression.prim (.builtin .listLength) []
        [.prim (.builtin .listSortOn) [] [(.varRef "xs"), (.varRef "f")]] :=
  rfl

example :
    [lgtm| x :: List.sortOn(xs, f)] =
      Expression.lcons (.varRef "x") (.prim (.builtin .listSortOn) []
          [.varRef "xs", .varRef "f"]) :=
  rfl

example :
    [lgtm| List.map(List.sortOn(xs, f), g)] =
      Expression.prim (.builtin .listMap) []
          [.prim (.builtin .listSortOn) [] [(.varRef "xs"), (.varRef "f")], .varRef "g"] :=
  rfl

example :
    [lgtm| List.sortOn(List.map(xs, g), f)] =
      Expression.prim (.builtin .listSortOn) []
          [.prim (.builtin .listMap) [] [.varRef "xs", .varRef "g"], .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortOn(List.sortOn(xs, f), g)] =
      Expression.prim (.builtin .listSortOn) []
          [.prim (.builtin .listSortOn) [] [(.varRef "xs"), (.varRef "f")], .varRef "g"] :=
  rfl

example :
    [lgtm| List.sortOn(Map.toList(m), f)] = Expression.prim (.builtin .listSortOn) []
        [.prim (.builtin .hashmapToList) [] [(.varRef "m")], .varRef "f"] :=
  rfl

-- `sortOn` is an ordinary name.
example : [lgtm| var"sortOn"] = Expression.varRef "sortOn" :=
  rfl

-- `List.sortBy`.
example : [lgtm| List.sortBy(xs, f)] = Expression.prim (.builtin .listSortBy) []
    [.varRef "xs", .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortBy(p.items, f)] =
      Expression.prim (.builtin .listSortBy) [] [.structGet (.varRef "p") "items", .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortBy(g(1), f)] = Expression.prim (.builtin .listSortBy) []
        [.app (.varRef "g") [.intLit 1], .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortBy([2, 1 : int], f)] =
      Expression.prim (.builtin .listSortBy) []
          [.lcons (.intLit 2) (.lcons (.intLit 1) (.lnil .int)), .varRef "f"] :=
  rfl

example : [lgtm| List.sortBy([ : int], f)] = Expression.prim (.builtin .listSortBy) []
    [.lnil .int, .varRef "f"] :=
  rfl

example :
    [lgtm| List.sortBy(xs, fun (a : int) (b : int) => b <= a)] =
      Expression.prim (.builtin .listSortBy) []
          [.varRef "xs", .lam [("a", .int), ("b", .int)] (.le (.varRef "b") (.varRef "a"))] :=
  rfl

example :
    [lgtm| List.sortBy(ps, fun (p : struct Point) (q : struct Point) => p.x < q.x)] =
      Expression.prim (.builtin .listSortBy) []
          [.varRef "ps", .lam [("p", .struct "Point"), ("q", .struct "Point")]
          (.lt (.structGet (.varRef "p") "x") (.structGet (.varRef "q") "x"))] :=
  rfl

-- Nesting with other list forms.
example :
    [lgtm| List.reverse(List.sortBy(xs, f))] =
      Expression.prim (.builtin .listReverse) []
          [.prim (.builtin .listSortBy) [] [.varRef "xs", .varRef "f"]] :=
  rfl

example :
    [lgtm| List.length(List.sortBy(xs, f))] = Expression.prim (.builtin .listLength) []
        [.prim (.builtin .listSortBy) [] [.varRef "xs", .varRef "f"]] :=
  rfl

example :
    [lgtm| x :: List.sortBy(xs, f)] =
      Expression.lcons (.varRef "x") (.prim (.builtin .listSortBy) []
          [.varRef "xs", .varRef "f"]) :=
  rfl

example :
    [lgtm| List.map(List.sortBy(xs, f), g)] =
      Expression.prim (.builtin .listMap) []
          [.prim (.builtin .listSortBy) [] [.varRef "xs", .varRef "f"], .varRef "g"] :=
  rfl

example :
    [lgtm| List.sortBy(List.sortOn(xs, f), g)] =
      Expression.prim (.builtin .listSortBy) []
          [.prim (.builtin .listSortOn) [] [(.varRef "xs"), (.varRef "f")], .varRef "g"] :=
  rfl

example :
    [lgtm| List.sortOn(List.sortBy(xs, f), g)] =
      Expression.prim (.builtin .listSortOn) []
          [.prim (.builtin .listSortBy) [] [.varRef "xs", .varRef "f"], .varRef "g"] :=
  rfl

example :
    [lgtm| List.sortBy(Map.toList(m), f)] = Expression.prim (.builtin .listSortBy) []
        [.prim (.builtin .hashmapToList) [] [(.varRef "m")], .varRef "f"] :=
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

@[lgtm] def sumFoldl(xs : list int) : int :=
  List.foldl(xs, 0, fun (acc : int) (x : int) => acc + x)

example :
    sumFoldl.body =
      Expression.prim (.builtin .listFoldl) []
          [.varRef "xs", .intLit 0,
           .lam [("acc", .int), ("x", .int)] (.plus (.varRef "acc") (.varRef "x"))] :=
  rfl

-- The accumulator need not be of the element type.
@[lgtm] def countFoldl(xs : list string) : int :=
  List.foldl(xs, 0, fun (n : int) (s : string) => n + 1)

example :
    [lgtm| List.length(List.foldl(xs, [ : int], fun (acc : list int) (x : int) => x :: acc))] =
      Expression.prim (.builtin .listLength) []
          [.prim (.builtin .listFoldl) []
              [(.varRef "xs"), (.lnil .int),
               (.lam [("acc", .list .int), ("x", .int)] (.lcons (.varRef "x") (.varRef "acc")))]] :=
  rfl

/-- error: operand 3 of `List.foldl` has type (int, int) -> bool where (int, int) -> int was expected -/
#guard_msgs (error) in
@[lgtm] def chkFoldlResult(xs : list int) : int :=
  List.foldl(xs, 0, fun (acc : int) (x : int) => acc < x)

/-- error: operand 3 of `List.foldl` has type (int, string) -> string where (string, int) -> string was expected -/
#guard_msgs (error) in
@[lgtm] def chkFoldlParams(xs : list int) : string :=
  List.foldl(xs, "", fun (x : int) (acc : string) => acc)

/-- error: operand 1 of `List.foldl` has type int where list 'a was expected -/
#guard_msgs (error) in
@[lgtm] def chkFoldlNotList(n : int) : int :=
  List.foldl(n, 0, fun (acc : int) (x : int) => acc)

/-- error: operand 3 of `List.foldl` has type int where (int, int) -> int was expected -/
#guard_msgs (error) in
@[lgtm] def chkFoldlNotFn(xs : list int) : int :=
  List.foldl(xs, 0, 1)

/-- error: 'List.foldl' takes 3 argument(s), but 2 are given here -/
#guard_msgs (error) in
@[lgtm] def chkFoldlArity(xs : list int) : int :=
  List.foldl(xs, 0)

-- `sortBy` is an ordinary name.
example : [lgtm| var"sortBy"] = Expression.varRef "sortBy" :=
  rfl

-- None of these names needs `var`.
example : [lgtm| reverse] = Expression.varRef "reverse" :=
  rfl

example : [lgtm| length + 1] = Expression.plus (.varRef "length") (.intLit 1) :=
  rfl

example : [lgtm| filter(xs)] = Expression.app (.varRef "filter") [.varRef "xs"] :=
  rfl

-- Uncalled, the name is a field read; `var` calls a declaration of that name.
example : [lgtm| List.map] = Expression.structGet (.varRef "List") "map" :=
  rfl

example : [lgtm| var"List.map"(xs, f)] =
    Expression.app (.varRef "List.map") [.varRef "xs", .varRef "f"] :=
  rfl

/-- The empty map from `string` to `int`. -/
@[lgtm] def noneBound as"none-bound" : hashmap string int := hashmap(string, int)

#guard (noneBound.check {} []).isOk

#guard
  !(({ noneBound with resultType := [lgtm_ty| hashmap int string] } : FuncDecl).check {} []).isOk

/-- `m` with `k` bound to `v`. -/
@[lgtm] def bind(m : hashmap string int)(k : string)(v : int) : hashmap string int :=
  Map.insert(m, k, v)

#guard (bind.check {} []).isOk

#guard !(({ bind with body := [lgtm| Map.insert(m, v, k)] } : FuncDecl).check {} []).isOk

#guard !(({ bind with resultType := [lgtm_ty| hashmap string string] } : FuncDecl).check {} []).isOk

/-- What `k` is bound to in `m`, or zero. -/
@[lgtm] def getOr as"get-or"(m : hashmap string int)(k : string) : int :=
  match m[k] with | none => 0 | some(x) => x

#guard (getOr.check {} []).isOk

#guard !(({ getOr with resultType := [lgtm_ty| option int] } : FuncDecl).check {} []).isOk

#guard
  !(({ getOr with parameters := [("m", [lgtm_ty| hashmap string string]), ("k", .string)] } :
            FuncDecl).check
        {} []).isOk

/-- Every value of `m` plus one. -/
@[lgtm] def bump (m : hashmap string int) : hashmap string int :=
  Map.map(m, fun (k : string) (v : int) => v + 1)

#guard (bump.check {} []).isOk

example :
    bump.body =
      Expression.prim (.builtin .hashmapMap) []
          [.varRef "m", .lam [("k", .string), ("v", .int)] (.plus (.varRef "v") (.intLit 1))] :=
  rfl

#guard !(({ bump with resultType := [lgtm_ty| hashmap string string] } : FuncDecl).check {} []).isOk

-- Parameters must be key then value.
/-- error: operand 2 of `Map.map` has type (int, string) -> int where (string, int) -> 'c was expected -/
#guard_msgs (error) in
@[lgtm] def chkBumpSwapped(m : hashmap string int) : hashmap string int :=
  Map.map(m, fun (v : int) (k : string) => v + 1)

-- The value type may change.
@[lgtm] def keysOf as"keys-of"(m : hashmap string int) : hashmap string string :=
  Map.map(m, fun (k : string) (v : int) => k)

#guard (keysOf.check {} []).isOk

example :
    keysOf.body =
      Expression.prim (.builtin .hashmapMap) []
          [.varRef "m", .lam [("k", .string), ("v", .int)] (.varRef "k")] :=
  rfl

/-- Mapping over a `let`-bound map. -/
@[lgtm] def bumpNew as"bump-new"(k : string) : hashmap string int :=
  let m := Map.insert(hashmap(string, int), k, 1);
  Map.map(m, fun (k : string) (v : int) => v + 1)

#guard (bumpNew.check {} []).isOk

example :
    bumpNew.body =
      Expression.let_ "m" (.prim (.builtin .hashmapPut) []
          [.prim (.builtin .hashmapEmpty) [.string, .int] [], .varRef "k", .intLit 1])
        (.prim (.builtin .hashmapMap) []
            [.varRef "m", .lam [("k", .string), ("v", .int)] (.plus (.varRef "v") (.intLit 1))]) :=
  rfl

-- Key types must be comparable [ref:comparable_types].
#guard
  !(({ noneBound with
              body := [lgtm| hashmap((int) -> int, int)]
              resultType := [lgtm_ty| hashmap((int) -> int)int] } :
            FuncDecl).check
        {} []).isOk

-- Value types need not be.
#guard
  (({ noneBound with
            body := [lgtm| hashmap(string, (int) -> int)]
            resultType := [lgtm_ty| hashmap string((int) -> int)] } :
          FuncDecl).check
      {} []).isOk

-- Hashmaps are not comparable [ref:hashmap_not_comparable].
#guard !(({ getOr with body := [lgtm| if m == m then (1) else (0)] } : FuncDecl).check {} []).isOk

#guard
  !(({ noneBound with
              body := [lgtm| hashmap(hashmap string int, int)]
              resultType := [lgtm_ty| hashmap(hashmap string int)int] } :
            FuncDecl).check
        {} []).isOk

-- Tuples.
example : [lgtm| tuple(1, "a")] = Expression.tupleNew [.intLit 1, .stringLit "a"] :=
  rfl

example : [lgtm| tuple("a", 1)] = Expression.tupleNew [.stringLit "a", .intLit 1] :=
  rfl

example : [lgtm| tuple()] = Expression.tupleNew [] :=
  rfl

example : [lgtm| tuple(1)] = Expression.tupleNew [.intLit 1] :=
  rfl

example :
    [lgtm| tuple(1, "a", true)] = Expression.tupleNew [.intLit 1, .stringLit "a", .boolLit true] :=
  rfl

example :
    [lgtm| tuple(x + 1, p.y)] =
      Expression.tupleNew [.plus (.varRef "x") (.intLit 1), .structGet (.varRef "p") "y"] :=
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

example : [lgtm| t.1] = Expression.tupleGet (.varRef "t") 1 :=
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

example :
    [lgtm| t.0 == t.1] =
      Expression.equals (.tupleGet (.varRef "t") 0) (.tupleGet (.varRef "t") 1) :=
  rfl

example : [lgtm| List.reverse(tuple(1))] = Expression.prim (.builtin .listReverse) []
    [.tupleNew [.intLit 1]] :=
  rfl

/-- The pair of `s` and `n`. -/
@[lgtm] def pair(s : string)(n : int) : tuple(string, int) := tuple(s, n)

#guard (pair.check {} []).isOk

#guard !(({ pair with resultType := [lgtm_ty| tuple(int, string)] } : FuncDecl).check {} []).isOk

#guard !(({ pair with resultType := [lgtm_ty| tuple(string)] } : FuncDecl).check {} []).isOk

#guard !(({ pair with resultType := [lgtm_ty| list string] } : FuncDecl).check {} []).isOk

/-- The first component of `t`. -/
@[lgtm] def fst(t : tuple(string, int)) : string := t.0

#guard (fst.check {} []).isOk

#guard
  (({ fst with
            body := [lgtm| t.1], resultType := .int } :
          FuncDecl).check
      {} []).isOk

-- An out-of-range index is a type error.
#guard !(({ fst with body := [lgtm| t.2] } : FuncDecl).check {} []).isOk

#guard !(({ fst with body := [lgtm| t.1] } : FuncDecl).check {} []).isOk

-- A tuple is comparable iff its components are.
#guard (({ fst with body := [lgtm| if t == t then (t.0) else (t.0)] } : FuncDecl).check {} []).isOk

#guard
  !(({ fst with
              parameters := [("t", [lgtm_ty| tuple(string, hashmap string int)])]
              body := [lgtm| if t == t then (t.0) else (t.0)] } :
            FuncDecl).check
        {} []).isOk

/-- The bindings of `m` as a list of pairs. -/
@[lgtm] def bindings(m : hashmap string int) : list tuple(string, int) := Map.toList(m)

#guard (bindings.check {} []).isOk

#guard
  !(({ bindings with resultType := [lgtm_ty| list tuple(int, string)] } : FuncDecl).check {}
        []).isOk

-- `unreachable` [ref:lgtm_type_annotations].
example : [lgtm| unreachable"why" : int] = Expression.unreachable .int "why" :=
  rfl

example : [lgtm| unreachable"why" : list int] = Expression.unreachable (.list .int) "why" :=
  rfl

example : [lgtm| unreachable"why" : option int] = Expression.unreachable (.option .int) "why" :=
  rfl

example :
    [lgtm| unreachable"why" : struct Point] = Expression.unreachable (.struct "Point") "why" :=
  rfl

example :
    [lgtm| unreachable"why" : tuple(string, int)] =
      Expression.unreachable (.tuple [.string, .int]) "why" :=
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

example :
    [lgtm| f(unreachable"why" : int)] = Expression.app (.varRef "f") [.unreachable .int "why"] :=
  rfl

example : [lgtm| var"unreachable"] = Expression.varRef "unreachable" :=
  rfl

-- [ref:lgtm_parenthesized_ascription]
example : [lgtm| (unreachable"why" : int)] = Expression.unreachable .int "why" :=
  rfl

/-- One less than a positive `n`. -/
@[lgtm] def pred(n : int) : int := if 0 < n then (n - 1) else (unreachable"n is positive" : int)

#guard (pred.check {} []).isOk

#guard !(({ pred with resultType := [lgtm_ty| string] } : FuncDecl).check {} []).isOk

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
