module

import Lgtm.Lang.TypeCheck
meta import Lgtm.Lang.TypeCheck

/-! # Tests for the type checker

`Expression.infer`, `FuncDecl.check` and `Program.check` over a fixed table of declarations.  Error
messages are tested in the last section. -/

/-- `struct Point { x : int, y : int }` -/
private def point : StructDecl where
  name := "Point"
  fields := [("x", .int), ("y", .int)]

/-- `struct Box { label : string, items : list int, origin : Point }` -/
private def box : StructDecl where
  name := "Box"
  fields := [("label", .string), ("items", .list .int), ("origin", .struct "Point")]

/-- `inductive Color { Red, Green, Blue }` -/
private def color : InductiveDecl where
  name := "Color"
  constructors := [("Red", []), ("Green", []), ("Blue", [])]

/-- Constructors carrying data, one of them a declared struct. -/
private def shape : InductiveDecl where
  name := "Shape"
  constructors := [("Circle", [.int]), ("Rect", [.int, .int]), ("At", [.struct "Point"])]

/-- A recursive type: `Node` carries two more `Tree`s. -/
private def tree : InductiveDecl where
  name := "Tree"
  constructors := [("Leaf", [.int]), ("Node", [.ind "Tree", .ind "Tree"])]

/-- A struct with a function-typed field, so not comparable. -/
private def withFn : StructDecl where
  name := "WithFn"
  fields := [("label", .string), ("step", .fn [.int] .int)]

/-- Reaches a function type only through a struct, so `Ty.comparable` must walk declarations. -/
private def holder : InductiveDecl where
  name := "Holder"
  constructors := [("Empty", []), ("Held", [.struct "WithFn"])]

private def types : TypeDecls :=
  { ss := Structs.ofDecls [point, box, withFn],
    is := Inductives.ofDecls [color, shape, tree, holder] }

private def ctx : Context :=
  [("xs", .list .int), ("n", .int), ("s", .string), ("f", .fn [.int, .string] .int),
    ("p", .struct "Point"), ("b", .struct "Box"), ("c", .ind "Color"), ("sh", .ind "Shape"),
    ("t", .ind "Tree"), ("flag", .bool), ("wf", .struct "WithFn"), ("hd", .ind "Holder"),
    ("o", .option .int), ("op", .option (.struct "Point")), ("ofn", .option (.fn [.int] .int)),
    ("r", .except .string .int), ("rp", .except .string (.struct "Point")),
    ("rfn", .except .string (.fn [.int] .int)), ("rfne", .except (.fn [.int] .int) .int),
    ("m", .hashmap .string .int), ("mp", .hashmap .string (.struct "Point")),
    ("mfn", .hashmap .string (.fn [.int] .int)), ("mbad", .hashmap (.fn [.int] .int) .int),
    ("tu", .tuple [.string, .int]), ("tu3", .tuple [.int, .string, .bool]), ("tue", .tuple []),
    ("tufn", .tuple [.string, .fn [.int] .int])]

#guard (Expression.intLit 3).infer types ctx == some .int

#guard (Expression.stringLit "hi").infer types ctx == some .string

#guard (Expression.varRef "n").infer types ctx == some .int

#guard (Expression.varRef "nope").infer types ctx == none

#guard (Expression.plus (.varRef "n") (.intLit 1)).infer types ctx == some .int

#guard (Expression.minus (.intLit 1) (.varRef "xs")).infer types ctx == none

-- Arithmetic is on `int`s only.
#guard (Expression.plus (.stringLit "a") (.stringLit "b")).infer types ctx == none

-- min/max: two `int`s in, an `int` out.
#guard (Expression.prim (.builtin .intMin) [] [.varRef "n", .intLit 1]).infer types ctx == some .int

#guard (Expression.prim (.builtin .intMax) [] [.varRef "n", .intLit 1]).infer types ctx == some .int

#guard (Expression.prim (.builtin .intMin) [] [.varRef "s", .intLit 1]).infer types ctx == none

-- Unlike `lt` and `le`, min/max are not polymorphic.
#guard (Expression.lt (.varRef "s") (.varRef "s")).infer types ctx == some .bool

#guard (Expression.prim (.builtin .intMin) [] [.varRef "s", .varRef "s"]).infer types ctx == none

-- Lists.
#guard (Expression.listNil .int).infer types ctx == some (.list .int)

#guard (Expression.listCons (.intLit 1) (.listNil .int)).infer types ctx == some (.list .int)

#guard (Expression.listCons (.intLit 1) (.intLit 2)).infer types ctx == none

#guard (Expression.listCons (.stringLit "a") (.listNil .int)).infer types ctx == none

-- List match.
#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "h" "t" (.varRef "h")).infer types ctx ==
    some .int

#guard
  (Expression.listMatch (.varRef "xs") (.varRef "xs") "h" "t" (.varRef "t")).infer types ctx ==
    some (.list .int)

#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "h" "t" (.varRef "t")).infer types ctx == none

-- `hd` and `tl` are in scope in the `::` case only.
#guard
  (Expression.listMatch (.varRef "xs") (.varRef "h") "h" "t" (.varRef "h")).infer types ctx == none

-- They shadow: `hd` is a `Holder` in `ctx` and an `int` inside the case.
#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "hd" "tl"
          (.plus (.varRef "hd") (.intLit 1))).infer
      types ctx ==
    some .int

#guard
  (Expression.listMatch (.varRef "xs") (.varRef "hd") "hd" "tl" (.varRef "hd")).infer types ctx ==
    none

-- Binding one name twice: it refers to the head.
#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "x" "x" (.varRef "x")).infer types ctx ==
    some .int

#guard (Expression.listMatch (.varRef "n") (.intLit 0) "h" "t" (.intLit 1)).infer types ctx == none

-- List indexing returns an option.
#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "xs", .intLit 0]).infer types ctx == some (.option .int)

#guard (Expression.prim (.builtin .listIndex) [] [.varRef "n", .intLit 0]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "xs", .stringLit "a"]).infer types ctx == none

-- Arrays.
#guard (Expression.prim (.builtin .arrayFromList) []
    [.varRef "xs"]).infer types ctx == some (.array .int)

#guard (Expression.prim (.builtin .arrayToList) []
    [.prim (.builtin .arrayFromList) [] [(.varRef "xs")]]).infer types ctx == some (.list .int)

#guard
  (Expression.prim (.builtin .arrayIndex) []
      [.prim (.builtin .arrayFromList) [] [(.varRef "xs")], .intLit 0]).infer types ctx ==
    some (.option .int)

#guard (Expression.prim (.builtin .arrayToList) [] [.varRef "xs"]).infer types ctx == none

#guard (Expression.prim (.builtin .arrayIndex) [] [.varRef "xs", .intLit 0]).infer types ctx == none

-- Arrays are comparable when their elements are, and never ordered.
#guard
  (Expression.equals (.prim (.builtin .arrayFromList) []
      [.varRef "xs"]) (.prim (.builtin .arrayFromList) [] [.listNil .int])).infer types
      ctx ==
    some .bool

#guard
  (Expression.lt (.prim (.builtin .arrayFromList) []
      [.varRef "xs"]) (.prim (.builtin .arrayFromList) [] [.listNil .int])).infer types ctx ==
    none

-- Indexing does not nest directly: the result is an option, not a list.
#guard
  (Expression.optionMatch (.prim (.builtin .listIndex) [] [.varRef "xs", .intLit 0]) (.intLit 0) "x"
          (.varRef "x")).infer
      types ctx ==
    some .int

#guard
  (Expression.prim (.builtin .listIndex) []
      [.prim (.builtin .listIndex) []
          [(.varRef "xs"), (.intLit 0)], .intLit 0]).infer types ctx == none

-- reverse.
#guard (Expression.prim (.builtin .listReverse) []
    [.varRef "xs"]).infer types ctx == some (.list .int)

#guard (Expression.prim (.builtin .listReverse) [] [.intLit 1]).infer types ctx == none

-- length.
#guard (Expression.prim (.builtin .listLength) [] [.varRef "xs"]).infer types ctx == some .int

#guard (Expression.prim (.builtin .listLength) [] [.intLit 1]).infer types ctx == none

-- map: the result element type is the function's result type.
#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int)] (.stringLit "a")]).infer types ctx ==
    some (.list .string)

-- The function takes exactly one parameter at the element type.
#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .string)] (.varRef "x")]).infer types ctx == none

#guard (Expression.prim (.builtin .listMap) []
    [.varRef "xs", .lam [] (.intLit 1)]).infer types ctx == none

#guard (Expression.prim (.builtin .listMap) []
    [.varRef "m", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

-- Non-comparable element types are fine: mapping compares nothing.
#guard
  (Expression.prim (.builtin .listMap) []
      [.listNil (.fn [.int] .int), .lam [("g", .fn [.int] .int)] (.intLit 1)]).infer
      types ctx ==
    some (.list .int)

-- flatMap: the function returns a list, whose element type is the result's.
#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.listNil .string)]).infer types ctx ==
    some (.list .string)

-- Flattens exactly one layer.
#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.listNil (.list .string))]).infer types
      ctx ==
    some (.list (.list .string))

-- The function must return a list.
#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

-- sortOn keeps the list type; the projection's result is only the sort key.
#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).infer types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.stringLit "a")]).infer types ctx ==
    some (.list .int)

-- The key must be orderable [ref:orderable_types].
#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.optionSome (.varRef "x"))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.listNil (.struct "Point"), .lam [("p", .struct "Point")] (.varRef "p")]).infer
      types ctx ==
    none

-- The element type need not be orderable.
#guard
  (Expression.prim (.builtin .listSortOn) []
      [.listNil (.fn [.int] .int), .lam [("g", .fn [.int] .int)] (.intLit 0)]).infer
      types ctx ==
    some (.list (.fn [.int] .int))

-- sortBy keeps the list type; the comparison has type `(t, t) -> bool`.
#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .int), ("b", .int)] (.le (.varRef "a") (.varRef "b"))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("x", .int)] (.boolLit true)]).infer types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .string), ("b", .string)] (.boolLit true)]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .int), ("b", .int)] (.plus (.varRef "a") (.varRef "b"))]).infer
      types ctx ==
    none

-- The element type need not be orderable.
#guard
  (Expression.prim (.builtin .listSortBy) []
      [.listNil (.fn [.int] .int),
       .lam [("g", .fn [.int] .int), ("h", .fn [.int] .int)] (.boolLit true)]).infer
      types ctx ==
    some (.list (.fn [.int] .int))

-- filter keeps the list type; the predicate has type `(t) -> bool`.
#guard
  (Expression.prim (.builtin .listFilter) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listFilter) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

-- The element type need not be orderable.
#guard
  (Expression.prim (.builtin .listFilter) []
      [.listNil (.fn [.int] .int), .lam [("g", .fn [.int] .int)] (.boolLit true)]).infer
      types ctx ==
    some (.list (.fn [.int] .int))

-- A search's predicate has type `(t) -> bool`; the result is `option int`.
#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).infer
      types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).infer types ctx ==
    none

-- Lambdas and application.
#guard (Expression.lam [("x", .int)] (.varRef "x")).infer types ctx == some (.fn [.int] .int)

#guard (Expression.lam [("x", .string)] (.plus (.varRef "x") (.intLit 1))).infer types ctx == none

-- Parameters shadow the enclosing context.
#guard
  (Expression.lam [("n", .string)] (.varRef "n")).infer types ctx == some (.fn [.string] .string)

#guard
  (Expression.lam [("x", .int), ("x", .string)] (.varRef "x")).infer types ctx ==
    some (.fn [.int, .string] .int)

#guard (Expression.app (.varRef "f") [.intLit 1, .stringLit "a"]).infer types ctx == some .int

#guard (Expression.app (.varRef "f") [.stringLit "a", .intLit 1]).infer types ctx == none

#guard (Expression.app (.varRef "n") [.intLit 1]).infer types ctx == none

-- [ref:no_partial_application]
#guard (Expression.app (.varRef "f") [.intLit 1]).infer types ctx == none

#guard (Expression.app (.varRef "f") [.intLit 1, .stringLit "a", .intLit 2]).infer types ctx == none

#guard
  (Expression.app (.lam [("x", .int)] (.lam [("y", .string)] (.varRef "x"))) [.intLit 1]).infer
      types ctx ==
    some (.fn [.string] .int)

-- let.
#guard
  (Expression.let_ "x" (.intLit 1) (.plus (.varRef "x") (.intLit 2))).infer types ctx == some .int

-- `let_` is not recursive.
#guard (Expression.let_ "x" (.varRef "x") (.varRef "x")).infer types ctx == none

#guard
  (Expression.let_ "n" (.plus (.varRef "n") (.intLit 1)) (.varRef "n")).infer types ctx == some .int

#guard
  (Expression.let_ "x" (.intLit 1) (.let_ "x" (.stringLit "a") (.varRef "x"))).infer types ctx ==
    some .string

/-! ### Booleans and conditionals -/

#guard (Expression.boolLit true).infer types ctx == some .bool

#guard (Expression.ite (.varRef "flag") (.intLit 1) (.intLit 2)).infer types ctx == some .int

#guard (Expression.ite (.varRef "flag") (.intLit 1) (.stringLit "a")).infer types ctx == none

-- Both branches are checked whatever the literal condition.
#guard (Expression.ite (.boolLit true) (.intLit 1) (.stringLit "a")).infer types ctx == none

-- No truthiness.
#guard (Expression.ite (.intLit 1) (.intLit 1) (.intLit 2)).infer types ctx == none

-- `&&` and `||` type identically, so each case below covers both.
#guard (Expression.boolAnd (.varRef "flag") (.varRef "flag")).infer types ctx == some .bool

#guard (Expression.boolAnd (.intLit 1) (.boolLit true)).infer types ctx == none

-- An ill-typed operand is an error even if short-circuiting would skip it.
#guard (Expression.boolAnd (.boolLit false) (.varRef "nope")).infer types ctx == none

-- `not`.
#guard (Expression.boolNot (.varRef "flag")).infer types ctx == some .bool

#guard (Expression.boolNot (.intLit 1)).infer types ctx == none

/-! ### Equality

`Ty.comparable` [ref:comparable_types], then `equals`. -/

#guard Ty.comparable types .int

#guard !Ty.comparable types (.fn [.int] .int)

-- Opaque values are not comparable, even nested.
#guard !Ty.comparable types .opaque

#guard !Ty.comparable types (.option .opaque)

#guard (Expression.equals (.varRef "o") (.varRef "o")).infer types [("o", .opaque)] == none

-- But they can be bound and passed along.
#guard (Expression.app (.lam [("x", .opaque)] (.optionSome (.varRef "x"))) [.varRef "o"]).infer
  types [("o", .opaque)] == some (.option .opaque)

#guard !Ty.comparable types (.list (.fn [.int] .int))

-- Declared types are walked: `Holder` reaches a function type through `WithFn`.
#guard Ty.comparable types (.struct "Point")

#guard !Ty.comparable types (.struct "WithFn")

#guard !Ty.comparable types (.ind "Holder")

-- [ref:struct_duplicate_field_not_comparable]
#guard !Ty.comparable { ss := Structs.ofDecls [{ name := "Dup", fields := [("x", .int), ("x", .int)] }] }
  (.struct "Dup")

-- Recursive types are comparable.
#guard Ty.comparable types (.ind "Tree")

-- Undeclared names are not comparable.
#guard !Ty.comparable types (.struct "Nope")

/-! `TypeDecls.budget` at its boundary: a chain as long as the table, and cycles. -/

/-- A chain of four structs ending in a function: the longest acyclic path in a table of four. -/
private def chain : TypeDecls :=
  {
    ss :=
      Structs.ofDecls
        [{ name := "C1", fields := [("n", .struct "C2")] },
          { name := "C2", fields := [("n", .struct "C3")] },
          { name := "C3", fields := [("n", .struct "C4")] },
          { name := "C4", fields := [("step", .fn [.int] .int)] }] }

#guard !Ty.comparable chain (.struct "C1")

/-- The chain ending in an undeclared name: one step longer, since the name must be reached for
its lookup to fail. -/
private def chainMissing : TypeDecls :=
  {
    ss :=
      Structs.ofDecls
        [{ name := "C1", fields := [("n", .struct "C2")] },
          { name := "C2", fields := [("n", .struct "C3")] },
          { name := "C3", fields := [("n", .struct "C4")] },
          { name := "C4", fields := [("n", .struct "Missing")] }] }

#guard !Ty.comparable chainMissing (.struct "C1")

/-- Two mutually recursive structs (comparable), and a self-recursive one with a function field
(not comparable: the function is found before the cycle). -/
private def cycles : TypeDecls :=
  {
    ss :=
      Structs.ofDecls
        [{ name := "A", fields := [("b", .struct "B")] },
          { name := "B", fields := [("a", .struct "A"), ("n", .int)] },
          { name := "R", fields := [("r", .struct "R"), ("step", .fn [] .int)] }] }

#guard Ty.comparable cycles (.struct "A")

#guard !Ty.comparable cycles (.struct "R")

-- `equals`.
#guard (Expression.equals (.intLit 1) (.intLit 2)).infer types ctx == some .bool

#guard (Expression.equals (.varRef "p") (.varRef "p")).infer types ctx == some .bool

#guard (Expression.equals (.intLit 1) (.stringLit "a")).infer types ctx == none

#guard (Expression.equals (.varRef "f") (.varRef "f")).infer types ctx == none

/-! ### Ordering

`Ty.orderable` [ref:orderable_types], then `lt` and `le`, which type identically. -/

#guard Ty.orderable .int

#guard !Ty.orderable .bool

#guard !Ty.orderable (.hashmap .string .int)

#guard Ty.orderable (.option .int)

#guard Ty.orderable (.list .int)

#guard Ty.orderable (.tuple [.string, .int])

#guard !Ty.orderable (.option .bool)

#guard !Ty.orderable (.tuple [.string, .bool])

-- No declared type is ordered, even `Point` (two `int`s).
#guard !Ty.orderable (.struct "Point")

#guard (Expression.lt (.intLit 1) (.intLit 2)).infer types ctx == some .bool

#guard (Expression.le (.intLit 1) (.intLit 2)).infer types ctx == some .bool

#guard (Expression.lt (.intLit 1) (.stringLit "a")).infer types ctx == none

-- Some comparable types are not orderable.
#guard (Expression.lt (.varRef "flag") (.boolLit true)).infer types ctx == none

#guard (Expression.le (.varRef "p") (.varRef "p")).infer types ctx == none

-- Checking agrees with inference.
#guard ((Expression.listNil .int).check types ctx (.list .int)).isOk

#guard !((Expression.listNil .int).check types ctx .int).isOk

/-- `fun (x : int) (y : int) => x + (y - 1)` -/
private def addPred : FuncDecl where
  docstring := "Add `x` to one less than `y`."
  name := "add-pred"
  parameters := [("x", .int), ("y", .int)]
  body := .plus (.varRef "x") (.minus (.varRef "y") (.intLit 1))
  resultType := .int

#guard (addPred.check {} []).isOk

#guard !(({ addPred with resultType := .list .int } : FuncDecl).check {} []).isOk

-- The body sees only the parameters.
#guard !(({ addPred with parameters := [("x", .int)] } : FuncDecl).check {} []).isOk

/-- `fun (s : string) => ["!", s]` -/
private def bang : FuncDecl where
  docstring := "Put `s` after an exclamation mark."
  name := "bang"
  parameters := [("s", .string)]
  body := .listCons (.stringLit "!") (.listCons (.varRef "s") (.listNil .string))
  resultType := .list .string

#guard (bang.check {} []).isOk

/-- `fun (g : (int) -> int) (x : int) => g(x)` -/
private def applyTo : FuncDecl where
  docstring := "Call `g` on `x`."
  name := "apply-to"
  parameters := [("g", .fn [.int] .int), ("x", .int)]
  body := .app (.varRef "g") [.varRef "x"]
  resultType := .int

#guard (applyTo.check {} []).isOk

/-! ### Structs -/

/-- Same fields as `point`, but not in `types`; used to test nominality. -/
private def pair : StructDecl where
  name := "Pair"
  fields := [("x", .int), ("y", .int)]

-- Struct types are nominal.
#guard (Expression.listCons (.varRef "p") (.listNil (.struct "Pair"))).infer types ctx == none

#guard
  (Expression.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)]).infer types ctx ==
    some (.struct "Point")

-- Fields may be given in any order.
#guard
  (Expression.structNew "Point" [("y", .intLit 2), ("x", .intLit 1)]).infer types ctx ==
    some (.struct "Point")

-- Field types are matched by name, not position.
#guard
  (Expression.structNew "Box"
          [("items", .stringLit "b"), ("label", .varRef "xs"), ("origin", .varRef "p")]).infer
      types ctx ==
    none

#guard (Expression.structNew "Point" [("x", .intLit 1)]).infer types ctx == none

#guard
  (Expression.structNew "Point" [("x", .intLit 1), ("y", .intLit 2), ("z", .intLit 3)]).infer types
      ctx ==
    none

#guard (Expression.structNew "Point" [("x", .intLit 1), ("x", .intLit 2)]).infer types ctx == none

#guard
  (Expression.structNew "Point" [("x", .intLit 1), ("y", .stringLit "a")]).infer types ctx == none

#guard (Expression.structNew "Pair" [("x", .intLit 1), ("y", .intLit 2)]).infer types ctx == none

-- `structGet`.
#guard (Expression.structGet (.varRef "p") "x").infer types ctx == some .int

#guard (Expression.structGet (.varRef "p") "z").infer types ctx == none

#guard (Expression.structGet (.varRef "n") "x").infer types ctx == none

-- `structUpdate`, fields in any order.
#guard
  (Expression.structUpdate (.varRef "p") [("x", .intLit 1)]).infer types ctx ==
    some (.struct "Point")

#guard
  (Expression.structUpdate (.varRef "p") [("y", .intLit 2), ("x", .intLit 1)]).infer types ctx ==
    some (.struct "Point")

-- Only declared fields at declared types, and at least one.
#guard (Expression.structUpdate (.varRef "p") []).infer types ctx == none

#guard (Expression.structUpdate (.varRef "p") [("z", .intLit 1)]).infer types ctx == none

#guard (Expression.structUpdate (.varRef "p") [("x", .stringLit "a")]).infer types ctx == none

#guard (Expression.structUpdate (.varRef "n") [("x", .intLit 1)]).infer types ctx == none

/-- `fun (p : Point) => new Point { x = p.y, y = p.x }` -/
private def swap : FuncDecl where
  docstring := "Swap `p`'s coordinates."
  name := "swap"
  parameters := [("p", .struct "Point")]
  body :=
    .structNew "Point" [("x", .structGet (.varRef "p") "y"), ("y", .structGet (.varRef "p") "x")]
  resultType := .struct "Point"

-- Needs the struct table.
#guard (swap.check types []).isOk

#guard !(swap.check {} []).isOk

/-! ### Distinct field names

[ref:struct_field_names_unique] Only `Program.check` enforces this, so `Expression.infer` still
accepts expressions over `twoXs`. -/

example : point.FieldNamesUnique := by decide

example : box.fields.lookup "items" = some (.list .int) :=
  box.lookup_field_self (by simp [StructDecl.FieldNamesUnique, box]) (by simp [box])

/-- Two fields named `x`. -/
private def twoXs : StructDecl where
  name := "TwoXs"
  fields := [("x", .int), ("x", .string)]

example : ¬twoXs.FieldNamesUnique := by decide

private def twoXTypes : TypeDecls :=
  { ss := Structs.ofDecls [twoXs] }

-- `structNew` must give `x` twice, both at `int`: lookup resolves to the first.
#guard (Expression.structNew "TwoXs" [("x", .intLit 1)]).infer twoXTypes [] == none

#guard
  (Expression.structNew "TwoXs" [("x", .intLit 1), ("x", .intLit 2)]).infer twoXTypes [] ==
    some (.struct "TwoXs")

#guard
  (Expression.structNew "TwoXs" [("x", .intLit 1), ("x", .stringLit "a")]).infer twoXTypes [] ==
    none

-- The second (`string`) field is unreachable.
#guard
  (Expression.structGet (.varRef "t") "x").infer twoXTypes [("t", .struct "TwoXs")] == some .int

#guard
  (Expression.structUpdate (.varRef "t") [("x", .stringLit "a")]).infer twoXTypes
      [("t", .struct "TwoXs")] ==
    none

#guard
  (Expression.structUpdate (.varRef "t") [("x", .intLit 1)]).infer twoXTypes
      [("t", .struct "TwoXs")] ==
    some (.struct "TwoXs")

/-! ### Inductive types -/

/-- Same constructors as `color`, but not in `types`; used to test nominality. -/
private def hue : InductiveDecl where
  name := "Hue"
  constructors := [("Red", []), ("Green", []), ("Blue", [])]

#guard (Expression.listCons (.varRef "c") (.listNil (.ind "Hue"))).infer types ctx == none

#guard (Expression.indNew "Color" "Red" []).infer types ctx == some (.ind "Color")

#guard (Expression.indNew "Shape" "Circle" [.intLit 1]).infer types ctx == some (.ind "Shape")

#guard (Expression.indNew "Color" "Red" [.intLit 1]).infer types ctx == none

#guard (Expression.indNew "Shape" "Circle" [.stringLit "a"]).infer types ctx == none

-- Inductive types are nominal.
#guard (Expression.indNew "Shape" "Red" []).infer types ctx == none

#guard (Expression.indNew "Color" "Purple" []).infer types ctx == none

#guard (Expression.indNew "Hue" "Red" []).infer types ctx == none

-- Recursive constructors.
#guard
  (Expression.indNew "Tree" "Node" [.varRef "t", .indNew "Tree" "Leaf" [.intLit 1]]).infer types
      ctx ==
    some (.ind "Tree")

-- `indMatch`.
#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Green", [], .intLit 1), ("Blue", [], .intLit 2)]).infer
      types ctx ==
    some .int

#guard
  (Expression.indMatch (.varRef "sh")
          [("Circle", ["r"], .varRef "r"), ("Rect", ["w", "h"], .plus (.varRef "w") (.varRef "h")),
            ("At", ["q"], .structGet (.varRef "q") "x")]).infer
      types ctx ==
    some .int

-- Alternatives may be in any order.
#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Blue", [], .intLit 2), ("Green", [], .intLit 1)]).infer
      types ctx ==
    some .int

-- Bindings are typed by constructor name, not position.
#guard
  (Expression.indMatch (.varRef "sh")
          [("Rect", ["w", "h"], .plus (.varRef "w") (.varRef "h")),
            ("At", ["q"], .structGet (.varRef "q") "x"), ("Circle", ["r"], .varRef "r")]).infer
      types ctx ==
    some .int

#guard
  (Expression.indMatch (.varRef "sh")
          [("Rect", ["w", "h"], .varRef "w"), ("At", ["q"], .intLit 0),
            ("Circle", ["r", "r'"], .varRef "r")]).infer
      types ctx ==
    none

-- Must be exhaustive, without duplicates or unknown constructors.
#guard (Expression.indMatch (.varRef "c") [("Red", [], .intLit 0)]).infer types ctx == none

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Red", [], .intLit 1), ("Blue", [], .intLit 2)]).infer
      types ctx ==
    none

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Green", [], .intLit 1), ("Blue", [], .intLit 2),
            ("Purple", [], .intLit 3)]).infer
      types ctx ==
    none

-- Bindings are scoped to their alternative and shadow the context.
#guard
  (Expression.indMatch (.varRef "sh")
          [("Circle", ["r"], .intLit 0), ("Rect", ["w", "h"], .varRef "r"),
            ("At", ["q"], .intLit 0)]).infer
      types ctx ==
    none

#guard
  (Expression.indMatch (.varRef "sh")
          [("Circle", ["n"], .plus (.varRef "n") (.varRef "n")), ("Rect", ["w", "h"], .varRef "w"),
            ("At", ["q"], .intLit 0)]).infer
      types ctx ==
    some .int

#guard (Expression.indMatch (.varRef "n") [("Red", [], .intLit 0)]).infer types ctx == none

/-- `fun (s : Shape) => match s with | Circle(r) => r + r | Rect(w, h) => w + h | At(q) => q.x` -/
private def size : FuncDecl where
  docstring := "How big `s` is, for a rough enough notion of size."
  name := "size"
  parameters := [("s", .ind "Shape")]
  body :=
    .indMatch (.varRef "s")
      [("Circle", ["r"], .plus (.varRef "r") (.varRef "r")),
        ("Rect", ["w", "h"], .plus (.varRef "w") (.varRef "h")),
        ("At", ["q"], .structGet (.varRef "q") "x")]
  resultType := .int

-- `size` needs both the inductive and struct tables (`At` carries a `Point`).
#guard (size.check types []).isOk

#guard !(size.check {} []).isOk

#guard !(size.check { is := Inductives.ofDecls [color, shape, tree] } []).isOk

/-! ### Distinct constructor names

[ref:inductive_constructor_names_unique] Expression inference does not enforce this, so expressions
over `twoReds` still check. -/

example : color.CtorNamesUnique := by decide

example : shape.constructors.lookup "Rect" = some [.int, .int] :=
  shape.lookup_ctor_self (by simp [InductiveDecl.CtorNamesUnique, shape]) (by simp [shape])

/-- Two constructors named `Red`. -/
private def twoReds : InductiveDecl where
  name := "TwoReds"
  constructors := [("Red", []), ("Red", [.int])]

example : ¬twoReds.CtorNamesUnique := by decide

private def twoRedTypes : TypeDecls :=
  { is := Inductives.ofDecls [twoReds] }

-- The second `Red` is unreachable: `List.lookup` finds the first.
#guard (Expression.indNew "TwoReds" "Red" []).infer twoRedTypes [] == some (.ind "TwoReds")

#guard (Expression.indNew "TwoReds" "Red" [.intLit 1]).infer twoRedTypes [] == none

-- But exhaustiveness still demands a second, dead `Red` alternative.
#guard
  (Expression.indMatch (.indNew "TwoReds" "Red" []) [("Red", [], .intLit 0)]).infer twoRedTypes
      [] ==
    none

#guard
  (Expression.indMatch (.indNew "TwoReds" "Red" [])
          [("Red", [], .intLit 0), ("Red", [], .intLit 1)]).infer
      twoRedTypes [] ==
    some .int

#guard
  (Expression.indMatch (.indNew "TwoReds" "Red" [])
          [("Red", [], .intLit 0), ("Red", ["n"], .varRef "n")]).infer
      twoRedTypes [] ==
    none

example {alts : List (CtorName × List String × Expression)}
    (h : Expression.altsExhaustive shape.constructors alts = true) : (alts.map Prod.fst).Nodup :=
  Expression.alts_nodup_of_altsExhaustive (by decide) h

/-! ### Options -/

#guard (Expression.optionNone .int).infer types ctx == some (.option .int)

-- Annotations are not checked against the table [ref:annotations_unchecked].
#guard (Expression.optionNone (.struct "Nope")).infer types ctx == some (.option (.struct "Nope"))

#guard (Expression.optionSome (.intLit 1)).infer types ctx == some (.option .int)

#guard !Ty.comparable types (.option (.fn [.int] .int))

#guard (Expression.equals (.varRef "o") (.optionNone .int)).infer types ctx == some .bool

#guard (Expression.equals (.varRef "o") (.optionSome (.stringLit "a"))).infer types ctx == none

-- Option match.
#guard
  (Expression.optionMatch (.varRef "o") (.intLit 0) "x" (.varRef "x")).infer types ctx == some .int

#guard
  (Expression.optionMatch (.varRef "o") (.varRef "x") "x" (.varRef "x")).infer types ctx == none

-- The binding shadows only in the `some` case; the `none` case sees the outer `n`.
#guard
  (Expression.optionMatch (.optionSome (.stringLit "a")) (.stringLit "b") "n" (.varRef "n")).infer
      types ctx ==
    some .string

#guard
  (Expression.optionMatch (.optionSome (.stringLit "a")) (.varRef "n") "n" (.varRef "n")).infer
      types ctx ==
    none

#guard
  (Expression.optionMatch (.varRef "o") (.intLit 0) "x" (.stringLit "a")).infer types ctx == none

#guard (Expression.optionMatch (.varRef "n") (.intLit 0) "x" (.varRef "x")).infer types ctx == none

/-- `fun (o : option int) => match o with | none => 0 | some(x) => x + 1` -/
private def succOr : FuncDecl where
  docstring := "One more than what `o` holds, and `0` when it holds nothing."
  name := "succ-or"
  parameters := [("o", .option .int)]
  body := .optionMatch (.varRef "o") (.intLit 0) "x" (.plus (.varRef "x") (.intLit 1))
  resultType := .int

-- Needs no type declarations.
#guard (succOr.check {} []).isOk

/-! ### Excepts -/

-- `ok`'s annotation is the error type.
#guard (Expression.exceptOk .string (.intLit 1)).infer types ctx == some (.except .string .int)

-- `error`'s annotation is the success type.
#guard
  (Expression.exceptError .int (.stringLit "no")).infer types ctx == some (.except .string .int)

-- [ref:annotations_unchecked]
#guard
  (Expression.exceptOk (.struct "Nope") (.intLit 1)).infer types ctx ==
    some (.except (.struct "Nope") .int)

-- Except match.
#guard
  (Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.varRef "x")).infer types ctx ==
    some .int

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.varRef "e") "x" (.stringLit "a")).infer types ctx ==
    some .string

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.varRef "e")).infer types ctx == none

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.varRef "x") "x" (.varRef "x")).infer types ctx == none

#guard
  (Expression.exceptMatch (.varRef "r") "n" (.varRef "n") "x" (.varRef "x")).infer types ctx ==
    none

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.stringLit "a")).infer types ctx ==
    none

#guard
  (Expression.exceptMatch (.varRef "o") "e" (.intLit 0) "x" (.varRef "x")).infer types ctx == none

-- Comparable when both halves are.
#guard Ty.comparable types (.except .string .int)

#guard !Ty.comparable types (.except (.fn [.int] .int) .int)

#guard (Expression.equals (.varRef "r") (.exceptOk .string (.intLit 1))).infer types ctx == some .bool

-- Never orderable (`Ty.orderable_except`).
#guard !Ty.orderable (.except .string .int)

#guard (Expression.le (.varRef "r") (.varRef "r")).infer types ctx == none

/-- `fun (r : except string int) => match r with | error(e) => 0 | ok(x) => x + 1` -/
private def succOrFail : FuncDecl where
  docstring := "One more than what `r` holds, and `0` when it failed."
  name := "succ-or-fail"
  parameters := [("r", .except .string .int)]
  body := .exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.plus (.varRef "x") (.intLit 1))
  resultType := .int

-- Needs no type declarations.
#guard (succOrFail.check {} []).isOk

/-! ### Hashmaps

Every hashmap form requires a comparable key type, since lookups compare keys.  Value types are
unconstrained.  `mbad` in `ctx` has a function-typed key. -/

#guard (Expression.prim (.builtin .hashmapEmpty) [.string, .int]
    []).infer types ctx == some (.hashmap .string .int)

-- The key type must be comparable, including through declarations.
#guard (Expression.prim (.builtin .hashmapEmpty) [(.fn [.int] .int), .int] []).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapEmpty) [(.struct "WithFn"), .int]
    []).infer types ctx == none

-- The value type need not be.
#guard
  (Expression.prim (.builtin .hashmapEmpty) [.string, (.fn [.int] .int)] []).infer types ctx ==
    some (.hashmap .string (.fn [.int] .int))

-- [ref:annotations_unchecked]
#guard
  (Expression.prim (.builtin .hashmapEmpty) [.string, (.struct "Nope")] []).infer types ctx ==
    some (.hashmap .string (.struct "Nope"))

-- [ref:hashmap_not_comparable]
#guard !Ty.comparable types (.hashmap .string .int)

#guard (Expression.equals (.varRef "m") (.varRef "m")).infer types ctx == none

-- put.
#guard
  (Expression.prim (.builtin .hashmapPut) []
      [.varRef "m", .stringLit "a", .intLit 1]).infer types ctx ==
    some (.hashmap .string .int)

#guard (Expression.prim (.builtin .hashmapPut) []
    [.varRef "m", .intLit 1, .intLit 1]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapPut) []
    [.varRef "m", .varRef "s", .varRef "s"]).infer types ctx == none

-- get returns an option.
#guard (Expression.prim (.builtin .hashmapGet) []
    [.varRef "m", .stringLit "a"]).infer types ctx == some (.option .int)

#guard (Expression.prim (.builtin .hashmapGet) [] [.varRef "m", .intLit 1]).infer types ctx == none

-- `put` and `get` also check the key type, since a map can arrive via a parameter rather than
-- `hashmapEmpty`.
#guard
  (Expression.prim (.builtin .hashmapPut) []
      [.varRef "mbad", .lam [("x", .int)] (.varRef "x"), .intLit 1]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .hashmapGet) []
      [.varRef "mbad", .lam [("x", .int)] (.varRef "x")]).infer types ctx ==
    none

-- Hashmap map: the function takes `(key, value)`; its result is the new value type.
#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("k", .string), ("v", .int)] (.varRef "v")]).infer
      types ctx ==
    some (.hashmap .string .int)

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("k", .string), ("v", .int)] (.varRef "k")]).infer
      types ctx ==
    some (.hashmap .string .string)

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("v", .int), ("k", .string)] (.varRef "v")]).infer
      types ctx ==
    none

-- The key type is checked even though mapping compares no keys.
#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "mbad", .lam [("k", .fn [.int] .int), ("v", .int)] (.varRef "v")]).infer
      types ctx ==
    none

-- Tuples are comparable when all components are.
#guard Ty.comparable types (.tuple [.string, .int])

#guard !Ty.comparable types (.tuple [.string, .fn [.int] .int])

-- `toList` gives a list of `(key, value)` tuples.
#guard
  (Expression.prim (.builtin .hashmapToList) []
      [.varRef "m"]).infer types ctx == some (.list (.tuple [.string, .int]))

-- The key type is checked even though converting compares nothing.
#guard (Expression.prim (.builtin .hashmapToList) [] [.varRef "mbad"]).infer types ctx == none

-- The resulting list is comparable when the key and value types are.
#guard
  (Expression.equals (.prim (.builtin .hashmapToList) []
      [.varRef "m"]) (.listNil (.tuple [.string, .int]))).infer types
      ctx ==
    some .bool

#guard
  (Expression.equals (.prim (.builtin .hashmapToList) [] [.varRef "mfn"])
          (.listNil (.tuple [.string, .fn [.int] .int]))).infer
      types ctx ==
    none

/-- `fun (m : hashmap string int) => toList m == [: tuple(string, int)]` -/
private def isEmpty : FuncDecl where
  docstring := "Whether `m` binds nothing."
  name := "is-empty"
  parameters := [("m", .hashmap .string .int)]
  body := .equals (.prim (.builtin .hashmapToList) []
      [.varRef "m"]) (.listNil (.tuple [.string, .int]))
  resultType := .bool

-- Comparing maps requires converting to lists first.
#guard (isEmpty.check {} []).isOk

#guard
  !(({ isEmpty with body := Expression.equals (.varRef "m") (.prim (.builtin .hashmapEmpty) [.string, .int] []) } :
            FuncDecl).check
        {} []).isOk

/-! ## The tuple forms -/

#guard
  (Expression.tupleNew [.stringLit "a", .intLit 1]).infer types ctx == some (.tuple [.string, .int])

-- Components need not be comparable.
#guard
  (Expression.tupleNew [.varRef "s", .lam [("x", .int)] (.varRef "x")]).infer types ctx ==
    some (.tuple [.string, .fn [.int] .int])

-- `tupleGet`.
#guard (Expression.tupleGet (.varRef "tu") 0).infer types ctx == some .string

#guard (Expression.tupleGet (.varRef "tu") 1).infer types ctx == some .int

-- Out-of-range indices are type errors.
#guard (Expression.tupleGet (.varRef "tu") 2).infer types ctx == none

#guard (Expression.tupleGet (.varRef "tue") 0).infer types ctx == none

-- The operand must be a tuple, not a list.
#guard (Expression.tupleGet (.varRef "xs") 0).infer types ctx == none

-- A pair holding a hashmap is not comparable; `toList`'s pairs are.
#guard
  (Expression.equals (.tupleNew [.varRef "m"]) (.tupleNew [.varRef "m"])).infer types ctx == none

#guard
  (Expression.equals (.prim (.builtin .hashmapToList) [] [.varRef "m"])
          (.listCons (.tupleNew [.varRef "s", .varRef "n"]) (.listNil (.tuple [.string, .int])))).infer
      types ctx ==
    some .bool

/-! ## Unreachable branches -/

-- Any annotation is accepted.
#guard (Expression.unreachable .int "nope").infer types ctx == some .int

#guard (Expression.unreachable (.struct "Nope") "nope").infer types ctx == some (.struct "Nope")

-- On a branch, the annotation must match the other branches.
#guard
  (Expression.ite (.varRef "flag") (.varRef "n") (.unreachable .int "nope")).infer types ctx ==
    some .int

#guard
  (Expression.ite (.varRef "flag") (.varRef "s") (.unreachable .int "nope")).infer types ctx == none

/-- The `else` is where the subtraction would go negative. -/
private def pred : FuncDecl where
  docstring := ""
  name := "pred"
  parameters := [("n", .int)]
  body :=
    .ite (.lt (.intLit 0) (.varRef "n")) (.minus (.varRef "n") (.intLit 1))
      (.unreachable .int "n is positive")
  resultType := .int

#guard (pred.check {} []).isOk

/-! ### Messages

A message names the innermost failing rule [ref:infer_innermost_error], prefixed by the path
(field, alternative, declaration) to it. -/

/-- The error message, or `"ok"`. -/
private def message (r : Except String Unit) : String :=
  match r with
  | .ok _ => "ok"
  | .error m => m

#guard
  message ((Expression.varRef "nope").check types ctx .int) ==
    "no variable named 'nope' is in scope"

#guard
  message ((Expression.plus (.varRef "s") (.intLit 1)).check types ctx .int) ==
    "the left operand of `+` has type string where int was expected"

#guard
  message ((Expression.ite (.varRef "n") (.intLit 1) (.intLit 2)).check types ctx .int) ==
    "the condition of an `if` has type int where bool was expected"

#guard
  message ((Expression.ite (.varRef "flag") (.intLit 1) (.varRef "s")).check types ctx .int) ==
    "the `else` branch of an `if` has type string where int was expected"

-- Reported by `Expression.check` itself.
#guard
  message ((Expression.intLit 1).check types ctx .string) ==
    "this expression has type int where string was expected"

-- Arity and argument mismatches are reported differently.
#guard
  message ((Expression.app (.varRef "f") [.intLit 1]).check types ctx .int) ==
    "this call takes 2 argument(s), but was given 1"

#guard
  message ((Expression.app (.varRef "f") [.intLit 1, .intLit 2]).check types ctx .int) ==
    "argument 2 of this call has type int where string was expected"

#guard
  message ((Expression.app (.varRef "n") [.intLit 1]).check types ctx .int) ==
    "a call needs a function, but what is applied here has type int"

-- Primitive messages show the scheme's parameter type with already-matched variables substituted.
#guard
  message ((Expression.prim (.builtin .listLength) [] [.varRef "n"]).check types ctx .int) ==
    "operand 1 of `List.length` has type int where list 'a was expected"

#guard
  message
      ((Expression.prim (.builtin .listMap) []
          [.varRef "xs", .lam [("x", .string)] (.varRef "x")]).check types ctx
        (.list .string)) ==
    "operand 2 of `List.map` has type (string) -> string where (int) -> 'b was expected"

#guard
  message
      ((Expression.prim (.builtin .listFlatMap) []
          [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).check types ctx
        (.list .int)) ==
    "operand 2 of `List.flatMap` has type (int) -> int where (int) -> list 'b was expected"

#guard
  message
      ((Expression.prim (.builtin .listSortOn) []
          [.varRef "xs", .lam [("x", .int)] (.varRef "c")]).check types ctx
        (.list .int)) ==
    "`List.sortOn` needs values of inductive Color to be ordered, but they cannot be"

#guard
  message
      ((Expression.prim (.builtin .listSortBy) []
          [.varRef "xs", .lam [("x", .int)] (.boolLit true)]).check types ctx
        (.list .int)) ==
    "operand 2 of `List.sortBy` has type (int) -> bool where (int, int) -> bool was expected"

#guard
  message ((Expression.prim (.builtin .hashmapGet) []
      [.varRef "n", .stringLit "k"]).check types ctx (.option .int)) ==
    "operand 1 of `Map.get?` has type int where hashmap 'a 'b was expected"

#guard
  message ((Expression.tupleGet (.varRef "tu") 5).check types ctx .int) ==
    "a tuple of type tuple(string, int) has no element at index 5"

#guard
  message
      ((Expression.structNew "Pointe" [("x", .intLit 1), ("y", .intLit 2)]).check types ctx
        (.struct "Pointe")) ==
    "no struct named 'Pointe' is declared"

#guard
  message ((Expression.structNew "Point" [("x", .intLit 1)]).check types ctx (.struct "Point")) ==
    "struct 'Point' is missing field 'y'"

#guard
  message
      ((Expression.structNew "Point" [("x", .intLit 1), ("y", .stringLit "a")]).check types ctx
        (.struct "Point")) ==
    "field 'y' of struct 'Point' has type int, but was given string"

#guard
  message
      ((Expression.structNew "Point" [("x", .intLit 1), ("z", .intLit 2)]).check types ctx
        (.struct "Point")) ==
    "struct 'Point' has no field named 'z'"

#guard
  message ((Expression.structGet (.varRef "p") "z").check types ctx .int) ==
    "struct 'Point' has no field named 'z'"

#guard
  message ((Expression.structGet (.varRef "n") "x").check types ctx .int) ==
    "a field read needs a struct, but what is read here has type int"

#guard
  message ((Expression.structUpdate (.varRef "p") []).check types ctx (.struct "Point")) ==
    "a struct update must rebind at least one field of struct 'Point'"

#guard
  message ((Expression.indNew "Shape" "Square" [.intLit 1]).check types ctx (.ind "Shape")) ==
    "inductive 'Shape' has no constructor named 'Square'"

#guard
  message
      ((Expression.indNew "Shape" "Circle" [.intLit 1, .intLit 2]).check types ctx
        (.ind "Shape")) ==
    "constructor 'Circle' of inductive 'Shape' takes 1 argument(s), but was given 2"

#guard
  message ((Expression.indMatch (.varRef "c") [("Red", [], .intLit 0)]).check types ctx .int) ==
    "this match has no alternative for constructor 'Green' of inductive 'Color'"

#guard
  message
      ((Expression.indMatch (.varRef "c")
            [("Red", [], .intLit 0), ("Green", [], .varRef "s"), ("Blue", [], .intLit 1)]).check
        types ctx .int) ==
    "the alternatives of this match have types int, string, int, which differ"

#guard
  message
      ((Expression.indMatch (.varRef "sh")
            [("Circle", ["r", "q"], .varRef "r"), ("Rect", ["w", "h"], .varRef "w"),
              ("At", ["q"], .intLit 0)]).check
        types ctx .int) ==
    "the alternative for 'Circle' binds 2 name(s), but 'Circle' carries 1 value(s)"

#guard
  message ((Expression.indMatch (.varRef "n") [("Red", [], .intLit 0)]).check types ctx .int) ==
    "a match needs a value of an inductive type, but its scrutinee has type int"

#guard
  message ((Expression.equals (.varRef "f") (.varRef "f")).check types ctx .bool) ==
    "values of type (int, string) -> int cannot be compared, so `==` does not apply to them"

#guard
  message ((Expression.lt (.varRef "flag") (.boolLit true)).check types ctx .bool) ==
    "values of type bool cannot be ordered, so `<` does not apply to them"

#guard
  message ((Expression.le (.varRef "p") (.varRef "p")).check types ctx .bool) ==
    "values of type struct Point cannot be ordered, so `<=` does not apply to them"

#guard
  message
      ((Expression.prim (.builtin .hashmapEmpty) [(.fn [.int] .int), .int] []).check types ctx
        (.hashmap (.fn [.int] .int) .int)) ==
    "`Map.empty` needs values of (int) -> int to be compared, but they cannot be"

-- Paths through fields and alternatives.
#guard
  message
      ((Expression.structNew "Point" [("x", .intLit 1), ("y", .varRef "nope")]).check types ctx
        (.struct "Point")) ==
    "in field 'y': no variable named 'nope' is in scope"

#guard
  message
      ((Expression.indMatch (.varRef "c")
            [("Red", [], .varRef "nope"), ("Green", [], .intLit 0), ("Blue", [], .intLit 1)]).check
        types ctx .int) ==
    "in the alternative for 'Red': no variable named 'nope' is in scope"

-- Declarations name themselves; tables and programs report the first failing entry.
#guard
  message (({ addPred with resultType := .list .int } : FuncDecl).check {} []) ==
    "in the body of 'add-pred': this expression has type int where list int was expected"

#guard
  message (Globals.check {} (Globals.ofDecls [{ addPred with resultType := .list .int }, bang])) ==
    "in the body of 'add-pred': this expression has type int where list int was expected"

#guard
  message (({ funcDecls := [{ addPred with resultType := .list .int }] } : Program).check) ==
    "in the body of 'add-pred': this expression has type int where list int was expected"

-- Duplicate field/constructor names are reported before any body is checked.
#guard
  message (({ funcDecls := [addPred], structDecls := [twoXs] } : Program).check) ==
    "struct 'TwoXs' declares the field 'x' twice"

#guard
  message (({ funcDecls := [addPred], inductiveDecls := [twoReds] } : Program).check) ==
    "inductive 'TwoReds' declares the constructor 'Red' twice"

-- `unreachable` has no message of its own; only a type mismatch with its context.
#guard
  message ((Expression.unreachable .int "nope").check types ctx .string) ==
    "this expression has type int where string was expected"

#guard
  message
      ((Expression.ite (.varRef "flag") (.varRef "s") (.unreachable .int "nope")).check types ctx
        .string) ==
    "the `else` branch of an `if` has type int where string was expected"
