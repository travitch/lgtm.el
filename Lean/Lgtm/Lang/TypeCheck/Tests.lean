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

#guard (Expression.varRef "s").infer types ctx == some .string

#guard (Expression.varRef "xs").infer types ctx == some (.list .int)

#guard (Expression.varRef "f").infer types ctx == some (.fn [.int, .string] .int)

#guard (Expression.varRef "nope").infer types ctx == none

#guard (Expression.plus (.varRef "n") (.intLit 1)).infer types ctx == some .int

#guard (Expression.minus (.intLit 1) (.varRef "xs")).infer types ctx == none

-- Arithmetic is on `int`s only.
#guard (Expression.plus (.stringLit "a") (.stringLit "b")).infer types ctx == none

#guard (Expression.plus (.varRef "n") (.stringLit "b")).infer types ctx == none

#guard (Expression.minus (.stringLit "a") (.varRef "n")).infer types ctx == none

-- min/max: two `int`s in, an `int` out.
#guard (Expression.prim (.builtin .intMin) [] [.varRef "n", .intLit 1]).infer types ctx == some .int

#guard (Expression.prim (.builtin .intMax) [] [.varRef "n", .intLit 1]).infer types ctx == some .int

#guard
  (Expression.prim (.builtin .intMin) []
      [.prim (.builtin .intMax) []
          [(.intLit 1), (.intLit 2)], .plus (.varRef "n") (.intLit 3)]).infer types
      ctx ==
    some .int

#guard (Expression.prim (.builtin .intMin) [] [.varRef "s", .intLit 1]).infer types ctx == none

#guard (Expression.prim (.builtin .intMax) [] [.intLit 1, .varRef "xs"]).infer types ctx == none

#guard (Expression.prim (.builtin .intMin) [] [.varRef "nope", .intLit 1]).infer types ctx == none

-- Unlike `lt` and `le`, min/max are not polymorphic.
#guard (Expression.lt (.varRef "s") (.varRef "s")).infer types ctx == some .bool

#guard (Expression.prim (.builtin .intMin) [] [.varRef "s", .varRef "s"]).infer types ctx == none

#guard (Expression.prim (.builtin .intMax) [] [.varRef "xs", .varRef "xs"]).infer types ctx == none

-- Lists.
#guard (Expression.lnil .int).infer types ctx == some (.list .int)

#guard (Expression.lnil (.list .int)).infer types ctx == some (.list (.list .int))

#guard (Expression.lcons (.intLit 1) (.lnil .int)).infer types ctx == some (.list .int)

#guard (Expression.lcons (.intLit 1) (.varRef "xs")).infer types ctx == some (.list .int)

#guard
  (Expression.lcons (.varRef "xs") (.lnil (.list .int))).infer types ctx ==
    some (.list (.list .int))

#guard (Expression.lcons (.intLit 1) (.intLit 2)).infer types ctx == none

#guard (Expression.lcons (.intLit 1) (.lnil (.list .int))).infer types ctx == none

#guard (Expression.lcons (.varRef "xs") (.varRef "xs")).infer types ctx == none

#guard (Expression.lcons (.stringLit "a") (.lnil .string)).infer types ctx == some (.list .string)

#guard (Expression.lcons (.stringLit "a") (.lnil .int)).infer types ctx == none

#guard (Expression.lcons (.intLit 1) (.lnil .string)).infer types ctx == none

#guard (Expression.lcons (.stringLit "a") (.varRef "xs")).infer types ctx == none

#guard
  (Expression.lcons (.lnil .int) (.lnil (.list .int))).infer types ctx == some (.list (.list .int))

#guard (Expression.lcons (.lnil .int) (.lnil .int)).infer types ctx == none

-- List match.
#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "h" "t" (.varRef "h")).infer types ctx ==
    some .int

#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "h" "t" (.prim (.builtin .listLength) []
      [.varRef "t"])).infer types
      ctx ==
    some .int

#guard
  (Expression.listMatch (.varRef "xs") (.varRef "xs") "h" "t" (.varRef "t")).infer types ctx ==
    some (.list .int)

#guard
  (Expression.listMatch (.varRef "xs") (.boolLit false) "h" "t"
          (.equals (.varRef "h") (.intLit 0))).infer
      types ctx ==
    some .bool

#guard
  (Expression.listMatch (.lnil (.struct "Point")) (.intLit 0) "h" "t"
          (.structGet (.varRef "h") "x")).infer
      types ctx ==
    some .int

#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "h" "t" (.varRef "t")).infer types ctx == none

#guard
  (Expression.listMatch (.varRef "xs") (.varRef "xs") "h" "t" (.varRef "h")).infer types ctx == none

#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "h" "t"
          (.plus (.varRef "h") (.stringLit "a"))).infer
      types ctx ==
    none

-- `hd` and `tl` are in scope in the `::` case only.
#guard
  (Expression.listMatch (.varRef "xs") (.varRef "h") "h" "t" (.varRef "h")).infer types ctx == none

#guard
  (Expression.listMatch (.varRef "xs") (.varRef "t") "h" "t" (.varRef "h")).infer types ctx == none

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

#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "h" "t" (.stringLit "a")).infer types ctx == none

#guard
  (Expression.listMatch (.varRef "xs") (.stringLit "a") "h" "t" (.varRef "h")).infer types ctx ==
    none

#guard (Expression.listMatch (.varRef "o") (.intLit 0) "h" "t" (.varRef "h")).infer types ctx == none

#guard (Expression.listMatch (.varRef "m") (.intLit 0) "h" "t" (.intLit 1)).infer types ctx == none

#guard (Expression.listMatch (.varRef "n") (.intLit 0) "h" "t" (.intLit 1)).infer types ctx == none

#guard
  (Expression.listMatch (.varRef "nope") (.intLit 0) "h" "t" (.varRef "h")).infer types ctx == none

#guard
  (Expression.listMatch (.varRef "xs") (.varRef "nope") "h" "t" (.varRef "h")).infer types ctx ==
    none

#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "h" "t" (.varRef "nope")).infer types ctx == none

#guard
  (Expression.listMatch (.varRef "xs") (.intLit 0) "h" "t"
          (.listMatch (.varRef "t") (.varRef "h") "h2" "t2" (.varRef "h2"))).infer
      types ctx ==
    some .int

#guard
  (Expression.plus (.listMatch (.varRef "xs") (.intLit 0) "h" "t" (.varRef "h")) (.intLit 1)).infer
      types ctx ==
    some .int

#guard
  (Expression.listMatch (.prim (.builtin .listReverse) []
      [.varRef "xs"]) (.intLit 0) "h" "t" (.varRef "h")).infer types
      ctx ==
    some .int

-- List indexing returns an option.
#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "xs", .intLit 0]).infer types ctx == some (.option .int)

#guard (Expression.prim (.builtin .listIndex) []
    [.lnil .string, .intLit 0]).infer types ctx == some (.option .string)

#guard
  (Expression.prim (.builtin .listIndex) [] [.lnil (.list .int), .intLit 0]).infer types ctx ==
    some (.option (.list .int))

#guard
  (Expression.prim (.builtin .listIndex) [] [.lnil (.struct "Point"), .intLit 0]).infer types ctx ==
    some (.option (.struct "Point"))

-- Any `int` index is accepted; out of range gives `none` at run time.
#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "xs", .varRef "n"]).infer types ctx == some (.option .int)

#guard
  (Expression.prim (.builtin .listIndex) []
      [.varRef "xs", .plus (.varRef "n") (.intLit 1)]).infer types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listIndex) []
      [.varRef "xs", .prim (.builtin .listLength) [] [.varRef "xs"]]).infer types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listIndex) []
      [.varRef "xs", .minus (.intLit 0) (.intLit 1)]).infer types ctx ==
    some (.option .int)

#guard (Expression.prim (.builtin .listIndex) [] [.varRef "m", .intLit 0]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) [] [.varRef "o", .intLit 0]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) [] [.varRef "n", .intLit 0]).infer types ctx == none

-- Arrays.
#guard (Expression.prim (.builtin .arrayFromList) []
    [.varRef "xs"]).infer types ctx == some (.array .int)

#guard (Expression.prim (.builtin .arrayToList) []
    [.prim (.builtin .arrayFromList) [] [(.varRef "xs")]]).infer types ctx == some (.list .int)

#guard
  (Expression.prim (.builtin .arrayIndex) []
      [.prim (.builtin .arrayFromList) [] [(.varRef "xs")], .intLit 0]).infer types ctx ==
    some (.option .int)

#guard (Expression.prim (.builtin .arrayFromList) []
    [.prim (.builtin .arrayFromList) [] [(.varRef "xs")]]).infer types ctx == none

#guard (Expression.prim (.builtin .arrayToList) [] [.varRef "xs"]).infer types ctx == none

#guard (Expression.prim (.builtin .arrayIndex) [] [.varRef "xs", .intLit 0]).infer types ctx == none

#guard
  (Expression.prim (.builtin .arrayIndex) []
      [.prim (.builtin .arrayFromList) [] [(.varRef "xs")], .stringLit "0"]).infer types ctx == none

-- Arrays are comparable when their elements are, and never ordered.
#guard
  (Expression.equals (.prim (.builtin .arrayFromList) []
      [.varRef "xs"]) (.prim (.builtin .arrayFromList) [] [.lnil .int])).infer types
      ctx ==
    some .bool

#guard
  (Expression.lt (.prim (.builtin .arrayFromList) []
      [.varRef "xs"]) (.prim (.builtin .arrayFromList) [] [.lnil .int])).infer types ctx ==
    none

#guard (Expression.prim (.builtin .listIndex) [] [.varRef "f", .intLit 0]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) [] [.varRef "tu", .intLit 0]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "xs", .stringLit "a"]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "xs", .varRef "s"]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "xs", .boolLit true]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "xs", .varRef "xs"]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) []
    [.lnil .string, .stringLit "a"]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "nope", .intLit 0]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) []
    [.varRef "xs", .varRef "nope"]).infer types ctx == none

#guard (Expression.prim (.builtin .listIndex) []
    [.lcons (.intLit 1) (.lnil .string), .intLit 0]).infer types ctx == none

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

#guard
  (Expression.equals (.prim (.builtin .listIndex) []
      [.varRef "xs", .intLit 0]) (.optionNone .int)).infer types ctx ==
    some .bool

#guard
  (Expression.prim (.builtin .listIndex) []
      [.lcons (.intLit 1) (.lnil .int), .intLit 0]).infer types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listIndex) []
      [.prim (.builtin .listReverse) [] [.varRef "xs"], .intLit 0]).infer types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listIndex) []
      [.prim (.builtin .listMap) []
          [.varRef "xs", .lam [("x", .int)] (.stringLit "a")], .intLit 0]).infer
      types ctx ==
    some (.option .string)

-- reverse.
#guard (Expression.prim (.builtin .listReverse) []
    [.varRef "xs"]).infer types ctx == some (.list .int)

#guard (Expression.prim (.builtin .listReverse) []
    [.lnil .string]).infer types ctx == some (.list .string)

#guard
  (Expression.prim (.builtin .listReverse) []
      [.lcons (.intLit 1) (.lnil .int)]).infer types ctx == some (.list .int)

#guard (Expression.prim (.builtin .listReverse) []
    [.lnil (.list .int)]).infer types ctx == some (.list (.list .int))

#guard (Expression.prim (.builtin .listReverse) [] [.intLit 1]).infer types ctx == none

#guard (Expression.prim (.builtin .listReverse) [] [.stringLit "a"]).infer types ctx == none

#guard (Expression.prim (.builtin .listReverse) [] [.varRef "n"]).infer types ctx == none

#guard (Expression.prim (.builtin .listReverse) [] [.varRef "f"]).infer types ctx == none

#guard (Expression.prim (.builtin .listReverse) [] [.varRef "nope"]).infer types ctx == none

#guard (Expression.prim (.builtin .listReverse) []
    [.lcons (.intLit 1) (.lnil .string)]).infer types ctx == none

#guard (Expression.prim (.builtin .listReverse) []
    [.prim (.builtin .listReverse) [] [.varRef "xs"]]).infer types ctx == some (.list .int)

#guard (Expression.prim (.builtin .listReverse) []
    [.prim (.builtin .listReverse) [] [.intLit 1]]).infer types ctx == none

-- length.
#guard (Expression.prim (.builtin .listLength) [] [.varRef "xs"]).infer types ctx == some .int

#guard (Expression.prim (.builtin .listLength) [] [.lnil .string]).infer types ctx == some .int

#guard (Expression.prim (.builtin .listLength) []
    [.lcons (.intLit 1) (.lnil .int)]).infer types ctx == some .int

#guard (Expression.prim (.builtin .listLength) [] [.lnil (.list .int)]).infer types ctx == some .int

#guard (Expression.prim (.builtin .listLength) [] [.intLit 1]).infer types ctx == none

#guard (Expression.prim (.builtin .listLength) [] [.stringLit "a"]).infer types ctx == none

#guard (Expression.prim (.builtin .listLength) [] [.varRef "n"]).infer types ctx == none

#guard (Expression.prim (.builtin .listLength) [] [.varRef "f"]).infer types ctx == none

#guard (Expression.prim (.builtin .listLength) [] [.varRef "nope"]).infer types ctx == none

#guard (Expression.prim (.builtin .listLength) []
    [.lcons (.intLit 1) (.lnil .string)]).infer types ctx == none

-- Lengths do not nest: the result is not a list.
#guard (Expression.plus (.prim (.builtin .listLength) []
    [.varRef "xs"]) (.intLit 1)).infer types ctx == some .int

#guard (Expression.prim (.builtin .listLength) []
    [.prim (.builtin .listReverse) [] [.varRef "xs"]]).infer types ctx == some .int

#guard (Expression.prim (.builtin .listLength) []
    [.prim (.builtin .listLength) [] [.varRef "xs"]]).infer types ctx == none

-- map: the result element type is the function's result type.
#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).infer types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int)] (.plus (.varRef "x") (.intLit 1))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int)] (.stringLit "a")]).infer types ctx ==
    some (.list .string)

#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int)] (.optionSome (.varRef "x"))]).infer types
      ctx ==
    some (.list (.option .int))

#guard
  (Expression.prim (.builtin .listMap) []
      [.lnil (.struct "Point"), .lam [("p", .struct "Point")] (.structGet (.varRef "p") "x")]).infer
      types ctx ==
    some (.list .int)

-- The function takes exactly one parameter at the element type.
#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .string)] (.varRef "x")]).infer types ctx == none

#guard (Expression.prim (.builtin .listMap) []
    [.varRef "xs", .lam [] (.intLit 1)]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int), ("y", .int)] (.varRef "x")]).infer types
      ctx ==
    none

#guard (Expression.prim (.builtin .listMap) [] [.varRef "xs", .varRef "f"]).infer types ctx == none

#guard (Expression.prim (.builtin .listMap) []
    [.varRef "m", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

#guard (Expression.prim (.builtin .listMap) []
    [.varRef "n", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "nope", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

#guard (Expression.prim (.builtin .listMap) [] [.varRef "xs", .varRef "n"]).infer types ctx == none

-- Non-comparable element types are fine: mapping compares nothing.
#guard
  (Expression.prim (.builtin .listMap) []
      [.lnil (.fn [.int] .int), .lam [("g", .fn [.int] .int)] (.intLit 1)]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int)] (.lam [("y", .int)] (.varRef "x"))]).infer
      types ctx ==
    some (.list (.fn [.int] .int))

#guard
  (Expression.prim (.builtin .listMap) []
      [.prim (.builtin .listMap) [] [.varRef "xs", .lam [("x", .int)] (.stringLit "a")],
       .lam [("s", .string)] (.intLit 0)]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listLength) []
      [.prim (.builtin .listMap) [] [.varRef "xs", .lam [("x", .int)] (.stringLit "a")]]).infer
      types ctx ==
    some .int

#guard
  (Expression.prim (.builtin .listReverse) []
      [.prim (.builtin .listMap) [] [.varRef "xs", .lam [("x", .int)] (.stringLit "a")]]).infer
      types ctx ==
    some (.list .string)

#guard
  (Expression.prim (.builtin .listMap) []
      [.prim (.builtin .hashmapToList) [] [(.varRef "m")],
       .lam [("p", .tuple [.string, .int])] (.tupleGet (.varRef "p") 1)]).infer
      types ctx ==
    some (.list .int)

#guard
  ((Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).check types ctx
      (.list .int)).isOk

#guard
  !((Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).check types ctx
        (.list .string)).isOk

-- flatMap: the function returns a list, whose element type is the result's.
#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.lnil .string)]).infer types ctx ==
    some (.list .string)

#guard
  (Expression.prim (.builtin .listMap) []
      [.varRef "xs", .lam [("x", .int)] (.lnil .string)]).infer types ctx ==
    some (.list (.list .string))

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.lcons (.varRef "x") (.lnil .int))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.lnil (.struct "Point"),
       .lam [("p", .struct "Point")] (.lcons (.structGet (.varRef "p") "x") (.lnil .int))]).infer
      types ctx ==
    some (.list .int)

-- Flattens exactly one layer.
#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.lnil (.list .string))]).infer types
      ctx ==
    some (.list (.list .string))

-- The function must return a list.
#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.optionSome (.varRef "x"))]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.prim (.builtin .hashmapEmpty) [.string, .int] [])]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .string)] (.lnil .int)]).infer types ctx ==
    none

#guard (Expression.prim (.builtin .listFlatMap) []
    [.varRef "xs", .lam [] (.lnil .int)]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int), ("y", .int)] (.lnil .int)]).infer types
      ctx ==
    none

#guard (Expression.prim (.builtin .listFlatMap) []
    [.varRef "xs", .varRef "f"]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "m", .lam [("x", .int)] (.lnil .int)]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "n", .lam [("x", .int)] (.lnil .int)]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [.varRef "nope", .lam [("x", .int)] (.lnil .int)]).infer types ctx ==
    none

#guard
  (Expression.prim (.builtin .listLength) []
      [.prim (.builtin .listFlatMap) []
          [(.varRef "xs"), (.lam [("x", .int)] (.lnil .string))]]).infer
      types ctx ==
    some .int

#guard
  (Expression.prim (.builtin .listFlatMap) []
      [(.prim (.builtin .hashmapToList) [] [(.varRef "m")]), (.lam [("q", .tuple [.string, .int])]
            (.lcons (.tupleGet (.varRef "q") 1) (.lnil .int)))]).infer
      types ctx ==
    some (.list .int)

#guard
  ((Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.lnil .string)]).check types ctx
      (.list .string)).isOk

#guard
  !((Expression.prim (.builtin .listFlatMap) []
      [.varRef "xs", .lam [("x", .int)] (.lnil .string)]).check types ctx
        (.list (.list .string))).isOk

-- sortOn keeps the list type; the projection's result is only the sort key.
#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).infer types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.stringLit "a")]).infer types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.lnil (.struct "Point"), .lam [("p", .struct "Point")] (.structGet (.varRef "p") "x")]).infer
      types ctx ==
    some (.list (.struct "Point"))

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .string)] (.varRef "x")]).infer types ctx ==
    none

#guard (Expression.prim (.builtin .listSortOn) []
    [.varRef "xs", .lam [] (.intLit 1)]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int), ("y", .int)] (.intLit 1)]).infer types
      ctx ==
    none

#guard (Expression.prim (.builtin .listSortOn) []
    [.varRef "xs", .varRef "n"]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "m", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "n", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

-- The key must be orderable [ref:orderable_types].
#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.optionSome (.varRef "x"))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.tupleNew [.varRef "x", .stringLit "a"])]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.lcons (.varRef "x") (.lnil .int))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.lnil (.struct "Point"), .lam [("p", .struct "Point")] (.varRef "p")]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "c")]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "m")]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.lam [("y", .int)] (.varRef "x"))]).infer
      types ctx ==
    none

-- The element type need not be orderable.
#guard
  (Expression.prim (.builtin .listSortOn) []
      [.lnil (.fn [.int] .int), .lam [("g", .fn [.int] .int)] (.intLit 0)]).infer
      types ctx ==
    some (.list (.fn [.int] .int))

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.lnil (.hashmap .string .int), .lam [("m'", .hashmap .string .int)] (.intLit 0)]).infer
      types ctx ==
    some (.list (.hashmap .string .int))

#guard
  (Expression.prim (.builtin .listLength) []
      [.prim (.builtin .listSortOn) [] [(.varRef "xs"), (.lam [("x", .int)] (.varRef "x"))]]).infer
      types ctx ==
    some .int

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.prim (.builtin .listMap) [] [.varRef "xs", .lam [("x", .int)] (.stringLit "a")],
       .lam [("s", .string)] (.varRef "s")]).infer
      types ctx ==
    some (.list .string)

#guard
  (Expression.prim (.builtin .listSortOn) []
      [.prim (.builtin .hashmapToList) [] [(.varRef "m")],
       .lam [("p", .tuple [.string, .int])] (.tupleGet (.varRef "p") 1)]).infer
      types ctx ==
    some (.list (.tuple [.string, .int]))

#guard
  ((Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).check types ctx
      (.list .int)).isOk

#guard
  !((Expression.prim (.builtin .listSortOn) []
      [.varRef "xs", .lam [("x", .int)] (.stringLit "a")]).check types ctx
        (.list .string)).isOk

-- sortBy keeps the list type; the comparison has type `(t, t) -> bool`.
#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .int), ("b", .int)] (.le (.varRef "a") (.varRef "b"))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.lnil (.struct "Point"), .lam [("p", .struct "Point"), ("q", .struct "Point")]
            (.lt (.structGet (.varRef "p") "x") (.structGet (.varRef "q") "x"))]).infer
      types ctx ==
    some (.list (.struct "Point"))

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("x", .int)] (.boolLit true)]).infer types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .int), ("b", .int), ("c", .int)] (.boolLit true)]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .int), ("b", .string)] (.boolLit true)]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .string), ("b", .string)] (.boolLit true)]).infer
      types ctx ==
    none

#guard (Expression.prim (.builtin .listSortBy) []
    [.varRef "xs", .varRef "n"]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "m", .lam [("a", .int), ("b", .int)] (.boolLit true)]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "n", .lam [("a", .int), ("b", .int)] (.boolLit true)]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .int), ("b", .int)] (.plus (.varRef "a") (.varRef "b"))]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .int), ("b", .int)] (.optionSome (.boolLit true))]).infer
      types ctx ==
    none

-- The element type need not be orderable.
#guard
  (Expression.prim (.builtin .listSortBy) []
      [.lnil (.fn [.int] .int),
       .lam [("g", .fn [.int] .int), ("h", .fn [.int] .int)] (.boolLit true)]).infer
      types ctx ==
    some (.list (.fn [.int] .int))

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.lnil (.hashmap .string .int), .lam [("m1", .hashmap .string .int), ("m2", .hashmap .string .int)]
            (.boolLit true)]).infer
      types ctx ==
    some (.list (.hashmap .string .int))

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.lnil .bool, .lam [("a", .bool), ("b", .bool)] (.varRef "a")]).infer
      types ctx ==
    some (.list .bool)

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.prim (.builtin .listSortOn) [] [(.varRef "xs"), (.lam [("x", .int)] (.varRef "x"))],
       .lam [("a", .int), ("b", .int)] (.le (.varRef "a") (.varRef "b"))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listSortBy) []
      [.prim (.builtin .hashmapToList) [] [(.varRef "m")], .lam [("p", .tuple [.string, .int]), ("q", .tuple [.string, .int])]
            (.le (.tupleGet (.varRef "p") 1) (.tupleGet (.varRef "q") 1))]).infer
      types ctx ==
    some (.list (.tuple [.string, .int]))

#guard
  ((Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .int), ("b", .int)] (.le (.varRef "a") (.varRef "b"))]).check types ctx
      (.list .int)).isOk

#guard
  !((Expression.prim (.builtin .listSortBy) []
      [.varRef "xs", .lam [("a", .int), ("b", .int)] (.le (.varRef "a") (.varRef "b"))]).check types ctx
        (.list .bool)).isOk

-- filter keeps the list type; the predicate has type `(t) -> bool`.
#guard
  (Expression.prim (.builtin .listFilter) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).infer
      types ctx ==
    some (.list .int)

#guard
  (Expression.prim (.builtin .listFilter) []
      [.lnil (.struct "Point"),
       .lam [("p", .struct "Point")] (.lt (.structGet (.varRef "p") "x") (.intLit 0))]).infer
      types ctx ==
    some (.list (.struct "Point"))

#guard
  (Expression.prim (.builtin .listFilter) []
      [.varRef "xs", .lam [("a", .int), ("b", .int)] (.boolLit true)]).infer
      types ctx ==
    none

#guard (Expression.prim (.builtin .listFilter) []
    [.varRef "xs", .lam [] (.boolLit true)]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFilter) []
      [.varRef "xs", .lam [("x", .string)] (.boolLit true)]).infer types ctx ==
    none

#guard
  (Expression.prim (.builtin .listFilter) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).infer types ctx == none

#guard (Expression.prim (.builtin .listFilter) []
    [.varRef "xs", .varRef "n"]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFilter) []
      [.varRef "m", .lam [("x", .int)] (.boolLit true)]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFilter) []
      [.varRef "n", .lam [("x", .int)] (.boolLit true)]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFilter) []
      [.varRef "nope", .lam [("x", .int)] (.boolLit true)]).infer types ctx ==
    none

-- The element type need not be orderable.
#guard
  (Expression.prim (.builtin .listFilter) []
      [.lnil (.fn [.int] .int), .lam [("g", .fn [.int] .int)] (.boolLit true)]).infer
      types ctx ==
    some (.list (.fn [.int] .int))

#guard
  (Expression.prim (.builtin .listFilter) []
      [.lnil (.hashmap .string .int), .lam [("m'", .hashmap .string .int)] (.boolLit true)]).infer
      types ctx ==
    some (.list (.hashmap .string .int))

#guard
  (Expression.prim (.builtin .listFilter) []
      [(.prim (.builtin .hashmapToList) [] [(.varRef "m")]), (.lam [("p", .tuple [.string, .int])]
            (.equals (.tupleGet (.varRef "p") 1) (.intLit 0)))]).infer
      types ctx ==
    some (.list (.tuple [.string, .int]))

#guard
  (Expression.prim (.builtin .listLength) []
      [.prim (.builtin .listFilter) []
          [(.varRef "xs"), (.lam [("x", .int)] (.equals (.varRef "x") (.intLit 0)))]]).infer
      types ctx ==
    some .int

#guard
  (Expression.prim (.builtin .listFilter) []
      [.prim (.builtin .listFilter) []
          [(.varRef "xs"), (.lam [("x", .int)] (.lt (.varRef "x") (.intLit 0)))],
       .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).infer
      types ctx ==
    some (.list .int)

#guard
  ((Expression.prim (.builtin .listFilter) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).check types ctx
      (.list .int)).isOk

#guard
  !((Expression.prim (.builtin .listFilter) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).check types ctx
        (.option .int)).isOk

-- A search's predicate has type `(t) -> bool`; the result is `option int`.
#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).infer
      types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.lnil (.struct "Point"),
       .lam [("p", .struct "Point")] (.lt (.structGet (.varRef "p") "x") (.intLit 0))]).infer
      types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "xs", .lam [("a", .int), ("b", .int)] (.boolLit true)]).infer
      types ctx ==
    none

#guard (Expression.prim (.builtin .listFindIndex) []
    [.varRef "xs", .lam [] (.boolLit true)]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "xs", .lam [("x", .string)] (.boolLit true)]).infer types
      ctx ==
    none

#guard (Expression.prim (.builtin .listFindIndex) []
    [.varRef "xs", .varRef "n"]).infer types ctx == none

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "m", .lam [("x", .int)] (.boolLit true)]).infer types ctx ==
    none

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "n", .lam [("x", .int)] (.boolLit true)]).infer types ctx ==
    none

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "nope", .lam [("x", .int)] (.boolLit true)]).infer types
      ctx ==
    none

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).infer types ctx ==
    none

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.varRef "xs", .lam [("x", .int)] (.optionSome (.boolLit true))]).infer
      types ctx ==
    none

-- The element type need not be orderable.
#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.lnil (.fn [.int] .int), .lam [("g", .fn [.int] .int)] (.boolLit true)]).infer
      types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.lnil (.hashmap .string .int), .lam [("m'", .hashmap .string .int)] (.boolLit true)]).infer
      types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [.prim (.builtin .listSortOn) [] [(.varRef "xs"), (.lam [("x", .int)] (.varRef "x"))],
       .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).infer
      types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .listFindIndex) []
      [(.prim (.builtin .hashmapToList) [] [(.varRef "m")]), (.lam [("p", .tuple [.string, .int])]
            (.equals (.tupleGet (.varRef "p") 1) (.intLit 0)))]).infer
      types ctx ==
    some (.option .int)

#guard
  (Expression.optionMatch
          (.prim (.builtin .listFindIndex) []
              [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))])
          (.intLit 0) "i" (.varRef "i")).infer
      types ctx ==
    some .int

#guard
  ((Expression.prim (.builtin .listFindIndex) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).check types ctx
      (.option .int)).isOk

#guard
  !((Expression.prim (.builtin .listFindIndex) []
      [.varRef "xs", .lam [("x", .int)] (.equals (.varRef "x") (.intLit 0))]).check types ctx .int).isOk

-- Lambdas and application.
#guard (Expression.lam [("x", .int)] (.varRef "x")).infer types ctx == some (.fn [.int] .int)

#guard
  (Expression.lam [("x", .int), ("y", .string)] (.varRef "y")).infer types ctx ==
    some (.fn [.int, .string] .string)

#guard (Expression.lam [] (.intLit 1)).infer types ctx == some (.fn [] .int)

#guard (Expression.lam [("x", .int)] (.varRef "nope")).infer types ctx == none

#guard (Expression.lam [("x", .string)] (.plus (.varRef "x") (.intLit 1))).infer types ctx == none

-- Parameters shadow the enclosing context.
#guard
  (Expression.lam [("x", .int)] (.plus (.varRef "x") (.varRef "n"))).infer types ctx ==
    some (.fn [.int] .int)

#guard
  (Expression.lam [("n", .string)] (.varRef "n")).infer types ctx == some (.fn [.string] .string)

#guard
  (Expression.lam [("x", .int), ("x", .string)] (.varRef "x")).infer types ctx ==
    some (.fn [.int, .string] .int)

#guard
  (Expression.lam [("x", .int)] (.lam [("y", .string)] (.varRef "x"))).infer types ctx ==
    some (.fn [.int] (.fn [.string] .int))

#guard
  (Expression.lcons (.varRef "f") (.lnil (.fn [.int, .string] .int))).infer types ctx ==
    some (.list (.fn [.int, .string] .int))

#guard (Expression.lcons (.varRef "f") (.lnil (.fn [.int] .int))).infer types ctx == none

#guard (Expression.app (.varRef "f") [.intLit 1, .stringLit "a"]).infer types ctx == some .int

#guard
  (Expression.app (.lam [("x", .int)] (.plus (.varRef "x") (.intLit 1))) [.intLit 2]).infer types
      ctx ==
    some .int

#guard (Expression.app (.lam [] (.intLit 1)) []).infer types ctx == some .int

#guard (Expression.app (.varRef "f") [.stringLit "a", .intLit 1]).infer types ctx == none

#guard (Expression.app (.varRef "f") [.varRef "nope", .stringLit "a"]).infer types ctx == none

#guard (Expression.app (.varRef "n") [.intLit 1]).infer types ctx == none

#guard (Expression.app (.lnil .int) []).infer types ctx == none

-- [ref:no_partial_application]
#guard (Expression.app (.varRef "f") [.intLit 1]).infer types ctx == none

#guard (Expression.app (.varRef "f") []).infer types ctx == none

#guard (Expression.app (.varRef "f") [.intLit 1, .stringLit "a", .intLit 2]).infer types ctx == none

#guard
  (Expression.app (.lam [("x", .int)] (.lam [("y", .string)] (.varRef "x"))) [.intLit 1]).infer
      types ctx ==
    some (.fn [.string] .int)

#guard
  (Expression.app (.app (.lam [("x", .int)] (.lam [("y", .string)] (.varRef "x"))) [.intLit 1])
          [.stringLit "a"]).infer
      types ctx ==
    some .int

-- let.
#guard
  (Expression.let_ "x" (.intLit 1) (.plus (.varRef "x") (.intLit 2))).infer types ctx == some .int

#guard (Expression.let_ "x" (.stringLit "a") (.varRef "x")).infer types ctx == some .string

#guard (Expression.let_ "x" (.varRef "xs") (.varRef "x")).infer types ctx == some (.list .int)

#guard
  (Expression.let_ "g" (.lam [("y", .int)] (.varRef "y")) (.app (.varRef "g") [.intLit 1])).infer
      types ctx ==
    some .int

#guard (Expression.let_ "x" (.varRef "nope") (.intLit 1)).infer types ctx == none

#guard
  (Expression.let_ "x" (.intLit 1) (.plus (.varRef "x") (.stringLit "a"))).infer types ctx == none

#guard (Expression.let_ "x" (.intLit 1) (.varRef "nope")).infer types ctx == none

-- `let_` is not recursive.
#guard (Expression.let_ "x" (.varRef "x") (.varRef "x")).infer types ctx == none

#guard
  (Expression.let_ "n" (.plus (.varRef "n") (.intLit 1)) (.varRef "n")).infer types ctx == some .int

#guard (Expression.let_ "n" (.stringLit "a") (.varRef "n")).infer types ctx == some .string

#guard
  (Expression.let_ "n" (.stringLit "a") (.plus (.varRef "n") (.intLit 1))).infer types ctx == none

#guard
  (Expression.let_ "x" (.intLit 1) (.let_ "x" (.stringLit "a") (.varRef "x"))).infer types ctx ==
    some .string

#guard
  (Expression.let_ "x" (.intLit 1)
          (.let_ "y" (.plus (.varRef "x") (.intLit 1)) (.plus (.varRef "x") (.varRef "y")))).infer
      types ctx ==
    some .int

#guard
  (Expression.let_ "x" (.intLit 1) (.lam [("y", .int)] (.plus (.varRef "x") (.varRef "y")))).infer
      types ctx ==
    some (.fn [.int] .int)

#guard
  (Expression.lam [("y", .int)] (.let_ "x" (.varRef "y") (.plus (.varRef "x") (.varRef "y")))).infer
      types ctx ==
    some (.fn [.int] .int)

/-! ### Booleans and conditionals -/

#guard Ty.bool == Ty.bool

#guard Ty.bool != Ty.int

#guard (Expression.varRef "flag").infer types ctx == some .bool

#guard (Expression.lcons (.varRef "flag") (.lnil .bool)).infer types ctx == some (.list .bool)

#guard (Expression.lcons (.varRef "flag") (.lnil .int)).infer types ctx == none

#guard (Expression.boolLit true).infer types ctx == some .bool

#guard (Expression.boolLit false).infer types ctx == some .bool

#guard (Expression.boolLit true).infer {} [] == some .bool

#guard ((Expression.boolLit true).check types ctx .bool).isOk

#guard !((Expression.boolLit true).check types ctx .int).isOk

#guard !((Expression.boolLit false).check types ctx (.list .bool)).isOk

#guard (Expression.lcons (.boolLit true) (.lnil .bool)).infer types ctx == some (.list .bool)

#guard
  (Expression.lcons (.boolLit true) (.lcons (.varRef "flag") (.lnil .bool))).infer types ctx ==
    some (.list .bool)

#guard (Expression.lcons (.boolLit true) (.lnil .int)).infer types ctx == none

#guard
  (Expression.app (.lam [("q", .bool)] (.varRef "q")) [.boolLit true]).infer types ctx == some .bool

#guard (Expression.app (.lam [("q", .int)] (.varRef "q")) [.boolLit true]).infer types ctx == none

#guard (Expression.plus (.boolLit true) (.intLit 1)).infer types ctx == none

#guard (Expression.ite (.varRef "flag") (.intLit 1) (.intLit 2)).infer types ctx == some .int

#guard
  (Expression.ite (.varRef "flag") (.stringLit "a") (.varRef "s")).infer types ctx == some .string

#guard
  (Expression.ite (.varRef "flag") (.varRef "xs") (.lnil .int)).infer types ctx == some (.list .int)

#guard
  (Expression.ite (.varRef "flag") (.varRef "p") (.varRef "p")).infer types ctx ==
    some (.struct "Point")

#guard
  (Expression.ite (.varRef "flag") (.varRef "c") (.indNew "Color" "Red" [])).infer types ctx ==
    some (.ind "Color")

#guard
  (Expression.ite (.varRef "flag") (.varRef "f") (.varRef "f")).infer types ctx ==
    some (.fn [.int, .string] .int)

#guard
  (Expression.ite (.varRef "flag") (.varRef "flag") (.varRef "flag")).infer types ctx == some .bool

#guard (Expression.ite (.varRef "flag") (.intLit 1) (.stringLit "a")).infer types ctx == none

#guard (Expression.ite (.varRef "flag") (.varRef "p") (.varRef "b")).infer types ctx == none

#guard (Expression.ite (.varRef "flag") (.lnil .int) (.lnil .string)).infer types ctx == none

#guard (Expression.ite (.varRef "flag") (.varRef "flag") (.intLit 1)).infer types ctx == none

-- Both branches are checked whatever the literal condition.
#guard (Expression.ite (.boolLit true) (.intLit 1) (.intLit 2)).infer types ctx == some .int

#guard (Expression.ite (.boolLit false) (.intLit 1) (.intLit 2)).infer types ctx == some .int

#guard (Expression.ite (.boolLit true) (.intLit 1) (.stringLit "a")).infer types ctx == none

#guard (Expression.ite (.boolLit true) (.intLit 1) (.varRef "nope")).infer types ctx == none

#guard
  (Expression.ite (.boolLit true) (.boolLit false) (.varRef "flag")).infer types ctx == some .bool

#guard (Expression.ite (.boolLit true) (.intLit 1) (.intLit 2)).infer {} [] == some .int

-- No truthiness.
#guard (Expression.ite (.intLit 1) (.intLit 1) (.intLit 2)).infer types ctx == none

#guard (Expression.ite (.varRef "n") (.intLit 1) (.intLit 2)).infer types ctx == none

#guard (Expression.ite (.varRef "s") (.intLit 1) (.intLit 2)).infer types ctx == none

#guard (Expression.ite (.varRef "xs") (.intLit 1) (.intLit 2)).infer types ctx == none

#guard (Expression.ite (.varRef "c") (.intLit 1) (.intLit 2)).infer types ctx == none

-- An ill-typed branch is an error even if not taken.
#guard (Expression.ite (.varRef "nope") (.intLit 1) (.intLit 2)).infer types ctx == none

#guard (Expression.ite (.varRef "flag") (.varRef "nope") (.intLit 2)).infer types ctx == none

#guard (Expression.ite (.varRef "flag") (.intLit 1) (.varRef "nope")).infer types ctx == none

#guard
  (Expression.plus (.ite (.varRef "flag") (.intLit 1) (.intLit 2)) (.intLit 1)).infer types ctx ==
    some .int

#guard
  (Expression.ite (.ite (.varRef "flag") (.varRef "flag") (.varRef "flag")) (.intLit 1)
          (.intLit 2)).infer
      types ctx ==
    some .int

#guard
  (Expression.ite (.varRef "flag") (.ite (.varRef "flag") (.intLit 1) (.intLit 2))
          (.intLit 3)).infer
      types ctx ==
    some .int

#guard
  (Expression.lam [("q", .bool)] (.ite (.varRef "q") (.intLit 1) (.intLit 2))).infer types ctx ==
    some (.fn [.bool] .int)

#guard
  (Expression.let_ "q" (.varRef "flag") (.ite (.varRef "q") (.intLit 1) (.intLit 2))).infer types
      ctx ==
    some .int

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .ite (.varRef "flag") (.intLit 0) (.intLit 1)), ("Green", [], .intLit 1),
            ("Blue", [], .intLit 2)]).infer
      types ctx ==
    some .int

-- `&&` and `||` type identically, so each case below covers both.
#guard (Expression.boolAnd (.varRef "flag") (.varRef "flag")).infer types ctx == some .bool

#guard (Expression.boolOr (.varRef "flag") (.varRef "flag")).infer types ctx == some .bool

#guard (Expression.boolAnd (.boolLit true) (.boolLit false)).infer types ctx == some .bool

#guard (Expression.boolOr (.boolLit true) (.boolLit false)).infer types ctx == some .bool

#guard (Expression.boolAnd (.boolLit true) (.boolLit false)).infer {} [] == some .bool

#guard ((Expression.boolAnd (.varRef "flag") (.boolLit true)).check types ctx .bool).isOk

#guard !((Expression.boolAnd (.varRef "flag") (.boolLit true)).check types ctx .int).isOk

#guard (Expression.boolAnd (.intLit 1) (.boolLit true)).infer types ctx == none

#guard (Expression.boolAnd (.boolLit true) (.intLit 1)).infer types ctx == none

#guard (Expression.boolOr (.varRef "n") (.varRef "flag")).infer types ctx == none

#guard (Expression.boolOr (.varRef "flag") (.varRef "s")).infer types ctx == none

#guard (Expression.boolAnd (.varRef "xs") (.varRef "flag")).infer types ctx == none

#guard (Expression.boolAnd (.varRef "flag") (.varRef "c")).infer types ctx == none

#guard (Expression.boolOr (.varRef "flag") (.lnil .bool)).infer types ctx == none

-- An ill-typed operand is an error even if short-circuiting would skip it.
#guard (Expression.boolAnd (.varRef "nope") (.varRef "flag")).infer types ctx == none

#guard (Expression.boolAnd (.boolLit false) (.varRef "nope")).infer types ctx == none

#guard (Expression.boolOr (.boolLit true) (.varRef "nope")).infer types ctx == none

#guard
  (Expression.boolAnd (.boolAnd (.varRef "flag") (.varRef "flag"))
          (.boolOr (.varRef "flag") (.boolLit true))).infer
      types ctx ==
    some .bool

#guard
  (Expression.boolAnd (.equals (.varRef "n") (.intLit 1))
          (.equals (.varRef "s") (.stringLit "a"))).infer
      types ctx ==
    some .bool

#guard
  (Expression.boolOr (.equals (.varRef "xs") (.lnil .int))
          (.equals (.varRef "p") (.varRef "p"))).infer
      types ctx ==
    some .bool

#guard
  (Expression.ite (.boolOr (.varRef "flag") (.boolLit false)) (.intLit 1) (.intLit 2)).infer types
      ctx ==
    some .int

#guard
  (Expression.lam [("q", .bool)] (.boolAnd (.varRef "q") (.varRef "flag"))).infer types ctx ==
    some (.fn [.bool] .bool)

#guard
  (Expression.lcons (.boolAnd (.varRef "flag") (.boolLit true)) (.lnil .bool)).infer types ctx ==
    some (.list .bool)

#guard
  (Expression.equals (.boolAnd (.varRef "flag") (.boolLit true)) (.boolLit false)).infer types
      ctx ==
    some .bool

#guard
  (Expression.plus (.boolAnd (.varRef "flag") (.boolLit true)) (.intLit 1)).infer types ctx == none

-- `not`.
#guard (Expression.boolNot (.varRef "flag")).infer types ctx == some .bool

#guard (Expression.boolNot (.boolLit true)).infer {} [] == some .bool

#guard (Expression.boolNot (.intLit 1)).infer types ctx == none

#guard (Expression.boolNot (.varRef "s")).infer types ctx == none

#guard (Expression.boolNot (.varRef "nope")).infer types ctx == none

#guard (Expression.boolNot (.boolNot (.equals (.varRef "n") (.intLit 1)))).infer types ctx ==
  some .bool

#guard
  (Expression.boolAnd (.boolNot (.varRef "flag")) (.varRef "flag")).infer types ctx == some .bool

/-! ### Equality

`Ty.comparable` [ref:comparable_types], then `equals`. -/

#guard Ty.comparable types .int

#guard Ty.comparable types .bool

#guard Ty.comparable types .string

#guard !Ty.comparable types (.fn [.int] .int)

#guard !Ty.comparable types (.fn [] .int)

-- Opaque values are not comparable, even nested.
#guard !Ty.comparable types .opaque

#guard !Ty.comparable types (.option .opaque)

#guard (Expression.equals (.varRef "o") (.varRef "o")).infer types [("o", .opaque)] == none

-- But they can be bound and passed along.
#guard (Expression.app (.lam [("x", .opaque)] (.optionSome (.varRef "x"))) [.varRef "o"]).infer
  types [("o", .opaque)] == some (.option .opaque)

#guard Ty.comparable types (.list .int)

#guard Ty.comparable types (.list (.list .string))

#guard !Ty.comparable types (.list (.fn [.int] .int))

#guard !Ty.comparable types (.list (.list (.fn [.int] .int)))

-- Declared types are walked: `Holder` reaches a function type through `WithFn`.
#guard Ty.comparable types (.struct "Point")

#guard Ty.comparable types (.struct "Box")

#guard Ty.comparable types (.ind "Color")

#guard Ty.comparable types (.ind "Shape")

#guard !Ty.comparable types (.struct "WithFn")

#guard !Ty.comparable types (.ind "Holder")

#guard !Ty.comparable types (.list (.struct "WithFn"))

-- [ref:struct_duplicate_field_not_comparable]
#guard !Ty.comparable { ss := Structs.ofDecls [{ name := "Dup", fields := [("x", .int), ("x", .int)] }] }
  (.struct "Dup")

-- Recursive types are comparable.
#guard Ty.comparable types (.ind "Tree")

#guard Ty.comparable types (.list (.ind "Tree"))

-- Undeclared names are not comparable.
#guard !Ty.comparable types (.struct "Nope")

#guard !Ty.comparable types (.ind "Nope")

#guard !Ty.comparable ({} : TypeDecls) (.struct "Point")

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

#guard !Ty.comparable chain (.struct "C4")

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

#guard Ty.comparable cycles (.struct "B")

#guard !Ty.comparable cycles (.struct "R")

-- `equals`.
#guard (Expression.equals (.intLit 1) (.intLit 2)).infer types ctx == some .bool

#guard (Expression.equals (.stringLit "a") (.varRef "s")).infer types ctx == some .bool

#guard (Expression.equals (.boolLit true) (.varRef "flag")).infer types ctx == some .bool

#guard (Expression.equals (.varRef "xs") (.lnil .int)).infer types ctx == some .bool

#guard (Expression.equals (.varRef "p") (.varRef "p")).infer types ctx == some .bool

#guard (Expression.equals (.varRef "b") (.varRef "b")).infer types ctx == some .bool

#guard (Expression.equals (.varRef "c") (.varRef "c")).infer types ctx == some .bool

#guard (Expression.equals (.varRef "t") (.varRef "t")).infer types ctx == some .bool

#guard (Expression.equals (.intLit 1) (.intLit 2)).infer {} [] == some .bool

#guard (Expression.equals (.intLit 1) (.stringLit "a")).infer types ctx == none

#guard (Expression.equals (.varRef "n") (.varRef "flag")).infer types ctx == none

#guard (Expression.equals (.varRef "xs") (.varRef "n")).infer types ctx == none

#guard (Expression.equals (.lnil .int) (.lnil .string)).infer types ctx == none

#guard (Expression.equals (.varRef "p") (.varRef "b")).infer types ctx == none

#guard (Expression.equals (.varRef "c") (.varRef "sh")).infer types ctx == none

#guard (Expression.equals (.varRef "nope") (.intLit 1)).infer types ctx == none

#guard (Expression.equals (.intLit 1) (.varRef "nope")).infer types ctx == none

#guard (Expression.equals (.plus (.intLit 1) (.stringLit "a")) (.intLit 1)).infer types ctx == none

#guard (Expression.equals (.varRef "f") (.varRef "f")).infer types ctx == none

#guard
  (Expression.equals (.lam [("x", .int)] (.varRef "x")) (.lam [("x", .int)] (.varRef "x"))).infer
      types ctx ==
    none

#guard
  (Expression.equals (.lnil (.fn [.int] .int)) (.lnil (.fn [.int] .int))).infer types ctx == none

#guard (Expression.equals (.varRef "wf") (.varRef "wf")).infer types ctx == none

#guard (Expression.equals (.varRef "hd") (.varRef "hd")).infer types ctx == none

#guard (Expression.equals (.varRef "p") (.varRef "p")).infer {} ctx == none

#guard
  (Expression.ite (.equals (.varRef "n") (.intLit 1)) (.intLit 1) (.intLit 2)).infer types ctx ==
    some .int

#guard
  (Expression.equals (.equals (.varRef "n") (.intLit 1)) (.varRef "flag")).infer types ctx ==
    some .bool

#guard
  (Expression.equals (.plus (.varRef "n") (.intLit 1)) (.varRef "n")).infer types ctx == some .bool

#guard (Expression.equals (.structGet (.varRef "p") "x") (.intLit 0)).infer types ctx == some .bool

#guard
  (Expression.equals (.lcons (.intLit 1) (.varRef "xs")) (.varRef "xs")).infer types ctx ==
    some .bool

#guard
  (Expression.lam [("q", .ind "Tree")] (.equals (.varRef "q") (.varRef "t"))).infer types ctx ==
    some (.fn [.ind "Tree"] .bool)

#guard
  (Expression.let_ "e" (.equals (.varRef "n") (.intLit 1)) (.varRef "e")).infer types ctx ==
    some .bool

/-! ### Ordering

`Ty.orderable` [ref:orderable_types], then `lt` and `le`, which type identically. -/

#guard Ty.orderable .int

#guard Ty.orderable .string

#guard !Ty.orderable .bool

#guard !Ty.orderable (.fn [.int] .int)

#guard !Ty.orderable (.hashmap .string .int)

#guard Ty.orderable (.option .int)

#guard Ty.orderable (.option (.list .string))

#guard Ty.orderable (.list .int)

#guard Ty.orderable (.list (.list .string))

#guard Ty.orderable (.tuple [.string, .int])

#guard Ty.orderable (.tuple [])

#guard !Ty.orderable (.option .bool)

#guard !Ty.orderable (.list .bool)

#guard !Ty.orderable (.list (.fn [.int] .int))

#guard !Ty.orderable (.tuple [.string, .bool])

#guard !Ty.orderable (.tuple [.int, .hashmap .string .int])

-- No declared type is ordered, even `Point` (two `int`s).
#guard !Ty.orderable (.struct "Point")

#guard !Ty.orderable (.struct "WithFn")

#guard !Ty.orderable (.ind "Color")

#guard !Ty.orderable (.ind "Tree")

#guard !Ty.orderable (.list (.struct "Point"))

#guard (Expression.lt (.intLit 1) (.intLit 2)).infer types ctx == some .bool

#guard (Expression.le (.intLit 1) (.intLit 2)).infer types ctx == some .bool

#guard (Expression.lt (.stringLit "a") (.varRef "s")).infer types ctx == some .bool

#guard (Expression.le (.varRef "xs") (.lnil .int)).infer types ctx == some .bool

#guard (Expression.lt (.varRef "o") (.optionNone .int)).infer types ctx == some .bool

#guard (Expression.le (.varRef "tu") (.varRef "tu")).infer types ctx == some .bool

#guard (Expression.lt (.intLit 1) (.intLit 2)).infer {} [] == some .bool

#guard (Expression.lt (.intLit 1) (.stringLit "a")).infer types ctx == none

#guard (Expression.le (.varRef "xs") (.varRef "n")).infer types ctx == none

#guard (Expression.lt (.lnil .int) (.lnil .string)).infer types ctx == none

#guard (Expression.lt (.varRef "nope") (.intLit 1)).infer types ctx == none

#guard (Expression.le (.intLit 1) (.varRef "nope")).infer types ctx == none

-- Some comparable types are not orderable.
#guard (Expression.lt (.varRef "flag") (.boolLit true)).infer types ctx == none

#guard (Expression.le (.varRef "p") (.varRef "p")).infer types ctx == none

#guard (Expression.lt (.varRef "c") (.varRef "c")).infer types ctx == none

#guard (Expression.le (.varRef "m") (.varRef "m")).infer types ctx == none

#guard (Expression.lt (.varRef "f") (.varRef "f")).infer types ctx == none

#guard (Expression.lt (.varRef "tufn") (.varRef "tufn")).infer types ctx == none

#guard (Expression.equals (.varRef "flag") (.boolLit true)).infer types ctx == some .bool

#guard (Expression.equals (.varRef "p") (.varRef "p")).infer types ctx == some .bool

#guard
  (Expression.ite (.lt (.varRef "n") (.intLit 1)) (.intLit 1) (.intLit 2)).infer types ctx ==
    some .int

#guard
  (Expression.boolAnd (.le (.intLit 0) (.varRef "n")) (.lt (.varRef "n") (.intLit 10))).infer types
      ctx ==
    some .bool

#guard
  (Expression.equals (.lt (.varRef "n") (.intLit 1)) (.varRef "flag")).infer types ctx == some .bool

#guard (Expression.lt (.plus (.varRef "n") (.intLit 1)) (.varRef "n")).infer types ctx == some .bool

#guard (Expression.le (.prim (.builtin .listLength) []
    [.varRef "xs"]) (.intLit 0)).infer types ctx == some .bool

#guard (Expression.lt (.structGet (.varRef "p") "x") (.intLit 0)).infer types ctx == some .bool

#guard
  (Expression.lam [("q", .string)] (.lt (.varRef "q") (.varRef "s"))).infer types ctx ==
    some (.fn [.string] .bool)

-- Checking agrees with inference.
#guard ((Expression.lt (.varRef "n") (.intLit 1)).check types ctx .bool).isOk

#guard !((Expression.lt (.varRef "n") (.intLit 1)).check types ctx .int).isOk

#guard ((Expression.le (.varRef "s") (.stringLit "a")).check types ctx .bool).isOk

#guard !((Expression.le (.varRef "flag") (.boolLit true)).check types ctx .bool).isOk

-- Checking agrees with inference.
#guard ((Expression.lnil .int).check types ctx (.list .int)).isOk

#guard !((Expression.lnil .int).check types ctx .int).isOk

#guard ((Expression.plus (.varRef "n") (.intLit 1)).check types ctx .int).isOk

#guard !((Expression.plus (.varRef "n") (.intLit 1)).check types ctx (.list .int)).isOk

#guard !((Expression.plus (.varRef "n") (.lnil .int)).check types ctx .int).isOk

#guard ((Expression.stringLit "hi").check types ctx .string).isOk

#guard !((Expression.stringLit "hi").check types ctx .int).isOk

#guard ((Expression.lam [("x", .int)] (.varRef "x")).check types ctx (.fn [.int] .int)).isOk

#guard !((Expression.lam [("x", .int)] (.varRef "x")).check types ctx (.fn [.string] .string)).isOk

#guard !((Expression.lam [("x", .int)] (.varRef "x")).check types ctx .int).isOk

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

#guard
  !(({ addPred with parameters := [("x", .int), ("y", .list .int)] } : FuncDecl).check {} []).isOk

/-- `fun (s : string) => ["!", s]` -/
private def bang : FuncDecl where
  docstring := "Put `s` after an exclamation mark."
  name := "bang"
  parameters := [("s", .string)]
  body := .lcons (.stringLit "!") (.lcons (.varRef "s") (.lnil .string))
  resultType := .list .string

#guard (bang.check {} []).isOk

#guard !(({ bang with resultType := .list .int } : FuncDecl).check {} []).isOk

#guard !(({ bang with parameters := [("s", .int)] } : FuncDecl).check {} []).isOk

/-- `fun (g : (int) -> int) (x : int) => g(x)` -/
private def applyTo : FuncDecl where
  docstring := "Call `g` on `x`."
  name := "apply-to"
  parameters := [("g", .fn [.int] .int), ("x", .int)]
  body := .app (.varRef "g") [.varRef "x"]
  resultType := .int

#guard (applyTo.check {} []).isOk

#guard
  !(({ applyTo with parameters := [("g", .fn [.string] .int), ("x", .int)] } : FuncDecl).check {}
        []).isOk

#guard
  !(({ applyTo with parameters := [("g", .fn [.int, .int] .int), ("x", .int)] } : FuncDecl).check {}
        []).isOk

#guard !(({ applyTo with resultType := .string } : FuncDecl).check {} []).isOk

/-- `fun (n : int) => fun (m : int) => n + m` -/
private def adder : FuncDecl where
  docstring := "Build a function that adds `n` to its argument."
  name := "adder"
  parameters := [("n", .int)]
  body := .lam [("m", .int)] (.plus (.varRef "n") (.varRef "m"))
  resultType := .fn [.int] .int

#guard (adder.check {} []).isOk

#guard !(({ adder with resultType := .int } : FuncDecl).check {} []).isOk

#guard !(({ adder with resultType := .fn [.string] .int } : FuncDecl).check {} []).isOk

/-! ### Structs -/

/-- Same fields as `point`, but not in `types`; used to test nominality. -/
private def pair : StructDecl where
  name := "Pair"
  fields := [("x", .int), ("y", .int)]

-- Struct types are nominal.
#guard Ty.struct "Point" == Ty.struct "Point"

#guard Ty.struct "Point" != Ty.struct "Pair"

#guard
  (Expression.lcons (.varRef "p") (.lnil (.struct "Point"))).infer types ctx ==
    some (.list (.struct "Point"))

#guard (Expression.lcons (.varRef "p") (.lnil (.struct "Pair"))).infer types ctx == none

#guard
  (Expression.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)]).infer types ctx ==
    some (.struct "Point")

#guard
  (Expression.structNew "Point" [("x", .varRef "n"), ("y", .plus (.varRef "n") (.intLit 1))]).infer
      types ctx ==
    some (.struct "Point")

#guard
  (Expression.structNew "Box"
          [("label", .stringLit "b"), ("items", .varRef "xs"), ("origin", .varRef "p")]).infer
      types ctx ==
    some (.struct "Box")

-- Fields may be given in any order.
#guard
  (Expression.structNew "Point" [("y", .intLit 2), ("x", .intLit 1)]).infer types ctx ==
    some (.struct "Point")

#guard
  (Expression.structNew "Box"
          [("origin", .varRef "p"), ("label", .stringLit "b"), ("items", .varRef "xs")]).infer
      types ctx ==
    some (.struct "Box")

-- Field types are matched by name, not position.
#guard
  (Expression.structNew "Box"
          [("items", .stringLit "b"), ("label", .varRef "xs"), ("origin", .varRef "p")]).infer
      types ctx ==
    none

#guard (Expression.structNew "Point" [("x", .intLit 1)]).infer types ctx == none

#guard (Expression.structNew "Point" []).infer types ctx == none

#guard
  (Expression.structNew "Point" [("x", .intLit 1), ("y", .intLit 2), ("z", .intLit 3)]).infer types
      ctx ==
    none

#guard
  (Expression.structNew "Point" [("z", .intLit 3), ("x", .intLit 1), ("y", .intLit 2)]).infer types
      ctx ==
    none

#guard (Expression.structNew "Point" [("x", .intLit 1), ("x", .intLit 2)]).infer types ctx == none

#guard
  (Expression.structNew "Point" [("x", .intLit 1), ("y", .stringLit "a")]).infer types ctx == none

#guard
  (Expression.structNew "Point" [("y", .stringLit "a"), ("x", .intLit 1)]).infer types ctx == none

#guard
  (Expression.structNew "Point" [("x", .intLit 1), ("y", .varRef "nope")]).infer types ctx == none

#guard (Expression.structNew "Pair" [("x", .intLit 1), ("y", .intLit 2)]).infer types ctx == none

#guard (Expression.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)]).infer {} ctx == none

-- `structGet`.
#guard (Expression.structGet (.varRef "p") "x").infer types ctx == some .int

#guard (Expression.structGet (.varRef "b") "label").infer types ctx == some .string

#guard (Expression.structGet (.varRef "b") "items").infer types ctx == some (.list .int)

#guard (Expression.structGet (.varRef "b") "origin").infer types ctx == some (.struct "Point")

#guard (Expression.structGet (.structGet (.varRef "b") "origin") "y").infer types ctx == some .int

#guard (Expression.plus (.structGet (.varRef "p") "x") (.intLit 1)).infer types ctx == some .int

#guard
  (Expression.prim (.builtin .listReverse) []
      [.structGet (.varRef "b") "items"]).infer types ctx == some (.list .int)

#guard
  (Expression.structGet (.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)]) "x").infer types
      ctx ==
    some .int

#guard (Expression.structGet (.varRef "p") "z").infer types ctx == none

#guard (Expression.structGet (.varRef "b") "x").infer types ctx == none

#guard (Expression.structGet (.varRef "n") "x").infer types ctx == none

#guard (Expression.structGet (.varRef "xs") "x").infer types ctx == none

#guard (Expression.structGet (.varRef "f") "x").infer types ctx == none

#guard (Expression.structGet (.varRef "nope") "x").infer types ctx == none

#guard (Expression.structGet (.varRef "p") "x").infer {} ctx == none

-- `structUpdate`, fields in any order.
#guard
  (Expression.structUpdate (.varRef "p") [("x", .intLit 1)]).infer types ctx ==
    some (.struct "Point")

#guard
  (Expression.structUpdate (.varRef "p") [("y", .intLit 2), ("x", .intLit 1)]).infer types ctx ==
    some (.struct "Point")

#guard
  (Expression.structUpdate (.varRef "b") [("origin", .varRef "p")]).infer types ctx ==
    some (.struct "Box")

#guard
  (Expression.structUpdate (.structUpdate (.varRef "p") [("x", .intLit 1)])
          [("y", .intLit 2)]).infer
      types ctx ==
    some (.struct "Point")

#guard
  (Expression.structGet (.structUpdate (.varRef "p") [("x", .intLit 1)]) "x").infer types ctx ==
    some .int

-- Only declared fields at declared types, and at least one.
#guard (Expression.structUpdate (.varRef "p") []).infer types ctx == none

#guard (Expression.structUpdate (.varRef "p") [("z", .intLit 1)]).infer types ctx == none

#guard (Expression.structUpdate (.varRef "p") [("x", .stringLit "a")]).infer types ctx == none

#guard
  (Expression.structUpdate (.varRef "p") [("x", .intLit 1), ("z", .intLit 2)]).infer types ctx ==
    none

#guard (Expression.structUpdate (.varRef "p") [("x", .varRef "nope")]).infer types ctx == none

#guard (Expression.structUpdate (.varRef "n") [("x", .intLit 1)]).infer types ctx == none

#guard (Expression.structUpdate (.varRef "p") [("x", .intLit 1)]).infer {} ctx == none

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

#guard !(({ swap with resultType := .struct "Pair" } : FuncDecl).check types []).isOk

/-- `fun (p : Point) => { p with x := p.x + 1 }` -/
private def shift : FuncDecl where
  docstring := "Move `p` one step along the x axis."
  name := "shift"
  parameters := [("p", .struct "Point")]
  body := .structUpdate (.varRef "p") [("x", .plus (.structGet (.varRef "p") "x") (.intLit 1))]
  resultType := .struct "Point"

#guard (shift.check types []).isOk

#guard !(shift.check {} []).isOk

/-! ### Distinct field names

[ref:struct_field_names_unique] Only `Program.check` enforces this, so `Expression.infer` still
accepts expressions over `twoXs`. -/

example : point.FieldNamesUnique := by decide

example : box.FieldNamesUnique := by decide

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

#guard Ty.ind "Color" == Ty.ind "Color"

#guard Ty.ind "Color" != Ty.ind "Hue"

#guard Ty.ind "Point" != Ty.struct "Point"

#guard
  (Expression.lcons (.varRef "c") (.lnil (.ind "Color"))).infer types ctx ==
    some (.list (.ind "Color"))

#guard (Expression.lcons (.varRef "c") (.lnil (.ind "Hue"))).infer types ctx == none

#guard (Expression.indNew "Color" "Red" []).infer types ctx == some (.ind "Color")

#guard (Expression.indNew "Shape" "Circle" [.intLit 1]).infer types ctx == some (.ind "Shape")

#guard
  (Expression.indNew "Shape" "Rect" [.varRef "n", .plus (.varRef "n") (.intLit 1)]).infer types
      ctx ==
    some (.ind "Shape")

#guard (Expression.indNew "Shape" "At" [.varRef "p"]).infer types ctx == some (.ind "Shape")

#guard (Expression.indNew "Color" "Red" [.intLit 1]).infer types ctx == none

#guard (Expression.indNew "Shape" "Circle" []).infer types ctx == none

#guard (Expression.indNew "Shape" "Rect" [.intLit 1]).infer types ctx == none

#guard (Expression.indNew "Shape" "Rect" [.intLit 1, .intLit 2, .intLit 3]).infer types ctx == none

#guard (Expression.indNew "Shape" "Circle" [.stringLit "a"]).infer types ctx == none

#guard (Expression.indNew "Shape" "At" [.varRef "b"]).infer types ctx == none

#guard (Expression.indNew "Shape" "Circle" [.varRef "nope"]).infer types ctx == none

-- Inductive types are nominal.
#guard (Expression.indNew "Shape" "Red" []).infer types ctx == none

#guard (Expression.indNew "Color" "Purple" []).infer types ctx == none

#guard (Expression.indNew "Hue" "Red" []).infer types ctx == none

#guard (Expression.indNew "Color" "Red" []).infer {} ctx == none

-- Recursive constructors.
#guard (Expression.indNew "Tree" "Leaf" [.intLit 1]).infer types ctx == some (.ind "Tree")

#guard
  (Expression.indNew "Tree" "Node" [.varRef "t", .indNew "Tree" "Leaf" [.intLit 1]]).infer types
      ctx ==
    some (.ind "Tree")

#guard (Expression.indNew "Tree" "Node" [.varRef "t", .intLit 1]).infer types ctx == none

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

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .stringLit "r"), ("Green", [], .stringLit "g"),
            ("Blue", [], .stringLit "b")]).infer
      types ctx ==
    some .string

-- Alternatives may be in any order.
#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Blue", [], .intLit 2), ("Green", [], .intLit 1)]).infer
      types ctx ==
    some .int

#guard
  (Expression.indMatch (.varRef "c")
          [("Blue", [], .intLit 2), ("Green", [], .intLit 1), ("Red", [], .intLit 0)]).infer
      types ctx ==
    some .int

#guard
  (Expression.indMatch (.varRef "c")
          [("Green", [], .stringLit "g"), ("Blue", [], .stringLit "b"),
            ("Red", [], .stringLit "r")]).infer
      types ctx ==
    some .string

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

#guard
  (Expression.indMatch (.varRef "sh")
          [("At", ["q"], .structGet (.varRef "q") "z"), ("Circle", ["r"], .intLit 0),
            ("Rect", ["w", "h"], .intLit 0)]).infer
      types ctx ==
    none

-- Must be exhaustive, without duplicates or unknown constructors.
#guard (Expression.indMatch (.varRef "c") [("Red", [], .intLit 0)]).infer types ctx == none

#guard
  (Expression.indMatch (.varRef "c") [("Blue", [], .intLit 2), ("Green", [], .intLit 1)]).infer
      types ctx ==
    none

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Red", [], .intLit 1), ("Blue", [], .intLit 2)]).infer
      types ctx ==
    none

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Green", [], .intLit 1), ("Blue", [], .intLit 2),
            ("Blue", [], .intLit 3)]).infer
      types ctx ==
    none

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Green", [], .intLit 1), ("Blue", [], .intLit 2),
            ("Purple", [], .intLit 3)]).infer
      types ctx ==
    none

#guard (Expression.indMatch (.varRef "c") []).infer types ctx == none

#guard
  (Expression.indMatch (.varRef "sh")
          [("Circle", [], .intLit 0), ("Rect", ["w", "h"], .varRef "w"),
            ("At", ["q"], .intLit 0)]).infer
      types ctx ==
    none

#guard
  (Expression.indMatch (.varRef "sh")
          [("Circle", ["r", "r'"], .varRef "r"), ("Rect", ["w", "h"], .varRef "w"),
            ("At", ["q"], .intLit 0)]).infer
      types ctx ==
    none

#guard
  (Expression.indMatch (.varRef "sh")
          [("Circle", ["r"], .plus (.varRef "r") (.intLit 1)), ("Rect", ["w", "h"], .varRef "w"),
            ("At", ["q"], .intLit 0)]).infer
      types ctx ==
    some .int

#guard
  (Expression.indMatch (.varRef "sh")
          [("Circle", ["r"], .prim (.builtin .listReverse) []
              [.varRef "r"]), ("Rect", ["w", "h"], .varRef "w"),
            ("At", ["q"], .intLit 0)]).infer
      types ctx ==
    none

#guard
  (Expression.indMatch (.varRef "sh")
          [("Circle", ["r"], .intLit 0), ("Rect", ["w", "h"], .intLit 0),
            ("At", ["q"], .structGet (.varRef "q") "z")]).infer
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

#guard
  (Expression.indMatch (.varRef "sh")
          [("Circle", ["s"], .plus (.varRef "s") (.intLit 1)), ("Rect", ["w", "h"], .varRef "w"),
            ("At", ["q"], .intLit 0)]).infer
      types ctx ==
    some .int

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Green", [], .stringLit "g"), ("Blue", [], .intLit 2)]).infer
      types ctx ==
    none

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .varRef "nope"), ("Green", [], .intLit 1), ("Blue", [], .intLit 2)]).infer
      types ctx ==
    none

#guard (Expression.indMatch (.varRef "n") [("Red", [], .intLit 0)]).infer types ctx == none

#guard (Expression.indMatch (.varRef "p") [("Red", [], .intLit 0)]).infer types ctx == none

#guard (Expression.indMatch (.varRef "nope") [("Red", [], .intLit 0)]).infer types ctx == none

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Green", [], .intLit 1), ("Blue", [], .intLit 2)]).infer
      {} ctx ==
    none

#guard
  (Expression.plus
          (.indMatch (.indNew "Color" "Red" [])
            [("Red", [], .intLit 0), ("Green", [], .intLit 1), ("Blue", [], .intLit 2)])
          (.intLit 1)).infer
      types ctx ==
    some .int

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .indNew "Shape" "Circle" [.intLit 1]),
            ("Green", [], .indNew "Shape" "Rect" [.intLit 1, .intLit 2]),
            ("Blue", [], .varRef "sh")]).infer
      types ctx ==
    some (.ind "Shape")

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

#guard !(({ size with resultType := .string } : FuncDecl).check types []).isOk

-- Reordered alternatives check; a missing one does not.
#guard
  (({ size with
            body :=
              (Expression.indMatch (.varRef "s")
                [("At", ["q"], .structGet (.varRef "q") "x"),
                  ("Rect", ["w", "h"], .plus (.varRef "w") (.varRef "h")),
                  ("Circle", ["r"], .plus (.varRef "r") (.varRef "r"))]) } :
          FuncDecl).check
      types []).isOk

#guard
  !(({ size with
              body :=
                (Expression.indMatch (.varRef "s")
                  [("At", ["q"], .structGet (.varRef "q") "x"),
                    ("Circle", ["r"], .plus (.varRef "r") (.varRef "r"))]) } :
            FuncDecl).check
        types []).isOk

/-- `fun (n : int) => Shape.Rect(n, n)` -/
private def square : FuncDecl where
  docstring := "A square of side `n`."
  name := "square"
  parameters := [("n", .int)]
  body := .indNew "Shape" "Rect" [.varRef "n", .varRef "n"]
  resultType := .ind "Shape"

#guard (square.check types []).isOk

#guard !(square.check {} []).isOk

#guard !(({ square with resultType := .ind "Color" } : FuncDecl).check types []).isOk

/-! ### Distinct constructor names

[ref:inductive_constructor_names_unique] Expression inference does not enforce this, so expressions
over `twoReds` still check. -/

example : color.CtorNamesUnique := by decide

example : shape.CtorNamesUnique := by decide

example : tree.CtorNamesUnique := by decide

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

#guard Ty.option .int == Ty.option .int

#guard Ty.option .int != Ty.option .string

#guard Ty.option .int != Ty.list .int

#guard Ty.option (.option .int) == Ty.option (.option .int)

#guard Ty.option (.option .int) != Ty.option .int

#guard Ty.option (.struct "Point") != Ty.option (.struct "Pair")

#guard (Expression.optionNone .int).infer types ctx == some (.option .int)

#guard (Expression.optionNone .string).infer types ctx == some (.option .string)

#guard (Expression.optionNone (.option .int)).infer types ctx == some (.option (.option .int))

#guard (Expression.optionNone (.list .int)).infer types ctx == some (.option (.list .int))

#guard (Expression.optionNone (.struct "Point")).infer types ctx == some (.option (.struct "Point"))

-- Annotations are not checked against the table [ref:annotations_unchecked].
#guard (Expression.optionNone (.struct "Nope")).infer types ctx == some (.option (.struct "Nope"))

#guard (Expression.optionSome (.intLit 1)).infer types ctx == some (.option .int)

#guard (Expression.optionSome (.varRef "s")).infer types ctx == some (.option .string)

#guard (Expression.optionSome (.varRef "p")).infer types ctx == some (.option (.struct "Point"))

#guard
  (Expression.optionSome (.varRef "f")).infer types ctx == some (.option (.fn [.int, .string] .int))

#guard
  (Expression.optionSome (.plus (.varRef "n") (.intLit 1))).infer types ctx == some (.option .int)

#guard (Expression.optionSome (.varRef "nope")).infer types ctx == none

#guard (Expression.optionSome (.plus (.intLit 1) (.stringLit "a"))).infer types ctx == none

#guard
  (Expression.optionSome (.optionSome (.intLit 1))).infer types ctx == some (.option (.option .int))

#guard (Expression.optionSome (.optionNone .int)).infer types ctx == some (.option (.option .int))

#guard
  (Expression.lcons (.varRef "o") (.lnil (.option .int))).infer types ctx ==
    some (.list (.option .int))

#guard (Expression.lcons (.varRef "o") (.lnil (.option .string))).infer types ctx == none

#guard (Expression.optionSome (.varRef "xs")).infer types ctx == some (.option (.list .int))

#guard
  (Expression.lam [("y", .option .int)] (.varRef "y")).infer types ctx ==
    some (.fn [.option .int] (.option .int))

#guard Ty.comparable types (.option .int)

#guard Ty.comparable types (.option (.list .string))

#guard Ty.comparable types (.option (.struct "Point"))

#guard Ty.comparable types (.option (.ind "Tree"))

#guard !Ty.comparable types (.option (.fn [.int] .int))

#guard !Ty.comparable types (.option (.struct "WithFn"))

#guard !Ty.comparable types (.list (.option (.fn [.int] .int)))

#guard (Expression.equals (.varRef "o") (.optionNone .int)).infer types ctx == some .bool

#guard (Expression.equals (.varRef "o") (.optionSome (.intLit 1))).infer types ctx == some .bool

#guard (Expression.equals (.varRef "o") (.optionSome (.stringLit "a"))).infer types ctx == none

#guard (Expression.equals (.varRef "ofn") (.varRef "ofn")).infer types ctx == none

-- Option match.
#guard
  (Expression.optionMatch (.varRef "o") (.intLit 0) "x" (.varRef "x")).infer types ctx == some .int

#guard
  (Expression.optionMatch (.varRef "o") (.intLit 0) "x" (.plus (.varRef "x") (.intLit 1))).infer
      types ctx ==
    some .int

#guard
  (Expression.optionMatch (.varRef "o") (.boolLit false) "x"
          (.equals (.varRef "x") (.intLit 0))).infer
      types ctx ==
    some .bool

#guard
  (Expression.optionMatch (.varRef "op") (.intLit 0) "q" (.structGet (.varRef "q") "x")).infer types
      ctx ==
    some .int

#guard
  (Expression.optionMatch (.varRef "o") (.intLit 0) "x"
          (.plus (.varRef "x") (.stringLit "a"))).infer
      types ctx ==
    none

#guard (Expression.optionMatch (.varRef "op") (.intLit 0) "q" (.varRef "q")).infer types ctx == none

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

#guard
  (Expression.optionMatch (.varRef "o") (.stringLit "a") "x" (.varRef "x")).infer types ctx == none

#guard (Expression.optionMatch (.varRef "n") (.intLit 0) "x" (.varRef "x")).infer types ctx == none

#guard (Expression.optionMatch (.varRef "xs") (.intLit 0) "x" (.varRef "x")).infer types ctx == none

#guard (Expression.optionMatch (.varRef "c") (.intLit 0) "x" (.varRef "x")).infer types ctx == none

#guard
  (Expression.optionMatch (.varRef "nope") (.intLit 0) "x" (.varRef "x")).infer types ctx == none

#guard
  (Expression.optionMatch (.varRef "o") (.varRef "nope") "x" (.varRef "x")).infer types ctx == none

#guard
  (Expression.optionMatch (.varRef "o") (.intLit 0) "x" (.varRef "nope")).infer types ctx == none

#guard
  (Expression.optionMatch (.optionSome (.optionSome (.intLit 1))) (.optionNone .int) "x"
          (.varRef "x")).infer
      types ctx ==
    some (.option .int)

#guard
  (Expression.plus (.optionMatch (.varRef "o") (.intLit 0) "x" (.varRef "x")) (.intLit 1)).infer
      types ctx ==
    some .int

#guard
  (Expression.optionSome (.optionMatch (.varRef "o") (.intLit 0) "x" (.varRef "x"))).infer types
      ctx ==
    some (.option .int)

/-- `fun (o : option int) => match o with | none => 0 | some(x) => x + 1` -/
private def succOr : FuncDecl where
  docstring := "One more than what `o` holds, and `0` when it holds nothing."
  name := "succ-or"
  parameters := [("o", .option .int)]
  body := .optionMatch (.varRef "o") (.intLit 0) "x" (.plus (.varRef "x") (.intLit 1))
  resultType := .int

-- Needs no type declarations.
#guard (succOr.check {} []).isOk

#guard !(({ succOr with resultType := .option .int } : FuncDecl).check {} []).isOk

#guard !(({ succOr with parameters := [("o", .int)] } : FuncDecl).check {} []).isOk

#guard !(({ succOr with parameters := [("o", .option .string)] } : FuncDecl).check {} []).isOk

/-- `fun (n : int) => some(n)` -/
private def justIt : FuncDecl where
  docstring := "`n`, held in an option."
  name := "just-it"
  parameters := [("n", .int)]
  body := .optionSome (.varRef "n")
  resultType := .option .int

#guard (justIt.check {} []).isOk

#guard !(({ justIt with resultType := .option .string } : FuncDecl).check {} []).isOk

#guard !(({ justIt with resultType := .int } : FuncDecl).check {} []).isOk

/-- `fun => none : int` -/
private def nothing : FuncDecl where
  docstring := "Nothing, at `int`."
  name := "nothing"
  parameters := []
  body := .optionNone .int
  resultType := .option .int

#guard (nothing.check {} []).isOk

#guard !(({ nothing with resultType := .option .string } : FuncDecl).check {} []).isOk

#guard !(({ nothing with body := Expression.optionNone .string } : FuncDecl).check {} []).isOk

-- Checking agrees with inference.
#guard ((Expression.optionNone .int).check types ctx (.option .int)).isOk

#guard !((Expression.optionNone .int).check types ctx (.option .string)).isOk

#guard !((Expression.optionNone .int).check types ctx .int).isOk

#guard ((Expression.optionSome (.intLit 1)).check types ctx (.option .int)).isOk

#guard !((Expression.optionSome (.intLit 1)).check types ctx .int).isOk

#guard
  ((Expression.optionMatch (.varRef "o") (.intLit 0) "x" (.varRef "x")).check types ctx .int).isOk

/-! ### Excepts -/

#guard Ty.except .string .int == Ty.except .string .int

#guard Ty.except .string .int != Ty.except .int .string

#guard Ty.except .string .int != Ty.option .int

#guard Ty.except .string (.except .string .int) != Ty.except .string .int

-- `ok`'s annotation is the error type.
#guard (Expression.exceptOk .string (.intLit 1)).infer types ctx == some (.except .string .int)

#guard
  (Expression.exceptOk .int (.varRef "s")).infer types ctx == some (.except .int .string)

#guard
  (Expression.exceptOk .string (.varRef "p")).infer types ctx ==
    some (.except .string (.struct "Point"))

#guard
  (Expression.exceptOk (.list .string) (.intLit 1)).infer types ctx ==
    some (.except (.list .string) .int)

-- `error`'s annotation is the success type.
#guard
  (Expression.exceptError .int (.stringLit "no")).infer types ctx == some (.except .string .int)

#guard
  (Expression.exceptError (.struct "Point") (.varRef "s")).infer types ctx ==
    some (.except .string (.struct "Point"))

-- [ref:annotations_unchecked]
#guard
  (Expression.exceptOk (.struct "Nope") (.intLit 1)).infer types ctx ==
    some (.except (.struct "Nope") .int)

#guard (Expression.exceptOk .string (.varRef "nope")).infer types ctx == none

#guard (Expression.exceptError .int (.plus (.intLit 1) (.stringLit "a"))).infer types ctx == none

-- Except match.
#guard
  (Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.varRef "x")).infer types ctx ==
    some .int

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x"
          (.plus (.varRef "x") (.intLit 1))).infer types ctx ==
    some .int

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.varRef "e") "x" (.stringLit "a")).infer types ctx ==
    some .string

#guard
  (Expression.exceptMatch (.varRef "rp") "e" (.intLit 0) "q"
          (.structGet (.varRef "q") "x")).infer types ctx ==
    some .int

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.plus (.varRef "e") (.intLit 1)) "x"
          (.varRef "x")).infer types ctx ==
    none

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.varRef "e")).infer types ctx == none

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.varRef "x") "x" (.varRef "x")).infer types ctx == none

#guard
  (Expression.exceptMatch (.varRef "r") "n" (.varRef "n") "x" (.varRef "x")).infer types ctx ==
    none

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "s"
          (.plus (.varRef "s") (.intLit 1))).infer types ctx ==
    some .int

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.stringLit "a")).infer types ctx ==
    none

#guard
  (Expression.exceptMatch (.varRef "o") "e" (.intLit 0) "x" (.varRef "x")).infer types ctx == none

#guard
  (Expression.exceptMatch (.varRef "n") "e" (.intLit 0) "x" (.varRef "x")).infer types ctx == none

#guard
  (Expression.exceptMatch (.varRef "nope") "e" (.intLit 0) "x" (.varRef "x")).infer types ctx ==
    none

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.varRef "nope") "x" (.varRef "x")).infer types ctx ==
    none

#guard
  (Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.varRef "nope")).infer types ctx ==
    none

-- Comparable when both halves are.
#guard Ty.comparable types (.except .string .int)

#guard Ty.comparable types (.except .string (.struct "Point"))

#guard !Ty.comparable types (.except .string (.fn [.int] .int))

#guard !Ty.comparable types (.except (.fn [.int] .int) .int)

#guard !Ty.comparable types (.except .string (.struct "WithFn"))

#guard (Expression.equals (.varRef "r") (.exceptOk .string (.intLit 1))).infer types ctx == some .bool

#guard (Expression.equals (.varRef "r") (.exceptOk .int (.intLit 1))).infer types ctx == none

#guard (Expression.equals (.varRef "rfn") (.varRef "rfn")).infer types ctx == none

#guard (Expression.equals (.varRef "rfne") (.varRef "rfne")).infer types ctx == none

-- Never orderable (`Ty.orderable_except`).
#guard Ty.orderable (.option .int)

#guard !Ty.orderable (.except .string .int)

#guard (Expression.le (.varRef "r") (.varRef "r")).infer types ctx == none

#guard (Expression.lt (.varRef "r") (.varRef "r")).infer types ctx == none

/-- `fun (r : except string int) => match r with | error(e) => 0 | ok(x) => x + 1` -/
private def succOrFail : FuncDecl where
  docstring := "One more than what `r` holds, and `0` when it failed."
  name := "succ-or-fail"
  parameters := [("r", .except .string .int)]
  body := .exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.plus (.varRef "x") (.intLit 1))
  resultType := .int

-- Needs no type declarations.
#guard (succOrFail.check {} []).isOk

#guard !(({ succOrFail with resultType := .except .string .int } : FuncDecl).check {} []).isOk

#guard !(({ succOrFail with parameters := [("r", .option .int)] } : FuncDecl).check {} []).isOk

/-- `fun (n : int) => ok(n) : string` -/
private def okIt : FuncDecl where
  docstring := "`n`, held in a successful except."
  name := "ok-it"
  parameters := [("n", .int)]
  body := .exceptOk .string (.varRef "n")
  resultType := .except .string .int

#guard (okIt.check {} []).isOk

#guard !(({ okIt with resultType := .except .int .int } : FuncDecl).check {} []).isOk

/-- `fun (m : string) => error(m) : int` -/
private def failIt : FuncDecl where
  docstring := "`m`, held as the error of an except."
  name := "fail-it"
  parameters := [("m", .string)]
  body := .exceptError .int (.varRef "m")
  resultType := .except .string .int

#guard (failIt.check {} []).isOk

#guard !(({ failIt with body := Expression.exceptError .string (.varRef "m") } : FuncDecl).check {}
    []).isOk

-- Checking agrees with inference.
#guard ((Expression.exceptOk .string (.intLit 1)).check types ctx (.except .string .int)).isOk

#guard !((Expression.exceptOk .string (.intLit 1)).check types ctx (.except .int .int)).isOk

#guard ((Expression.exceptError .int (.stringLit "no")).check types ctx (.except .string .int)).isOk

#guard
  ((Expression.exceptMatch (.varRef "r") "e" (.intLit 0) "x" (.varRef "x")).check types ctx
      .int).isOk

/-! ### Hashmaps

Every hashmap form requires a comparable key type, since lookups compare keys.  Value types are
unconstrained.  `mbad` in `ctx` has a function-typed key. -/

#guard Ty.hashmap .string .int == Ty.hashmap .string .int

#guard Ty.hashmap .string .int != Ty.hashmap .int .string

#guard Ty.hashmap .string .int != Ty.hashmap .string .string

#guard Ty.hashmap .string .int != Ty.list .string

#guard (Expression.prim (.builtin .hashmapEmpty) [.string, .int]
    []).infer types ctx == some (.hashmap .string .int)

#guard
  (Expression.prim (.builtin .hashmapEmpty) [.int, (.list .string)] []).infer types ctx ==
    some (.hashmap .int (.list .string))

#guard
  (Expression.prim (.builtin .hashmapEmpty) [(.struct "Point"), .int] []).infer types ctx ==
    some (.hashmap (.struct "Point") .int)

-- The key type must be comparable, including through declarations.
#guard (Expression.prim (.builtin .hashmapEmpty) [(.fn [.int] .int), .int] []).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapEmpty) [(.struct "WithFn"), .int]
    []).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapEmpty) [(.list (.fn [.int] .int)), .int] []).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapEmpty) [(.hashmap .string .int), .int]
    []).infer types ctx == none

-- The value type need not be.
#guard
  (Expression.prim (.builtin .hashmapEmpty) [.string, (.fn [.int] .int)] []).infer types ctx ==
    some (.hashmap .string (.fn [.int] .int))

#guard
  (Expression.prim (.builtin .hashmapEmpty) [.string, (.struct "WithFn")] []).infer types ctx ==
    some (.hashmap .string (.struct "WithFn"))

#guard
  (Expression.prim (.builtin .hashmapEmpty) [.string, (.hashmap .string .int)]
      []).infer types ctx ==
    some (.hashmap .string (.hashmap .string .int))

-- [ref:annotations_unchecked]
#guard
  (Expression.prim (.builtin .hashmapEmpty) [.string, (.struct "Nope")] []).infer types ctx ==
    some (.hashmap .string (.struct "Nope"))

-- [ref:hashmap_not_comparable]
#guard !Ty.comparable types (.hashmap .string .int)

#guard !Ty.comparable types (.list (.hashmap .string .int))

#guard !Ty.comparable types (.option (.hashmap .string .int))

#guard Ty.comparable types (.list (.list .string))

#guard (Expression.equals (.varRef "m") (.varRef "m")).infer types ctx == none

#guard (Expression.equals (.varRef "xs") (.varRef "xs")).infer types ctx == some .bool

-- put.
#guard
  (Expression.prim (.builtin .hashmapPut) []
      [.varRef "m", .stringLit "a", .intLit 1]).infer types ctx ==
    some (.hashmap .string .int)

#guard
  (Expression.prim (.builtin .hashmapPut) []
      [.varRef "m", .varRef "s", .varRef "n"]).infer types ctx ==
    some (.hashmap .string .int)

#guard
  (Expression.prim (.builtin .hashmapPut) []
      [.varRef "mp", .varRef "s", .varRef "p"]).infer types ctx ==
    some (.hashmap .string (.struct "Point"))

#guard (Expression.prim (.builtin .hashmapPut) []
    [.varRef "m", .intLit 1, .intLit 1]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapPut) []
    [.varRef "m", .varRef "s", .varRef "s"]).infer types ctx == none

#guard
  (Expression.prim (.builtin .hashmapPut) []
      [.varRef "mfn", .varRef "s", .lam [("x", .int)] (.varRef "x")]).infer
      types ctx ==
    some (.hashmap .string (.fn [.int] .int))

#guard (Expression.prim (.builtin .hashmapPut) []
    [.varRef "xs", .stringLit "a", .intLit 1]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapPut) []
    [.varRef "p", .stringLit "a", .intLit 1]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapPut) []
    [.varRef "nope", .stringLit "a", .intLit 1]).infer types ctx == none

-- get returns an option.
#guard (Expression.prim (.builtin .hashmapGet) []
    [.varRef "m", .stringLit "a"]).infer types ctx == some (.option .int)

#guard
  (Expression.prim (.builtin .hashmapGet) [] [.varRef "mp", .varRef "s"]).infer types ctx ==
    some (.option (.struct "Point"))

#guard
  (Expression.prim (.builtin .hashmapGet) [] [.varRef "mfn", .varRef "s"]).infer types ctx ==
    some (.option (.fn [.int] .int))

#guard (Expression.prim (.builtin .hashmapGet) [] [.varRef "m", .intLit 1]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapGet) []
    [.varRef "xs", .stringLit "a"]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapGet) []
    [.varRef "nope", .stringLit "a"]).infer types ctx == none

#guard
  (Expression.optionMatch (.prim (.builtin .hashmapGet) []
      [.varRef "m", .varRef "s"]) (.intLit 0) "x"
          (.varRef "x")).infer
      types ctx ==
    some .int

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
      [.varRef "m", .lam [("k", .string), ("v", .int)] (.plus (.varRef "v") (.intLit 1))]).infer
      types ctx ==
    some (.hashmap .string .int)

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("k", .string), ("v", .int)] (.varRef "k")]).infer
      types ctx ==
    some (.hashmap .string .string)

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("k", .string), ("v", .int)] (.optionSome (.varRef "v"))]).infer
      types ctx ==
    some (.hashmap .string (.option .int))

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "mp", .lam [("k", .string), ("v", .struct "Point")] (.structGet (.varRef "v") "x")]).infer
      types ctx ==
    some (.hashmap .string .int)

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("v", .int), ("k", .string)] (.varRef "v")]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("v", .int)] (.varRef "v")]).infer types ctx == none

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("k", .string), ("v", .int), ("z", .int)] (.varRef "v")]).infer
      types ctx ==
    none

#guard (Expression.prim (.builtin .hashmapMap) []
    [.varRef "m", .varRef "f"]).infer types ctx == none

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "xs", .lam [("k", .string), ("v", .int)] (.varRef "v")]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "nope", .lam [("k", .string), ("v", .int)] (.varRef "v")]).infer
      types ctx ==
    none

#guard (Expression.prim (.builtin .hashmapMap) []
    [.varRef "m", .varRef "n"]).infer types ctx == none

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "mfn", .lam [("k", .string), ("v", .fn [.int] .int)] (.intLit 1)]).infer
      types ctx ==
    some (.hashmap .string .int)

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("k", .string), ("v", .int)] (.lam [("x", .int)] (.varRef "v"))]).infer
      types ctx ==
    some (.hashmap .string (.fn [.int] .int))

-- The key type is checked even though mapping compares no keys.
#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.varRef "mbad", .lam [("k", .fn [.int] .int), ("v", .int)] (.varRef "v")]).infer
      types ctx ==
    none

#guard
  (Expression.prim (.builtin .hashmapGet) []
      [.prim (.builtin .hashmapMap) []
          [(.varRef "m"), (.lam [("k", .string), ("v", .int)] (.varRef "k"))],
       .varRef "s"]).infer
      types ctx ==
    some (.option .string)

#guard
  (Expression.prim (.builtin .hashmapMap) []
      [.prim (.builtin .hashmapMap) []
          [(.varRef "m"), (.lam [("k", .string), ("v", .int)] (.varRef "k"))],
       .lam [("k", .string), ("v", .string)] (.intLit 0)]).infer
      types ctx ==
    some (.hashmap .string .int)

#guard
  ((Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("k", .string), ("v", .int)] (.varRef "v")]).check
      types ctx (.hashmap .string .int)).isOk

#guard
  !((Expression.prim (.builtin .hashmapMap) []
      [.varRef "m", .lam [("k", .string), ("v", .int)] (.varRef "k")]).check
        types ctx (.hashmap .string .int)).isOk

-- Tuples are comparable when all components are.
#guard Ty.tuple [.string, .int] == Ty.tuple [.string, .int]

#guard Ty.tuple [.string, .int] != Ty.tuple [.int, .string]

#guard Ty.tuple [.string, .int] != Ty.tuple [.string]

#guard Ty.tuple [.string, .int] != Ty.list .string

#guard Ty.comparable types (.tuple [.string, .int])

#guard Ty.comparable types (.tuple [])

#guard Ty.comparable types (.tuple [.string, .struct "Point"])

#guard !Ty.comparable types (.tuple [.string, .fn [.int] .int])

#guard !Ty.comparable types (.tuple [.string, .hashmap .string .int])

#guard !Ty.comparable types (.tuple [.string, .struct "WithFn"])

-- `toList` gives a list of `(key, value)` tuples.
#guard
  (Expression.prim (.builtin .hashmapToList) []
      [.varRef "m"]).infer types ctx == some (.list (.tuple [.string, .int]))

#guard
  (Expression.prim (.builtin .hashmapToList) [] [.varRef "mp"]).infer types ctx ==
    some (.list (.tuple [.string, .struct "Point"]))

#guard
  (Expression.prim (.builtin .hashmapToList) []
      [.prim (.builtin .hashmapEmpty) [.int, (.list .string)] []]).infer types ctx ==
    some (.list (.tuple [.int, .list .string]))

-- The key type is checked even though converting compares nothing.
#guard
  (Expression.prim (.builtin .hashmapToList) [] [.varRef "mfn"]).infer types ctx ==
    some (.list (.tuple [.string, .fn [.int] .int]))

#guard (Expression.prim (.builtin .hashmapToList) [] [.varRef "mbad"]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapToList) [] [.varRef "xs"]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapToList) [] [.varRef "p"]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapToList) [] [.varRef "nope"]).infer types ctx == none

#guard (Expression.prim (.builtin .hashmapToList) []
    [.prim (.builtin .hashmapGet) [] [(.varRef "m"), (.varRef "s")]]).infer types ctx == none

-- The resulting list is comparable when the key and value types are.
#guard
  (Expression.prim (.builtin .listReverse) []
      [.prim (.builtin .hashmapToList) [] [(.varRef "m")]]).infer types ctx ==
    some (.list (.tuple [.string, .int]))

#guard
  (Expression.equals (.prim (.builtin .hashmapToList) []
      [.varRef "m"]) (.lnil (.tuple [.string, .int]))).infer types
      ctx ==
    some .bool

#guard
  (Expression.equals (.prim (.builtin .hashmapToList) [] [.varRef "mfn"])
          (.lnil (.tuple [.string, .fn [.int] .int]))).infer
      types ctx ==
    none

#guard
  ((Expression.prim (.builtin .hashmapToList) []
      [.varRef "m"]).check types ctx (.list (.tuple [.string, .int]))).isOk

#guard
  !((Expression.prim (.builtin .hashmapToList) []
      [.varRef "m"]).check types ctx (.list (.tuple [.int, .string]))).isOk

/-- `fun (m : hashmap string int) => toList m == [: tuple(string, int)]` -/
private def isEmpty : FuncDecl where
  docstring := "Whether `m` binds nothing."
  name := "is-empty"
  parameters := [("m", .hashmap .string .int)]
  body := .equals (.prim (.builtin .hashmapToList) []
      [.varRef "m"]) (.lnil (.tuple [.string, .int]))
  resultType := .bool

-- Comparing maps requires converting to lists first.
#guard (isEmpty.check {} []).isOk

#guard
  !(({ isEmpty with body := Expression.equals (.varRef "m") (.prim (.builtin .hashmapEmpty) [.string, .int] []) } :
            FuncDecl).check
        {} []).isOk

#guard
  (Expression.prim (.builtin .hashmapGet) []
      [.prim (.builtin .hashmapPut) []
          [(.varRef "m"), (.varRef "s"), (.intLit 1)], .varRef "s"]).infer
      types ctx ==
    some (.option .int)

#guard
  (Expression.prim (.builtin .hashmapPut) []
      [.prim (.builtin .hashmapPut) [] [(.varRef "m"), (.stringLit "a"), (.intLit 1)],
       .stringLit "b", .intLit 2]).infer
      types ctx ==
    some (.hashmap .string .int)

#guard
  (Expression.lcons (.varRef "m") (.lnil (.hashmap .string .int))).infer types ctx ==
    some (.list (.hashmap .string .int))

#guard
  (Expression.optionSome (.varRef "m")).infer types ctx == some (.option (.hashmap .string .int))

#guard
  (Expression.prim (.builtin .hashmapPut) []
      [.prim (.builtin .hashmapEmpty) [.string, (.hashmap .string .int)] [], .varRef "s",
       .varRef "m"]).infer
      types ctx ==
    some (.hashmap .string (.hashmap .string .int))

#guard
  (Expression.lam [("y", .hashmap .string .int)] (.varRef "y")).infer types ctx ==
    some (.fn [.hashmap .string .int] (.hashmap .string .int))

/-- `fun (m : hashmap string int) (k : string) => match m[k] with | none => 0 | some(x) => x` -/
private def getOr : FuncDecl where
  docstring := "What `k` is bound to in `m`, and `0` when it is bound to nothing."
  name := "get-or"
  parameters := [("m", .hashmap .string .int), ("k", .string)]
  body := .optionMatch (.prim (.builtin .hashmapGet) []
      [.varRef "m", .varRef "k"]) (.intLit 0) "x" (.varRef "x")
  resultType := .int

-- Needs no type declarations.
#guard (getOr.check {} []).isOk

#guard !(({ getOr with resultType := .option .int } : FuncDecl).check {} []).isOk

#guard
  !(({ getOr with parameters := [("m", .hashmap .string .string), ("k", .string)] } :
            FuncDecl).check
        {} []).isOk

#guard
  !(({ getOr with parameters := [("m", .hashmap .int .int), ("k", .string)] } : FuncDecl).check {}
        []).isOk

#guard
  !(({ getOr with parameters := [("m", .list .int), ("k", .string)] } : FuncDecl).check {} []).isOk

/-- `fun (m : hashmap string int) (k : string) (v : int) => Map.insert(m, k, v)` -/
private def bind : FuncDecl where
  docstring := "`m` with `k` bound to `v`."
  name := "bind"
  parameters := [("m", .hashmap .string .int), ("k", .string), ("v", .int)]
  body := .prim (.builtin .hashmapPut) [] [.varRef "m", .varRef "k", .varRef "v"]
  resultType := .hashmap .string .int

#guard (bind.check {} []).isOk

#guard !(({ bind with resultType := .hashmap .string .string } : FuncDecl).check {} []).isOk

#guard
  !(({ bind with
        body := Expression.prim (.builtin .hashmapPut) [] [.varRef "m", .varRef "v", .varRef "k"] } :
            FuncDecl).check
        {} []).isOk

-- Checking agrees with inference.
#guard ((Expression.prim (.builtin .hashmapEmpty) [.string, .int]
    []).check types ctx (.hashmap .string .int)).isOk

#guard !((Expression.prim (.builtin .hashmapEmpty) [.string, .int]
    []).check types ctx (.hashmap .int .string)).isOk

#guard
  !((Expression.prim (.builtin .hashmapEmpty) [(.fn [.int] .int), .int] []).check types ctx
        (.hashmap (.fn [.int] .int) .int)).isOk

#guard ((Expression.prim (.builtin .hashmapGet) []
    [.varRef "m", .varRef "s"]).check types ctx (.option .int)).isOk

#guard !((Expression.prim (.builtin .hashmapGet) []
    [.varRef "m", .varRef "s"]).check types ctx .int).isOk

#guard
  ((Expression.prim (.builtin .hashmapPut) []
      [.varRef "m", .varRef "s", .varRef "n"]).check types ctx
      (.hashmap .string .int)).isOk

/-! ## The tuple forms -/

#guard
  (Expression.tupleNew [.stringLit "a", .intLit 1]).infer types ctx == some (.tuple [.string, .int])

#guard
  (Expression.tupleNew [.intLit 1, .stringLit "a"]).infer types ctx == some (.tuple [.int, .string])

#guard (Expression.tupleNew []).infer types ctx == some (.tuple [])

#guard (Expression.tupleNew [.intLit 1]).infer types ctx == some (.tuple [.int])

#guard
  (Expression.tupleNew [.varRef "s", .varRef "n", .varRef "flag"]).infer types ctx ==
    some (.tuple [.string, .int, .bool])

#guard
  (Expression.tupleNew [.varRef "p", .varRef "xs"]).infer types ctx ==
    some (.tuple [.struct "Point", .list .int])

#guard (Expression.tupleNew [.varRef "s", .varRef "nope"]).infer types ctx == none

#guard (Expression.tupleNew [.plus (.varRef "s") (.intLit 1)]).infer types ctx == none

-- Components need not be comparable.
#guard
  (Expression.tupleNew [.varRef "s", .lam [("x", .int)] (.varRef "x")]).infer types ctx ==
    some (.tuple [.string, .fn [.int] .int])

#guard (Expression.tupleNew [.varRef "m"]).infer types ctx == some (.tuple [.hashmap .string .int])

-- `tupleGet`.
#guard (Expression.tupleGet (.varRef "tu") 0).infer types ctx == some .string

#guard (Expression.tupleGet (.varRef "tu") 1).infer types ctx == some .int

#guard (Expression.tupleGet (.varRef "tu3") 0).infer types ctx == some .int

#guard (Expression.tupleGet (.varRef "tu3") 1).infer types ctx == some .string

#guard (Expression.tupleGet (.varRef "tu3") 2).infer types ctx == some .bool

#guard (Expression.tupleGet (.varRef "tufn") 1).infer types ctx == some (.fn [.int] .int)

-- Out-of-range indices are type errors.
#guard (Expression.tupleGet (.varRef "tu") 2).infer types ctx == none

#guard (Expression.tupleGet (.varRef "tu3") 3).infer types ctx == none

#guard (Expression.tupleGet (.varRef "tue") 0).infer types ctx == none

-- The operand must be a tuple, not a list.
#guard (Expression.tupleGet (.varRef "xs") 0).infer types ctx == none

#guard (Expression.tupleGet (.varRef "p") 0).infer types ctx == none

#guard (Expression.tupleGet (.varRef "m") 0).infer types ctx == none

#guard (Expression.tupleGet (.varRef "nope") 0).infer types ctx == none

#guard (Expression.tupleGet (.tupleNew [.varRef "s", .varRef "n"]) 1).infer types ctx == some .int

#guard
  (Expression.tupleNew [.tupleNew [.intLit 1], .varRef "s"]).infer types ctx ==
    some (.tuple [.tuple [.int], .string])

#guard
  (Expression.tupleGet (.tupleGet (.tupleNew [.varRef "tu"]) 0) 0).infer types ctx == some .string

#guard (Expression.plus (.tupleGet (.varRef "tu") 1) (.intLit 1)).infer types ctx == some .int

#guard
  (Expression.lcons (.varRef "tu") (.lnil (.tuple [.string, .int]))).infer types ctx ==
    some (.list (.tuple [.string, .int]))

#guard
  (Expression.structGet (.tupleGet (.tupleNew [.varRef "p"]) 0) "x").infer types ctx == some .int

-- A pair holding a hashmap is not comparable; `toList`'s pairs are.
#guard (Expression.equals (.varRef "tu") (.varRef "tu")).infer types ctx == some .bool

#guard (Expression.equals (.varRef "tue") (.varRef "tue")).infer types ctx == some .bool

#guard (Expression.equals (.varRef "tufn") (.varRef "tufn")).infer types ctx == none

#guard
  (Expression.equals (.tupleNew [.varRef "m"]) (.tupleNew [.varRef "m"])).infer types ctx == none

#guard
  (Expression.equals (.prim (.builtin .hashmapToList) []
      [.varRef "m"]) (.tupleNew [.varRef "s", .varRef "n"])).infer
      types ctx ==
    none

#guard
  (Expression.equals (.prim (.builtin .hashmapToList) [] [.varRef "m"])
          (.lcons (.tupleNew [.varRef "s", .varRef "n"]) (.lnil (.tuple [.string, .int])))).infer
      types ctx ==
    some .bool

/-- `fun (m : hashmap string int) (k : string) => tuple(m, k).0[tuple(m, k).1]` -/
private def roundTrip : FuncDecl where
  docstring := "What `k` is bound to in `m`, by way of a tuple holding both."
  name := "round-trip"
  parameters := [("m", .hashmap .string .int), ("k", .string)]
  body :=
    .let_ "pair" (.tupleNew [.varRef "m", .varRef "k"])
      (.prim (.builtin .hashmapGet) [] [.tupleGet (.varRef "pair") 0, .tupleGet (.varRef "pair") 1])
  resultType := .option .int

-- Needs no type declarations.
#guard (roundTrip.check {} []).isOk

#guard !(({ roundTrip with resultType := .int } : FuncDecl).check {} []).isOk

#guard
  !(({ roundTrip with
              body :=
                .let_ "pair" (.tupleNew [.varRef "k", .varRef "m"])
                  (.prim (.builtin .hashmapGet) []
                      [.tupleGet (.varRef "pair") 0, .tupleGet (.varRef "pair") 1]) } :
            FuncDecl).check
        {} []).isOk

-- Checking agrees with inference.
#guard
  ((Expression.tupleNew [.varRef "s", .varRef "n"]).check types ctx (.tuple [.string, .int])).isOk

#guard
  !((Expression.tupleNew [.varRef "s", .varRef "n"]).check types ctx (.tuple [.int, .string])).isOk

#guard !((Expression.tupleNew [.varRef "s", .varRef "n"]).check types ctx (.tuple [.string])).isOk

#guard ((Expression.tupleGet (.varRef "tu") 0).check types ctx .string).isOk

#guard !((Expression.tupleGet (.varRef "tu") 0).check types ctx .int).isOk

/-! ## Unreachable branches -/

-- Any annotation is accepted.
#guard (Expression.unreachable .int "nope").infer types ctx == some .int

#guard (Expression.unreachable (.struct "Point") "nope").infer types ctx == some (.struct "Point")

#guard (Expression.unreachable (.fn [.int] .int) "nope").infer types ctx == some (.fn [.int] .int)

#guard
  (Expression.unreachable (.hashmap (.fn [.int] .int) .int) "nope").infer types ctx ==
    some (.hashmap (.fn [.int] .int) .int)

#guard (Expression.unreachable (.struct "Nope") "nope").infer types ctx == some (.struct "Nope")

#guard (Expression.unreachable .int "nope").infer {} [] == some .int

-- On a branch, the annotation must match the other branches.
#guard
  (Expression.ite (.varRef "flag") (.varRef "n") (.unreachable .int "nope")).infer types ctx ==
    some .int

#guard
  (Expression.ite (.varRef "flag") (.unreachable .int "nope") (.varRef "n")).infer types ctx ==
    some .int

#guard
  (Expression.ite (.varRef "flag") (.varRef "s") (.unreachable .int "nope")).infer types ctx == none

#guard
  (Expression.ite (.varRef "flag") (.unreachable .int "a") (.unreachable .int "b")).infer types
      ctx ==
    some .int

#guard
  (Expression.ite (.varRef "flag") (.unreachable .int "a") (.unreachable .string "b")).infer types
      ctx ==
    none

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Green", [], .unreachable .int "nope"),
            ("Blue", [], .intLit 1)]).infer
      types ctx ==
    some .int

#guard
  (Expression.indMatch (.varRef "c")
          [("Red", [], .intLit 0), ("Green", [], .unreachable .string "nope"),
            ("Blue", [], .intLit 1)]).infer
      types ctx ==
    none

#guard
  (Expression.optionMatch (.varRef "o") (.unreachable .int "nope") "x" (.varRef "x")).infer types
      ctx ==
    some .int

#guard (Expression.plus (.varRef "n") (.unreachable .int "nope")).infer types ctx == some .int

#guard (Expression.plus (.varRef "n") (.unreachable .string "nope")).infer types ctx == none

#guard
  (Expression.app (.varRef "f") [.unreachable .int "nope", .varRef "s"]).infer types ctx ==
    some .int

#guard
  (Expression.structNew "Point" [("x", .unreachable .int "nope"), ("y", .intLit 2)]).infer types
      ctx ==
    some (.struct "Point")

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

#guard !(({ pred with resultType := .string } : FuncDecl).check {} []).isOk

-- Checking agrees with inference.
#guard ((Expression.unreachable .int "nope").check types ctx .int).isOk

#guard !((Expression.unreachable .int "nope").check types ctx .string).isOk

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
  message ((Expression.plus (.intLit 1) (.varRef "s")).check types ctx .int) ==
    "the right operand of `+` has type string where int was expected"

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
          [.varRef "xs", .lam [("x", .string)] (.lnil .int)]).check types ctx
        (.list .int)) ==
    "operand 2 of `List.flatMap` has type (string) -> list int where (int) -> list 'b was expected"

#guard
  message
      ((Expression.prim (.builtin .listFlatMap) []
          [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).check types ctx
        (.list .int)) ==
    "operand 2 of `List.flatMap` has type (int) -> int where (int) -> list 'b was expected"

#guard
  message
      ((Expression.prim (.builtin .listSortOn) []
          [.varRef "xs", .lam [("x", .string)] (.varRef "x")]).check types ctx
        (.list .int)) ==
    "operand 2 of `List.sortOn` has type (string) -> string where (int) -> 'b was expected"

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
  message
      ((Expression.prim (.builtin .listSortBy) []
          [.varRef "xs", .lam [("a", .int), ("b", .int)] (.plus (.varRef "a") (.varRef "b"))]).check types ctx
        (.list .int)) ==
    "operand 2 of `List.sortBy` has type (int, int) -> int where (int, int) -> bool was \
      expected"

#guard
  message
      ((Expression.prim (.builtin .listFindIndex) []
          [.varRef "xs", .lam [("x", .string)] (.boolLit true)]).check
        types ctx (.option .int)) ==
    "operand 2 of `List.findIndex` has type (string) -> bool where (int) -> bool was expected"

#guard
  message
      ((Expression.prim (.builtin .listFindIndex) []
          [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).check types ctx
        (.option .int)) ==
    "operand 2 of `List.findIndex` has type (int) -> int where (int) -> bool was expected"

#guard
  message
      ((Expression.prim (.builtin .listFilter) []
          [.varRef "xs", .lam [("x", .string)] (.boolLit true)]).check types
        ctx (.list .int)) ==
    "operand 2 of `List.filter` has type (string) -> bool where (int) -> bool was expected"

#guard
  message
      ((Expression.prim (.builtin .listFilter) []
          [.varRef "xs", .lam [("x", .int)] (.varRef "x")]).check types ctx
        (.list .int)) ==
    "operand 2 of `List.filter` has type (int) -> int where (int) -> bool was expected"

#guard
  message ((Expression.prim (.builtin .listIndex) []
      [.varRef "n", .intLit 0]).check types ctx (.option .int)) ==
    "operand 1 of `List.get?` has type int where list 'a was expected"

#guard
  message ((Expression.prim (.builtin .listIndex) []
      [.varRef "xs", .varRef "s"]).check types ctx (.option .int)) ==
    "operand 2 of `List.get?` has type string where int was expected"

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
  message ((Expression.lt (.intLit 1) (.varRef "s")).check types ctx .bool) ==
    "the right operand of `<` has type string where int was expected"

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
