module

public import LgtmDeepLean.Extract.Test.Gen

/-! # Per-form templates

A test `Program` with one public function per `Expression` form (several instances of the
polymorphic ones, each at random types), plus the hashmap-order functions.  Each template carries a
generator for its arguments, biased so that equalities hold, keys are found and generated function
tables are hit. -/

@[expose] public section

namespace Extract.Test

def testStructs : List StructDecl := [
  { name := "Point", fields := [("x", .int), ("y", .int), ("label", .string)] },
  { name := "Boxed", isPublic := true,
    fields := [("flag", .option .bool), ("items", .option (.list .int)),
      ("nested", .option (.option .int)), ("pt", .struct "Point"), ("shape", .ind "Shape")] },
  { name := "Holder",
    fields := [("table", .hashmap .string (.list .int)), ("fnField", .fn [.int] (.option .bool)),
      ("color", .ind "Color")] }]

def testInductives : List InductiveDecl := [
  { name := "Shape", constructors := [("Empty", []), ("Circle", [.int]), ("Rect", [.int, .string]),
      ("Nest", [.option .int, .list (.option .bool)])] },
  { name := "Color", isPublic := true, constructors := [("Red", []), ("Green", []), ("Blue", [])] },
  { name := "Tree", constructors := [("Leaf", []), ("Node", [.ind "Tree", .int, .ind "Tree"])] }]

def testUniverse : TyUniverse :=
  { comparableStructs := ["Point", "Boxed"], otherStructs := ["Holder"],
    inductives := ["Shape", "Color", "Tree"] }

def testTypeDecls : TypeDecls :=
  { ss := testStructs.map fun d => (d.name, d), is := testInductives.map fun d => (d.name, d) }

/-- A test function and how to draw its arguments. -/
structure Template where
  property : String
  decl : FuncDecl
  args : Gen (List Value)

/-- Templates and helper functions built so far. -/
structure TB.State where
  templates : Array Template := #[]
  helpers : Array FuncDecl := #[]

abbrev TB := StateT TB.State Gen

namespace TB

def td : TypeDecls := testTypeDecls
def cfg : ValCfg := {}

def gv (t : Ty) : Gen Value := genValue td cfg cfg.depth t

def fnValue (ps : List Ty) (r : Ty) (pool : List (List Value)) : Gen Value := do
  Gen.liftE ((← genFn td cfg cfg.depth ps r pool).toValue td)

def addHelper (d : FuncDecl) : TB Unit :=
  modify fun s => { s with helpers := s.helpers.push d }

/-- Add a public template `NAME_I` with body `body`; its result type is inferred. -/
def add (property form : String) (i : Nat) (ps : List (String × Ty)) (body : Expression)
    (args : Option (Gen (List Value)) := none) : TB Unit := do
  let s ← get
  let name := s!"{form}_{i}"
  let ctx := ps ++ Globals.types (s.helpers.toList.map fun d => (d.name, d))
  let rt ← match body.inferE td ctx with
    | .ok t => pure t
    | .error m => Gen.fail s!"template {name}: {m}"
  let decl : FuncDecl :=
    { docstring := "", name, parameters := ps, body, resultType := rt, isPublic := true }
  let args := args.getD (genArgs td cfg (ps.map (·.2)))
  set { s with templates := s.templates.push { property, decl, args } }

def v (x : String) : Expression := .varRef x

def elems : Value → List Value
  | .list vs => vs
  | _ => []

def keysOf : Value → List Value
  | .hashmap kvs => kvs.map (·.1)
  | _ => []

/-- Two values of `t`, equal half the time. -/
def pairBiased (t : Ty) : Gen (List Value) := do
  let a ← gv t
  let b ← if ← Gen.chance 1 2 then pure a else gv t
  return [a, b]

/-- A key of `m`, or a fresh one. -/
def keyBiased (k : Ty) (m : Value) : Gen Value := do
  let ks := keysOf m
  if !ks.isEmpty && (← Gen.chance 2 3) then Gen.pick ks else gv k

/-- A list and a function on its elements whose table is keyed by them. -/
def listAndFn (t : Ty) (ps : Nat) (r : Ty) : Gen (List Value) := do
  let l ← gv (.list t)
  let es := elems l
  let pool := if ps == 1 then es.map ([·]) else es.flatMap fun a => es.map fun b => [a, b]
  return [l, ← fnValue (List.replicate ps t) r pool]

/-- The forms whose types are drawn at random, once per instance. -/
def polymorphic (i : Nat) : TB Unit := do
  let u := testUniverse
  let anyTy : Gen Ty := genTy u 2
  let T ← anyTy
  let U ← anyTy
  let E ← anyTy
  let C ← genCmpTy u 2
  let O ← genOrdTy 2
  let f := "forms"
  -- Functions and binding
  add f "lam" i [("a", T), ("b", U)] (.app (.lam [("x", T)] (.tupleNew [v "x", v "b"])) [v "a"])
  add f "lamShadow" i [("a", T), ("b", U)]
    (.app (.lam [("a", U), ("unused", T)] (v "a")) [v "b", v "a"])
  addHelper { docstring := "The identity.", name := s!"ident_{i}", parameters := [("x", T)],
              body := v "x", resultType := T }
  add f "appGlobal" i [("a", T)] (.app (v s!"ident_{i}") [v "a"])
  add f "appGlobalValue" i [("a", T)]
    (.app (.lam [("g", .fn [T] T)] (.app (v "g") [v "a"])) [v s!"ident_{i}"])
  add f "appParam" i [("f", .fn [C] U), ("a", C)] (.app (v "f") [v "a"]) (some do
    let a ← gv C
    return [← fnValue [C] U [[a]], a])
  add f "let" i [("a", T), ("b", U)] (.let_ "x" (v "a") (.tupleNew [v "b", v "x"]))
  add f "letShadow" i [("a", T), ("b", U)] (.let_ "a" (v "b") (.let_ "unused" (v "a") (v "a")))
  add f "varRef" i [("t", T)] (v "t")
  add f "ite" i [("c", .bool), ("a", T), ("b", T)] (.ite (v "c") (v "a") (v "b"))
  -- Comparisons
  add f "equals" i [("a", C), ("b", C)] (.equals (v "a") (v "b")) (some (pairBiased C))
  add f "lt" i [("a", O), ("b", O)] (.lt (v "a") (v "b")) (some (pairBiased O))
  add f "le" i [("a", O), ("b", O)] (.le (v "a") (v "b")) (some (pairBiased O))
  -- Options, starting with the boxing cases
  let OT ← if i < 3 then pure [Ty.bool, .list .int, .option .int][i]! else anyTy
  add f "optionNone" i [] (.optionNone OT)
  add f "optionSome" i [("a", OT)] (.optionSome (v "a"))
  add f "optionMatch" i [("o", .option OT), ("d", OT)] (.optionMatch (v "o") (v "d") "x" (v "x"))
  add f "optionMatchUnused" i [("o", .option OT)]
    (.optionMatch (v "o") (.boolLit false) "x" (.boolLit true))
  add f "optionMatchExpr" i [("a", OT), ("d", OT), ("c", .bool)]
    (.optionMatch (.ite (v "c") (.optionSome (v "a")) (.optionNone OT)) (.tupleNew [v "d", v "d"])
      "x" (.tupleNew [v "x", v "a"]))
  -- Excepts
  add f "exceptOk" i [("a", T)] (.exceptOk E (v "a"))
  add f "exceptError" i [("a", E)] (.exceptError T (v "a"))
  add f "exceptMatch" i [("r", .except E T)]
    (.exceptMatch (v "r") "x" (.tupleNew [.optionSome (v "x"), .optionNone T])
      "y" (.tupleNew [.optionNone E, .optionSome (v "y")]))
  -- Lists
  add f "lnil" i [] (.lnil T)
  add f "lcons" i [("a", T), ("l", .list T)] (.lcons (v "a") (v "l"))
  add f "listMatch" i [("l", .list T), ("d", T)]
    (.listMatch (v "l") (.tupleNew [v "d", .lnil T]) "h" "t" (.tupleNew [v "h", v "t"]))
  add f "listMatchShadow" i [("l", .list T), ("d", T)] (.listMatch (v "l") (v "d") "h" "h" (v "h"))
  add f "listIndex" i [("l", .list T), ("i", .int)] (.prim (.builtin .listIndex) []
      [v "l", v "i"]) (some do
    return [← gv (.list T), .int (← Gen.int (-2) 4)])
  add f "listLength" i [("l", .list T)] (.prim (.builtin .listLength) [] [v "l"])
  add f "listReverse" i [("l", .list T)] (.prim (.builtin .listReverse) [] [v "l"])
  -- Arrays
  add f "arrayFromList" i [("l", .list T)] (.prim (.builtin .arrayFromList) [] [v "l"])
  add f "arrayToList" i [("a", .array T)] (.prim (.builtin .arrayToList) [] [v "a"])
  add f "arrayIndex" i [("a", .array T), ("i", .int)] (.prim (.builtin .arrayIndex) []
      [v "a", v "i"]) (some do
    return [← gv (.array T), .int (← Gen.int (-2) 4)])
  let LC ← genCmpTy u 1
  add f "listFilter" i [("l", .list LC), ("f", .fn [LC] .bool)] (.prim (.builtin .listFilter) []
      [v "l", v "f"])
    (some (listAndFn LC 1 .bool))
  add f "listMap" i [("l", .list LC), ("f", .fn [LC] U)] (.prim (.builtin .listMap) []
      [v "l", v "f"])
    (some (listAndFn LC 1 U))
  add f "listMapExpr" i [("a", LC), ("l", .list LC), ("f", .fn [LC] U)]
    (.prim (.builtin .listMap) [] [.lcons (v "a") (v "l"), .app (.lam [] (v "f")) []]) (some do
      return (← gv LC) :: (← listAndFn LC 1 U))
  add f "listFlatMap" i [("l", .list LC), ("f", .fn [LC] (.list U))] (.prim (.builtin .listFlatMap) [] [v "l", v "f"])
    (some (listAndFn LC 1 (.list U)))
  add f "listFindIndex" i [("l", .list LC), ("f", .fn [LC] .bool)] (.prim (.builtin .listFindIndex) [] [v "l", v "f"])
    (some (listAndFn LC 1 .bool))
  add f "listSortOn" i [("l", .list LC), ("f", .fn [LC] O)] (.prim (.builtin .listSortOn) []
      [v "l", v "f"])
    (some (listAndFn LC 1 O))
  add f "listSortBy" i [("l", .list LC), ("f", .fn [LC, LC] .bool)] (.prim (.builtin .listSortBy) []
      [v "l", v "f"])
    (some (listAndFn LC 2 .bool))
  add f "listFoldl" i [("l", .list LC), ("a", U), ("f", .fn [U, LC] U)]
    (.prim (.builtin .listFoldl) [] [v "l", v "a", v "f"])
  -- Hashmaps
  let K ← genCmpTy u 1
  let V ← anyTy
  let W ← anyTy
  add f "hashmapEmpty" i [] (.prim (.builtin .hashmapEmpty) [K, V] [])
  add f "hashmapPut" i [("m", .hashmap K V), ("k", K), ("x", V)] (.prim (.builtin .hashmapPut) []
      [v "m", v "k", v "x"])
    (some do
      let m ← gv (.hashmap K V)
      return [m, ← keyBiased K m, ← gv V])
  add f "hashmapGet" i [("m", .hashmap K V), ("k", K)] (.prim (.builtin .hashmapGet) []
      [v "m", v "k"]) (some do
    let m ← gv (.hashmap K V)
    return [m, ← keyBiased K m])
  add f "hashmapMap" i [("m", .hashmap K V), ("f", .fn [K, V] W)] (.prim (.builtin .hashmapMap) []
      [v "m", v "f"])
    (some do
      let m ← gv (.hashmap K V)
      let pool := match m with
        | .hashmap kvs => kvs.map fun (k, x) => [k, x]
        | _ => []
      return [m, ← fnValue [K, V] W pool])
  add f "hashmapToList" i [("m", .hashmap K V)] (.prim (.builtin .hashmapToList) [] [v "m"])
  -- Tuples
  add f "tupleNew" i [("a", T), ("b", U), ("c", E)] (.tupleNew [v "c", v "a", v "b"])
  let TS ← Gen.listOf (← Gen.nat 1 4) anyTy
  add f "tupleGet" i [("p", .tuple TS)] (.tupleGet (v "p") (← Gen.nat 0 (TS.length - 1)))
  -- Unreachable, in error mode a signal
  add f "unreachable" i [("c", .bool), ("a", T)] (.ite (v "c") (.unreachable T "test: c held") (v "a"))
  add f "unreachableMatch" i [("o", .option T)]
    (.optionMatch (v "o") (.unreachable T "test: none") "x" (v "x"))

def treeSumDecl : FuncDecl where
  docstring := "Sum a tree."
  name := "treeSum"
  parameters := [("tr", .ind "Tree")]
  resultType := .int
  body := .indMatch (v "tr") [
    ("Leaf", [], .intLit 0),
    ("Node", ["l", "n", "r"], .plus (.app (v "treeSum") [v "l"])
      (.plus (v "n") (.app (v "treeSum") [v "r"])))]

/-- Put each binding of `ops` into `m` in turn. -/
def putAllDecl (name : String) (K V : Ty) : FuncDecl where
  docstring := "Put each binding in turn."
  name := name
  parameters := [("m", .hashmap K V), ("ops", .list (.tuple [K, V]))]
  resultType := .hashmap K V
  body := .listMatch (v "ops") (v "m") "h" "t"
    (.app (v name) [.prim (.builtin .hashmapPut) []
        [v "m", .tupleGet (v "h") 0, .tupleGet (v "h") 1], v "t"])

/-- The forms at fixed types. -/
def monomorphic : TB Unit := do
  let f := "forms"
  add f "boolLit" 0 [] (.tupleNew [.boolLit true, .boolLit false])
  add f "boolAnd" 0 [("a", .bool), ("b", .bool)] (.boolAnd (v "a") (v "b"))
  add f "boolOr" 0 [("a", .bool), ("b", .bool)] (.boolOr (v "a") (v "b"))
  add f "boolNot" 0 [("a", .bool)] (.boolNot (v "a"))
  add f "intLit" 0 [] (.tupleNew [.intLit 0, .intLit (-7), .intLit (2 ^ 70), .intLit (-(2 ^ 64))])
  add f "plus" 0 [("a", .int), ("b", .int)] (.plus (v "a") (v "b"))
  add f "minus" 0 [("a", .int), ("b", .int)] (.minus (v "a") (v "b"))
  add f "min" 0 [("a", .int), ("b", .int)] (.prim (.builtin .intMin) [] [v "a", v "b"])
  add f "max" 0 [("a", .int), ("b", .int)] (.prim (.builtin .intMax) [] [v "a", v "b"])
  add f "stringLit" 0 []
    (.tupleNew ([("", 0), ("a\"b\\c", 0), ("é λ", 0), ("line\nbreak", 0), ("tab\t", 0),
      ("it's `q'", 0)].map fun (s, _) => .stringLit s))
  add f "stringLength" 0 [("s", .string)] (.prim (.builtin .stringLength) [] [v "s"])
  -- Paths built from components that hit every case, including `\` and `~`, which only `/` splits.
  add f "filePathFileName" 0 [("s", .string)] (.prim (.builtin .filePathFileName) []
      [v "s"]) (some do
    let n ← Gen.nat 0 4
    let parts ← Gen.listOf n (Gen.pick ["", ".", "..", "a", "b.txt", ".x", "...", "é λ", "a\\b",
      "~", "c:"])
    return [.string ("/".intercalate parts)])
  add f "tupleEmpty" 0 [] (.tupleNew [])
  -- Comparisons and sort keys at the types where boxing matters.
  let ords : List Ty := [.option .int, .option (.list .int), .option (.option .int),
    .option (.option (.list .string)), .list (.option .int), .list .string,
    .tuple [.option (.list .string), .int], .string]
  for (O, j) in ords.zipIdx do
    add f "ltAt" j [("a", O), ("b", O)] (.lt (v "a") (v "b")) (some (pairBiased O))
    add f "leAt" j [("a", O), ("b", O)] (.le (v "a") (v "b")) (some (pairBiased O))
    add f "equalsAt" j [("a", O), ("b", O)] (.equals (v "a") (v "b")) (some (pairBiased O))
    add f "listSortOnAt" j [("l", .list .int), ("f", .fn [.int] O)] (.prim (.builtin .listSortOn) []
        [v "l", v "f"])
      (some (listAndFn .int 1 O))
  -- Structs
  for sd in testStructs do
    let fs ← Gen.shuffle sd.fields
    add f s!"structNew{sd.name}" 0 sd.fields (.structNew sd.name (fs.map fun (x, _) => (x, v x)))
    for (x, _) in sd.fields do
      add f s!"structGet{sd.name}_{x}" 0 [("s", .struct sd.name)] (.structGet (v "s") x)
    for j in [0:3] do
      let n ← Gen.nat 1 sd.fields.length
      let fs := (← Gen.shuffle sd.fields).take n
      -- A field given twice keeps its first value.
      let dup := if j == 2 then fs.take 1 else []
      let ps := fs.map (fun (x, t) => (s!"n_{x}", t)) ++ dup.map fun (x, t) => (s!"d_{x}", t)
      add f s!"structUpdate{sd.name}" j (("s", .struct sd.name) :: ps)
        (.structUpdate (v "s") (fs.map (fun (x, _) => (x, v s!"n_{x}")) ++
          dup.map fun (x, _) => (x, v s!"d_{x}")))
  -- Inductives
  for d in testInductives do
    for (c, ts) in d.constructors do
      let ps := ts.zipIdx.map fun (t, j) => (s!"a{j}", t)
      add f s!"indNew{d.name}{c}" 0 ps (.indNew d.name c (ps.map (v ·.1)))
  let shapeAlts ← Gen.shuffle [
    ("Empty", [], Expression.intLit 0),
    ("Circle", ["r"], v "r"),
    ("Rect", ["w", "s"], .plus (v "w") (.prim (.builtin .stringLength) [] [v "s"])),
    ("Nest", ["o", "l"], .prim (.builtin .listLength) [] [v "l"])]
  add f "indMatchShape" 0 [("s", .ind "Shape")] (.indMatch (v "s") shapeAlts)
  add f "indMatchExpr" 0 [("a", .int)]
    (.indMatch (.indNew "Shape" "Circle" [.plus (v "a") (.intLit 1)]) shapeAlts)
  add f "indMatchColor" 0 [("c", .ind "Color")] (.indMatch (v "c") [
    ("Green", [], .stringLit "green"), ("Red", [], .stringLit "red"), ("Blue", [], .stringLit "blue")])
  addHelper treeSumDecl
  add f "indMatchTree" 0 [("tr", .ind "Tree")] (.app (v "treeSum") [v "tr"])

/-- Hashmap order: random puts, including re-puts, then `toList`. -/
def hashmapOrder (i : Nat) : TB Unit := do
  let u := testUniverse
  let K ← Gen.weighted [(2, pure .int), (2, pure .string), (1, genCmpTy u 1)]
  let V ← genTy u 1
  let W ← genTy u 1
  let op := Ty.tuple [K, V]
  let putAll := s!"putAll_{i}"
  addHelper (putAllDecl putAll K V)
  -- Few distinct keys, so most puts are re-puts.
  let ops : Gen Value := do
    let keys ← Gen.listOf 3 (gv K)
    let n ← Gen.nat 0 12
    return .list (← Gen.listOf n do return .tuple [← Gen.pick keys, ← gv V])
  let built := Expression.app (v putAll) [.prim (.builtin .hashmapEmpty) [K, V] [], v "ops"]
  let p := "hashmap-order"
  add p "hmBuild" i [("ops", .list op)] built (some do return [← ops])
  add p "hmOrder" i [("ops", .list op)] (.prim (.builtin .hashmapToList) []
      [built]) (some do return [← ops])
  add p "hmMapOrder" i [("ops", .list op), ("f", .fn [K, V] W)]
    (.prim (.builtin .hashmapToList) []
        [.prim (.builtin .hashmapMap) []
            [built, (v "f")]]) (some do return [← ops, ← fnValue [K, V] W []])
  add p "hmPutOnto" i [("m", .hashmap K V), ("ops", .list op)]
    (.prim (.builtin .hashmapToList) []
        [.app (v putAll) [v "m", v "ops"]]) (some do return [← gv (.hashmap K V), ← ops])

end TB

/-- The test program and its templates, with `instances` draws of each polymorphic form. -/
def buildTemplates (instances : Nat) : Gen (Program × List Template) := do
  let go : TB Unit := do
    TB.monomorphic
    for i in [0:instances] do
      TB.polymorphic i
      TB.hashmapOrder i
  let ((), s) ← go.run {}
  let p : Program := { funcDecls := s.helpers.toList ++ s.templates.toList.map (·.decl),
                       structDecls := testStructs, inductiveDecls := testInductives }
  return (p, s.templates.toList)

end Extract.Test

end
