module

public import Lgtm.Lang.Interp
public import Lgtm.Lang.TypeCheck.Comparable

/-! # Random types, values and functions for the elisp property tests -/

@[expose] public section

namespace Extract.Test

/-- A generator: a core `StdGen` threaded through, failing with a message. -/
abbrev Gen := StateT StdGen (Except String)

namespace Gen

def fail {α : Type} (m : String) : Gen α := StateT.lift (.error m)

def liftE {α : Type} (r : Except String α) : Gen α := StateT.lift r

/-- A number in `[lo, hi]`. -/
def nat (lo hi : Nat) : Gen Nat :=
  modifyGet fun g => randNat g lo hi

def int (lo hi : Int) : Gen Int := do
  return lo + (← nat 0 (hi - lo).toNat)

def bool : Gen Bool := do return (← nat 0 1) == 1

/-- True with probability `num / den`. -/
def chance (num den : Nat) : Gen Bool := do return (← nat 1 den) ≤ num

def pick {α : Type} [Inhabited α] (xs : List α) : Gen α := do
  if xs.isEmpty then fail "pick from an empty list"
  return xs[← nat 0 (xs.length - 1)]!

/-- Run one of the generators, chosen with the given weights. -/
def weighted {α : Type} (xs : List (Nat × Gen α)) : Gen α := do
  let total := xs.foldl (· + ·.1) 0
  if total == 0 then fail "weighted choice with no weight"
  let mut r ← nat 1 total
  for (w, g) in xs do
    if r ≤ w then return ← g
    r := r - w
  fail "unreachable weighted choice"

def listOf {α : Type} (n : Nat) (g : Gen α) : Gen (List α) :=
  (List.range n).mapM fun _ => g

def shuffle {α : Type} (xs : List α) : Gen (List α) := do
  let mut a := xs.toArray
  for i in [0:a.size] do
    let j ← nat i (a.size - 1)
    a := a.swapIfInBounds i j
  return a.toList

/-- Run `g` on a generator seeded from `seed`. -/
def run {α : Type} (seed : Nat) (g : Gen α) : Except String α :=
  StateT.run' g (mkStdGen seed)

end Gen

/-! ## Showing values in failure reports -/

mutual

/-- A literal expression's value, shown. -/
partial def showLit (e : Expression) : Option String :=
  match e.interp 100 {} {} with
  | .value v => some v.show
  | _ => none

partial def showCond : Expression → Option String
  | .boolLit true => some "true"
  | .boolAnd a b => do return s!"{← showCond a} && {← showCond b}"
  | .equals (.varRef x) k => do return s!"{x}={← showLit k}"
  | _ => none

/-- A `GenFn.body` as its table. -/
partial def showFnBody : Expression → Option String
  | .ite c a b => do return s!"{← showCond c} => {← showLit a}; {← showFnBody b}"
  | e => do return s!"_ => {← showLit e}"

partial def _root_.Value.show : Value → String
  | .bool b => toString b
  | .int n => toString n
  | .string s => s.quote
  | .option none => "none"
  | .option (some v) => s!"some({v.show})"
  | .except (.ok v) => s!"ok({v.show})"
  | .except (.error v) => s!"error({v.show})"
  | .list vs => "[" ++ ", ".intercalate (vs.map Value.show) ++ "]"
  | .array vs => "#[" ++ ", ".intercalate (vs.toList.map Value.show) ++ "]"
  | .hashmap kvs => "{" ++ ", ".intercalate (kvs.map fun (k, v) => s!"{k.show} ↦ {v.show}") ++ "}"
  | .tuple vs => "(" ++ ", ".intercalate (vs.map Value.show) ++ ")"
  | .closure _ _ ps body =>
    match showFnBody body with
    | some t => s!"fun({", ".intercalate (ps.map (·.1))}) \{ {t} }"
    | none => s!"<fn/{ps.length}>"
  | .struct n fvs => n ++ " {" ++ ", ".intercalate (fvs.map fun (f, v) => s!"{f} = {v.show}") ++ "}"
  | .ind _ c [] => c
  | .ind _ c vs => c ++ "(" ++ ", ".intercalate (vs.map Value.show) ++ ")"
  | .opaque n => s!"<opaque {n}>"

end

/-! ## Values as literal expressions

What a generated function returns is written as an expression with no free variables, so the
closure it lives in captures nothing and `Value.hasTypeB` can check it exactly. -/

partial def _root_.Value.toLit (td : TypeDecls) : Ty → Value → Except String Expression
  | .bool, .bool b => .ok (.boolLit b)
  | .int, .int n => .ok (.intLit n)
  | .string, .string s => .ok (.stringLit s)
  | .option t, .option none => .ok (.optionNone t)
  | .option t, .option (some v) => do return .optionSome (← Value.toLit td t v)
  | .except e a, .except (.ok v) => do return .exceptOk e (← Value.toLit td a v)
  | .except e a, .except (.error v) => do return .exceptError a (← Value.toLit td e v)
  | .list t, .list vs => vs.foldrM (fun v acc => do return .lcons (← Value.toLit td t v) acc) (.lnil t)
  | .array t, .array vs => do
    return .prim (.builtin .arrayFromList) [] [← Value.toLit td (.list t) (.list vs.toList)]
  | .hashmap kt vt, .hashmap kvs =>
    -- Put oldest first: a put conses its binding on the front.
    kvs.reverse.foldlM (fun m (k, v) => do
      return .prim (.builtin .hashmapPut) [] [m, ← Value.toLit td kt k, ← Value.toLit td vt v])
      (.prim (.builtin .hashmapEmpty) [kt, vt] [])
  | .tuple ts, .tuple vs =>
    if ts.length != vs.length then .error "tuple of the wrong length"
    else do return .tupleNew (← (ts.zip vs).mapM fun (t, v) => Value.toLit td t v)
  | .struct _, .struct n fvs => do
    let some sd := td.ss.lookup n | .error s!"no struct {n}"
    return .structNew n (← fvs.mapM fun (f, v) => do
      let some t := sd.fields.lookup f | .error s!"no field {n}.{f}"
      return (f, ← Value.toLit td t v))
  | .ind _, .ind n c vs => do
    let some d := td.is.lookup n | .error s!"no inductive {n}"
    let some ts := d.constructors.lookup c | .error s!"no constructor {n}.{c}"
    return .indNew n c (← (ts.zip vs).mapM fun (t, v) => Value.toLit td t v)
  | .fn _ _, .closure [] [] ps body => .ok (.lam ps body)
  | t, v => .error s!"no literal for {v.show} at type {t}"

/-! ## Generated functions -/

/-- A function given as a finite table with a default: each row lists one value per parameter and
the result for exactly those arguments.  Rows are tried in order. -/
structure GenFn where
  params : List (String × Ty)
  result : Ty
  table : List (List Value × Value) := []
  default : Value

/-- `if p0 == k0 && p1 == k1 then v else ...`, ending in the default. -/
def GenFn.body (td : TypeDecls) (g : GenFn) : Except String Expression := do
  let d ← g.default.toLit td g.result
  g.table.foldrM (fun (ks, v) acc => do
    let conds ← (g.params.zip ks).mapM fun ((x, t), k) => do
      return Expression.equals (.varRef x) (← k.toLit td t)
    let c := match conds with
      | [] => .boolLit true
      | c :: cs => cs.foldl .boolAnd c
    return .ite c (← v.toLit td g.result) acc) d

def GenFn.toValue (td : TypeDecls) (g : GenFn) : Except String Value := do
  return .closure [] [] g.params (← g.body td)

/-! ## Values at a type -/

/-- How values are drawn.  Small domains make keys and lookups collide. -/
structure ValCfg where
  strings : List String := ["", "a", "b", "c0", "c1"]
  /-- Range of ordinary integers. -/
  intLo : Int := -3
  intHi : Int := 5
  maxLen : Nat := 3
  depth : Nat := 3
  /-- Values shared by every argument of a case: a value at one of these types is usually drawn
  from its pool. -/
  pools : List (Ty × List Value) := []

def oddChars : List Char := ['a', 'b', 'Z', ' ', '"', '\\', 'é', 'λ', '\n', '-', '\'']

def genInt (cfg : ValCfg) : Gen Int :=
  Gen.weighted [
    (12, Gen.int cfg.intLo cfg.intHi),
    -- Around the fixnum limit and well past it.
    (1, do return (2 ^ 61 : Int) - 2 + (← Gen.int 0 3)),
    (1, do return -(2 ^ 61 : Int) - 1 + (← Gen.int 0 3)),
    (1, do return (if ← Gen.bool then 1 else -1) * ((2 ^ 70 : Int) + (← Gen.int 0 3)))]

def genString (cfg : ValCfg) : Gen String :=
  Gen.weighted [
    (6, Gen.pick cfg.strings),
    (1, do
      let n ← Gen.nat 0 4
      return String.ofList (← Gen.listOf n (Gen.pick oddChars)))]

instance : Inhabited Value := ⟨.bool false⟩

/-- Keep the first binding of each key. -/
def dedupKeys (kvs : List (Value × Value)) : List (Value × Value) :=
  kvs.foldl (fun acc (k, v) =>
    if acc.any fun (k', _) => Value.beq? k' k == some true then acc else acc ++ [(k, v)]) []

/-- Whether a function or opaque type occurs in `t` (a closure's result cannot be a literal then). -/
partial def Ty.hasFn (td : TypeDecls) (t : Ty) (seen : List String := []) : Bool :=
  match t with
  | .fn .. | .opaque => true
  | .bool | .int | .string => false
  | .option t | .list t | .array t => Ty.hasFn td t seen
  | .except a b | .hashmap a b => Ty.hasFn td a seen || Ty.hasFn td b seen
  | .tuple ts => ts.any (Ty.hasFn td · seen)
  | .struct n =>
    !seen.contains n && match td.ss.lookup n with
      | some sd => sd.fields.any (Ty.hasFn td ·.2 (n :: seen))
      | none => false
  | .ind n =>
    !seen.contains n && match td.is.lookup n with
      | some d => d.constructors.any (·.2.any (Ty.hasFn td · (n :: seen)))
      | none => false

mutual

/-- A value of type `t`; `d` bounds the nesting of lists, options, maps and constructors. -/
partial def genValue (td : TypeDecls) (cfg : ValCfg) (d : Nat) (t : Ty) : Gen Value := do
  if let some vs := cfg.pools.lookup t then
    if !vs.isEmpty && (← Gen.chance 4 5) then return ← Gen.pick vs
  match t with
  | .bool => return .bool (← Gen.bool)
  | .int => return .int (← genInt cfg)
  | .string => return .string (← genString cfg)
  | .opaque => return .opaque (← Gen.nat 0 3)
  | .option t =>
    if d == 0 || (← Gen.chance 1 3) then return .option none
    else return .option (some (← genValue td cfg (d - 1) t))
  | .except e a =>
    if ← Gen.bool then return .except (.ok (← genValue td cfg (d - 1) a))
    else return .except (.error (← genValue td cfg (d - 1) e))
  | .list t =>
    let n ← Gen.nat 0 (if d == 0 then 0 else cfg.maxLen)
    return .list (← Gen.listOf n (genValue td cfg (d - 1) t))
  | .array t =>
    let n ← Gen.nat 0 (if d == 0 then 0 else cfg.maxLen)
    return .array (← Gen.listOf n (genValue td cfg (d - 1) t)).toArray
  | .tuple ts => return .tuple (← ts.mapM (genValue td cfg d))
  | .hashmap kt vt =>
    let n ← Gen.nat 0 (if d == 0 then 0 else cfg.maxLen + 1)
    let kvs ← Gen.listOf n do
      let k ← genValue td cfg (d - 1) kt
      let x ← genValue td cfg (d - 1) vt
      -- A struct value usually holds its own key, as a map from refs to what they refer to does.
      let x ← match x, vt with
        | .struct sn fvs, .struct _ =>
          match (td.ss.lookup sn).bind (·.fields.find? (·.2 == kt)) with
          | some (f, _) =>
            if ← Gen.chance 3 4 then pure (.struct sn (fvs.map fun (g, w) => (g, if g == f then k else w)))
            else pure x
          | none => pure x
        | _, _ => pure x
      return (k, x)
    return .hashmap (dedupKeys kvs)
  | .struct n =>
    let some sd := td.ss.lookup n | Gen.fail s!"no struct {n}"
    return .struct n (← sd.fields.mapM fun (f, ft) => do return (f, ← genValue td cfg d ft))
  | .ind n =>
    let some decl := td.is.lookup n | Gen.fail s!"no inductive {n}"
    let ctors := decl.constructors
    let (c, ts) ← if d == 0 then
        -- Prefer a constructor that does not mention the type again.
        let flat := ctors.filter fun (_, ts) => !ts.any (· == .ind n)
        Gen.pick (if flat.isEmpty then ctors else flat)
      else Gen.pick ctors
    return .ind n c (← ts.mapM (genValue td cfg (d - 1)))
  | .fn ps r => Gen.liftE ((← genFn td cfg d ps r []).toValue td)

/-- A function from `ps` to `r`.  Table keys come from `pool` (one value per parameter) when it has
any, so that the rows are hit. -/
partial def genFn (td : TypeDecls) (cfg : ValCfg) (d : Nat) (ps : List Ty) (r : Ty)
    (pool : List (List Value)) : Gen GenFn := do
  let params := ps.zipIdx.map fun (t, i) => (s!"p{i}", t)
  let default ← genValue td cfg (d - 1) r
  let tableable := !ps.isEmpty && ps.all (Ty.comparable td) && !Ty.hasFn td r
  if !tableable || (← Gen.chance 1 5) then return { params, result := r, default }
  let n ← Gen.nat 1 4
  let rows ← Gen.listOf n do
    let ks ← if !pool.isEmpty && (← Gen.chance 3 4) then Gen.pick pool
      else ps.mapM (genValue td cfg (d - 1))
    return (ks, ← genValue td cfg (d - 1) r)
  return { params, result := r, table := rows, default }

end

/-- Arguments for parameters of the given types. -/
def genArgs (td : TypeDecls) (cfg : ValCfg) (ps : List Ty) : Gen (List Value) :=
  ps.mapM (genValue td cfg cfg.depth)

/-- Arguments sharing a fresh pool of three values at each type of `pooled`. -/
def genArgsPooled (td : TypeDecls) (cfg : ValCfg) (pooled : List Ty) (ps : List Ty) :
    Gen (List Value) := do
  let pools ← pooled.mapM fun t => do return (t, ← Gen.listOf 3 (genValue td cfg cfg.depth t))
  genArgs td { cfg with pools } ps

/-! ## Types -/

/-- The declared types a type generator may use. -/
structure TyUniverse where
  /-- Structs with only comparable fields. -/
  comparableStructs : List String := []
  /-- Structs holding a hashmap or a function. -/
  otherStructs : List String := []
  /-- Inductives, all comparable. -/
  inductives : List String := []

instance : Inhabited Ty := ⟨.bool⟩

def baseTy : Gen Ty := Gen.pick [.bool, .int, .string]

/-- Option types whose boxing is easy to get wrong. -/
def boxingTy : Gen Ty := Gen.pick [.option .bool, .option (.list .int), .option (.option .int)]

/-- An orderable type (`Ty.orderable`). -/
partial def genOrdTy (d : Nat) : Gen Ty := do
  if d == 0 then return ← Gen.pick [.int, .string]
  Gen.weighted [
    (4, Gen.pick [.int, .string]),
    (2, do return .option (← genOrdTy (d - 1))),
    (2, do return .list (← genOrdTy (d - 1))),
    (1, do return .tuple (← Gen.listOf (← Gen.nat 0 3) (genOrdTy (d - 1))))]

/-- A comparable type (`Ty.comparable`): no hashmaps and no functions. -/
partial def genCmpTy (u : TyUniverse) (d : Nat) : Gen Ty := do
  if d == 0 then return ← baseTy
  let decl : List (Nat × Gen Ty) :=
    (if u.comparableStructs.isEmpty then [] else [(1, do return .struct (← Gen.pick u.comparableStructs))]) ++
    (if u.inductives.isEmpty then [] else [(1, do return .ind (← Gen.pick u.inductives))])
  Gen.weighted ([
    (4, baseTy),
    (1, boxingTy),
    (2, do return .option (← genCmpTy u (d - 1))),
    (2, do return .list (← genCmpTy u (d - 1))),
    (1, do return .array (← genCmpTy u (d - 1))),
    (1, do return .tuple (← Gen.listOf (← Gen.nat 0 3) (genCmpTy u (d - 1)))),
    (1, do return .except (← genCmpTy u (d - 1)) (← genCmpTy u (d - 1)))] ++ decl)

/-- Any type.  Function types take comparable parameters and return no functions. -/
partial def genTy (u : TyUniverse) (d : Nat) : Gen Ty := do
  if d == 0 then return ← baseTy
  let structs := u.comparableStructs ++ u.otherStructs
  let decl : List (Nat × Gen Ty) :=
    (if structs.isEmpty then [] else [(1, do return .struct (← Gen.pick structs))]) ++
    (if u.inductives.isEmpty then [] else [(1, do return .ind (← Gen.pick u.inductives))])
  Gen.weighted ([
    (4, baseTy),
    (1, boxingTy),
    (2, do return .option (← genTy u (d - 1))),
    (2, do return .list (← genTy u (d - 1))),
    (1, do return .array (← genTy u (d - 1))),
    (1, do return .tuple (← Gen.listOf (← Gen.nat 0 3) (genTy u (d - 1)))),
    (1, do return .hashmap (← genCmpTy u (d - 1)) (← genTy u (d - 1))),
    (1, do return .except (← genTy u (d - 1)) (← genTy u (d - 1))),
    (1, do return .fn [← genCmpTy u (d - 1)] (← genCmpTy u (d - 1)))] ++ decl)

end Extract.Test

end
