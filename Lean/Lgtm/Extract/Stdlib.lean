module

public import Lgtm.Lang.IR
public import Lgtm.Extract.Options
public import Lgtm.Extract.Repr
public import Lgtm.Extract.SExpr

/-! # The standard library in elisp

How each builtin is written in elisp.  `extractExpr` translates a `prim`'s operands and passes their
forms here, with the instantiation of the builtin's scheme. -/

@[expose] public section

namespace Extract

/-- `"'s"`, a quoted symbol. -/
def quoted (s : String) : SExpr := .atom ("'" ++ s)

/-- `"#'s"`, a function reference. -/
def fnRef (s : String) : SExpr := .atom ("#'" ++ s)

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

/-- How a primitive is written in elisp. -/
structure ElispImpl where
  /-- The call's form, from the scheme's instantiation (in variable order) and the operands' forms. -/
  emit : ExtractOptions → (inst : List Ty) → List SExpr → Except String SExpr
  /-- The order `emit`'s form evaluates its operands in, if not left to right.  `sequencedM` uses it
  to keep `Eval`'s order. -/
  evalOrder : Option (List Nat) := none

def arityError (name : String) (n : Nat) : Except String SExpr :=
  .error s!"`{name}` takes {n} operand(s)"

/-- A call of the elisp function `f` on the operands, in order. -/
def callOf (name f : String) (n : Nat) : ElispImpl :=
  { emit := fun _ _ forms =>
      if forms.length == n then .ok (.list (.atom f :: forms)) else arityError name n }

/-- Adapt the boxed answer `r` of an index or lookup to an option of `t`: `r` if that is boxed,
else its `car`. -/
def boxedResult (t : Ty) (r : SExpr) : SExpr :=
  if t.optionBoxed then r else .list [.atom "car", r]

def _root_.Builtin.elisp : Builtin → ElispImpl
  | .listReverse => callOf "List.reverse" "reverse" 1
  | .listLength => callOf "List.length" "length" 1
  -- `mapcar` evaluates the function before the list.
  | .listMap => {
      emit := fun _ _ forms => match forms with
        | [l, f] => .ok (.list [.atom "mapcar", f, l])
        | _ => arityError "List.map" 2
      evalOrder := some [1, 0] }
  -- Error mode calls the comparison on every pair before sorting, as `Eval` does, so a pair
  -- reaching `unreachable` signals.
  | .listSortBy => { emit := fun opts _ forms => match forms with
      | [l, f] =>
        .ok (.list [.atom (if opts.unreachableAsError then "lgtm--sort-by-checked"
          else "lgtm--sort-by"), l, f])
      | _ => arityError "List.sortBy" 2 }
  | .listFilter => {
      emit := fun _ _ forms => match forms with
        | [l, f] => .ok (.list [.atom "seq-filter", f, l])
        | _ => arityError "List.filter" 2
      evalOrder := some [1, 0] }
  | .listFlatMap => {
      emit := fun _ _ forms => match forms with
        | [l, f] => .ok (.list [.atom "apply", fnRef "append", .list [.atom "mapcar", f, l]])
        | _ => arityError "List.flatMap" 2
      evalOrder := some [1, 0] }
  | .listFindIndex => callOf "List.findIndex" "lgtm--list-find-idx" 2
  -- The comparator is the key type's, which is the scheme's second variable.
  | .listSortOn => { emit := fun _ inst forms => match forms, inst with
      | [l, f], [_, k] => do .ok (.list [.atom "lgtm--sort-on", l, f, ← cmpFn k])
      | _, _ => arityError "List.sortOn" 2 }
  -- `seq-reduce` calls its function with the accumulator first, as the implementation does.
  | .listFoldl => {
      emit := fun _ _ forms => match forms with
        | [l, i, f] => .ok (.list [.atom "seq-reduce", f, l, i])
        | _ => arityError "List.foldl" 3
      evalOrder := some [2, 0, 1] }
  | .listIndex => { emit := fun _ inst forms => match forms, inst with
      | [l, i], [t] => .ok (boxedResult t (.list [.atom "lgtm--list-index", l, i]))
      | _, _ => arityError "List.get?" 2 }
  | .arrayIndex => { emit := fun _ inst forms => match forms, inst with
      | [a, i], [t] => .ok (boxedResult t (.list [.atom "lgtm--array-index", a, i]))
      | _, _ => arityError "Array.get?" 2 }
  | .arrayToList => { emit := fun _ _ forms => match forms with
      | [a] => .ok (.list [.atom "append", a, .atom "nil"])
      | _ => arityError "Array.toList" 1 }
  | .arrayFromList => callOf "Array.fromList" "vconcat" 1
  | .hashmapEmpty => { emit := fun _ _ forms => match forms with
      | [] => .ok (.list [.atom "make-hash-table", .atom ":test", fnRef "equal"])
      | _ => arityError "Map.empty" 0 }
  | .hashmapPut => callOf "Map.insert" "lgtm--hash-map-insert" 3
  -- The value type, the scheme's second variable, says whether the option is boxed.
  | .hashmapGet => { emit := fun _ inst forms => match forms, inst with
      | [m, k], [_, vt] =>
        .ok (.list [.atom (if vt.optionBoxed then "lgtm--hash-map-get-boxed"
          else "lgtm--hash-map-get"), m, k])
      | _, _ => arityError "Map.get?" 2 }
  | .hashmapMap => callOf "Map.map" "lgtm--hash-map-map" 2
  | .hashmapToList => callOf "Map.toList" "lgtm--hash-map-to-list" 1
  | .stringLength => callOf "String.length" "length" 1
  -- `option string` is unboxed: `nil` or the string.
  | .filePathFileName => callOf "FilePath.fileName" "lgtm--file-path-file-name" 1
  | .intMin => callOf "Comparable.min" "min" 2
  | .intMax => callOf "Comparable.max" "max" 2

end Extract

end
