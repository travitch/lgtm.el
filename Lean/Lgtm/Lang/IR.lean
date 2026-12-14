module

public inductive Ty where
  | bool
  | int
  | string
  | option : Ty → Ty
  /-- Lean's `Except ε α`: error type first, payload second. -/
  | except : Ty → Ty → Ty
  | list : Ty → Ty
  /-- A Lean `Array`, extracted to an elisp vector. -/
  | array : Ty → Ty
  | hashmap : Ty → Ty → Ty
  /-- A fixed-length heterogeneous sequence, structurally typed.  `Map.toList` produces a list of
`tuple [kt, vt]`. -/
  | tuple : List Ty → Ty
  | fn : List Ty → Ty → Ty
  /-- A declared structure type (matched nominally). -/
  | struct : String → Ty
  /-- A declared inductive type (matched nominally). -/
  | ind : String → Ty
  /-- An elisp value the core can only store and pass along, not even compare. -/
  | opaque
  deriving Repr

public abbrev FieldName :=
  String

/-- Field names must be unique (`StructDecl.FieldNamesUnique` [ref:struct_field_names_unique]). -/
public structure StructDecl where
  name : String
  fields : List (FieldName × Ty)
  /-- Part of the public API of the extracted code (`@[lgtm, public_api]`). -/
  isPublic : Bool := false
  deriving Repr

public abbrev CtorName :=
  String

/-- Constructor names must be unique within a declaration (`InductiveDecl.CtorNamesUnique`
[ref:inductive_constructor_names_unique]) but may be reused across inductives. -/
public structure InductiveDecl where
  name : String
  constructors : List (CtorName × List Ty)
  /-- Part of the public API of the extracted code (`@[lgtm, public_api]`). -/
  isPublic : Bool := false
  deriving Repr

mutual
@[expose] public def Ty.beq : Ty → Ty → Bool
  | .bool, .bool => true
  | .int, .int => true
  | .string, .string => true
  | .option a, .option b => Ty.beq a b
  | .except e1 a1, .except e2 a2 => Ty.beq e1 e2 && Ty.beq a1 a2
  | .list a, .list b => Ty.beq a b
  | .array a, .array b => Ty.beq a b
  | .hashmap k1 v1, .hashmap k2 v2 => Ty.beq k1 k2 && Ty.beq v1 v2
  | .tuple as, .tuple bs => Ty.beqList as bs
  | .fn as r, .fn bs r' => Ty.beqList as bs && Ty.beq r r'
  | .struct a, .struct b => a == b
  | .ind a, .ind b => a == b
  | .opaque, .opaque => true
  | _, _ => false
@[expose] public def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
  | _, _ => false
end

/-- Hand-written: the deriving handler cannot handle the nested `List Ty`. -/
public instance : BEq Ty :=
  ⟨Ty.beq⟩

mutual
public theorem Ty.beq_iff_eq : ∀ (a b : Ty), Ty.beq a b = true ↔ a = b
  | .bool, b => by cases b <;> simp [Ty.beq]
  | .int, b => by cases b <;> simp [Ty.beq]
  | .string, b => by cases b <;> simp [Ty.beq]
  | .option a, b => by cases b <;> simp [Ty.beq, Ty.beq_iff_eq a]
  | .except e a, b => by cases b <;> simp [Ty.beq, Ty.beq_iff_eq e, Ty.beq_iff_eq a]
  | .list a, b => by cases b <;> simp [Ty.beq, Ty.beq_iff_eq a]
  | .array a, b => by cases b <;> simp [Ty.beq, Ty.beq_iff_eq a]
  | .hashmap k v, b => by cases b <;> simp [Ty.beq, Ty.beq_iff_eq k, Ty.beq_iff_eq v]
  | .tuple as, b => by cases b <;> simp [Ty.beq, Ty.beqList_iff_eq as]
  | .fn as r, b => by cases b <;> simp [Ty.beq, Ty.beqList_iff_eq as, Ty.beq_iff_eq r]
  | .struct s, b => by cases b <;> simp [Ty.beq]
  | .ind s, b => by cases b <;> simp [Ty.beq]
  | .opaque, b => by cases b <;> simp [Ty.beq]
public theorem Ty.beqList_iff_eq : ∀ (as bs : List Ty), Ty.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Ty.beqList]
  | a :: as, bs => by cases bs <;> simp [Ty.beqList, Ty.beq_iff_eq a, Ty.beqList_iff_eq as]
end

public instance : LawfulBEq Ty where
  eq_of_beq h := (Ty.beq_iff_eq _ _).mp h
  rfl := (Ty.beq_iff_eq _ _).mpr rfl

/-- Hand-written: the deriving handler cannot handle the nested `List Ty`. -/
public instance : DecidableEq Ty := fun a b => decidable_of_iff _ (Ty.beq_iff_eq a b)

mutual
public def Ty.renderWith (parens : Bool) : Ty → String
  | .bool => "bool"
  | .int => "int"
  | .string => "string"
  | .option t => s!"option {Ty.renderWith true t}"
  | .except e t => s!"except {Ty.renderWith true e} {Ty.renderWith true t}"
  | .list t => s!"list {Ty.renderWith true t}"
  | .array t => s!"array {Ty.renderWith true t}"
  | .hashmap k v => s!"hashmap {Ty.renderWith true k} {Ty.renderWith true v}"
  | .tuple ts => s!"tuple({Ty.renderGroup ts})"
  | .fn ps r =>
    let s := s!"({Ty.renderGroup ps}) -> {Ty.renderWith false r}"
    if parens then s!"({s})" else s
  | .struct name => s!"struct {name}"
  | .ind name => s!"inductive {name}"
  | .opaque => "opaque"
public def Ty.renderGroup : List Ty → String
  | [] => ""
  | [t] => Ty.renderWith false t
  | t :: ts => s!"{Ty.renderWith false t}, {Ty.renderGroup ts}"
end

public def Ty.render (t : Ty) : String :=
  Ty.renderWith false t

public instance : ToString Ty :=
  ⟨Ty.render⟩

/-- A standard-library operation, called through `Expression.prim`.  See `Builtin.sig`
(Lang/Prim/Scheme.lean), `Builtin.spec` (Lang/Prim.lean) and `Builtin.elisp` (Extract/Stdlib.lean). -/
public inductive Builtin where
  | listReverse
  | listLength
  | listMap
  | listSortBy
  | listFilter
  | listFlatMap
  | listFindIndex
  | listSortOn
  | listFoldl
  | listIndex
  | arrayIndex
  | arrayToList
  | arrayFromList
  | hashmapEmpty
  | hashmapPut
  | hashmapGet
  | hashmapMap
  | hashmapToList
  | stringLength
  | filePathFileName
  | intMin
  | intMax
  deriving DecidableEq, Repr

public inductive PrimRef where
  | builtin : Builtin → PrimRef
  /-- Not yet supported: a `prim` of one is ill typed and stuck. -/
  | extern : String → PrimRef
  deriving DecidableEq, Repr

public inductive Expression where
  | lam : List (String × Ty) → Expression → Expression
  | app : Expression → List Expression → Expression
  | boolLit : Bool → Expression
  /-- `if c then (a) else (b)` -/
  | ite : Expression → Expression → Expression → Expression
  /-- `a && b`, short-circuiting. -/
  | boolAnd : Expression → Expression → Expression
  /-- `a || b`, short-circuiting. -/
  | boolOr : Expression → Expression → Expression
  /-- `not a` -/
  | boolNot : Expression → Expression
  /-- Deep structural equality (`Value.beq?`).  Struct fields are compared by name
[ref:struct_value_field_order].  Operands must have the same comparable type
[ref:comparable_types]. -/
  | equals : Expression → Expression → Expression
  /-- Less-than (`Value.cmp?`) on orderable types [ref:orderable_types].  Options order `none` first;
lists and tuples are lexicographic. -/
  | lt : Expression → Expression → Expression
  /-- Less-than-or-equal; see `lt`. -/
  | le : Expression → Expression → Expression
  | let_ : String → Expression → Expression → Expression
  | varRef : String → Expression
  /-- All fields must be given, in any order. -/
  | structNew : String → List (FieldName × Expression) → Expression
  /-- `obj.field` -/
  | structGet : Expression → FieldName → Expression
  /-- `{ x with field1 := value1, field2 := value2 }`; the field list must be non-empty. -/
  | structUpdate : Expression → List (FieldName × Expression) → Expression
  | indNew : String → CtorName → List Expression → Expression
  /-- `match c with | Red => 0 | Rgb(r, g, b) => r` -/
  | indMatch : Expression → List (CtorName × List String × Expression) → Expression
  | intLit : Int → Expression
  | plus : Expression → Expression → Expression
  | minus : Expression → Expression → Expression
  | stringLit : String → Expression
  /-- Annotated with the element type [ref:values_carry_no_types]. -/
  | optionNone : Ty → Expression
  | optionSome : Expression → Expression
  /-- Scrutinee, `none` case, then the name and body for the `some` case.  A special form (not
`indMatch`) because options are compiled away during extraction. -/
  | optionMatch : Expression → Expression → String → Expression → Expression
  /-- Annotated with the error type, which the payload does not determine
[ref:values_carry_no_types]. -/
  | exceptOk : Ty → Expression → Expression
  /-- Annotated with the payload type [ref:values_carry_no_types]. -/
  | exceptError : Ty → Expression → Expression
  /-- Scrutinee, then name and body for the error case, then for the ok case.  A special form, like
`optionMatch`, since `except` names no declaration to match against. -/
  | exceptMatch : Expression → String → Expression → String → Expression → Expression
  /-- Annotated with the element type [ref:values_carry_no_types]. -/
  | listNil : Ty → Expression
  | listCons : Expression → Expression → Expression
  /-- Scrutinee, nil case, head name, tail name, cons case. -/
  | listMatch : Expression → Expression → String → String → Expression → Expression
  /-- `tuple(e1, e2, ...)`.  The type is whatever the elements have; `tupleNew []` is the value of
`tuple []`. -/
  | tupleNew : List Expression → Expression
  /-- `t.N`.  The index is a literal `Nat` so the result type is known statically. -/
  | tupleGet : Expression → Nat → Expression
  /-- `unreachable "why" : type`, for branches proved unreachable.

`Eval` has no rule for it, so any proof that an expression evaluates proves no `unreachable` in it
was reached.  Hence it need not be extracted [ref:unreachable_branch_dropping].  The type annotation lets it match its sibling
branches; the string is documentation only. -/
  | unreachable : Ty → String → Expression
  /-- A primitive call: explicit type arguments for scheme variables no operand fixes (usually
empty), and operands evaluated left to right.  Every strict stdlib operation is one of these, so
each pass handles them generically. -/
  | prim : PrimRef → List Ty → List Expression → Expression

public structure FuncDecl where
  docstring : String
  name : String
  parameters : List (String × Ty)
  body : Expression
  resultType : Ty
  /-- Part of the public API of the extracted code (`@[lgtm, public_api]`). -/
  isPublic : Bool := false
  /-- Not public, but an extraction root all the same (`@[lgtm, private_api]`). -/
  isExported : Bool := false

/-- A whole program; well-formedness is defined by the type checker.  Declaration order does not
matter but is preserved by extraction.  Names must be unique. -/
public structure Program where
  funcDecls : List FuncDecl
  structDecls : List StructDecl := []
  inductiveDecls : List InductiveDecl := []
