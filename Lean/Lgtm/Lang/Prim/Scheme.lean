module

public import LgtmDeepLean.Lang.IR
public import LgtmDeepLean.Lang.TypeCheck.Comparable
public import LgtmDeepLean.Lang.TypeCheck.TypeDecls

/-! # Primitive signatures

What the type checker needs of a primitive: its surface name and its type scheme.  A scheme is a list
of parameter types and a result type over type variables, with constraints on the variables; the
operands' types are matched against the parameters left to right, which fixes the variables, and
the result is the result type with them substituted.

This sits before `Value` because `Expression.inferE` uses it.  The semantics of a primitive is
`PrimSpec` (Lang/Prim.lean). -/

/-- A type with type variables: `Ty` with `var`.  Kept apart from `Ty` so that a `Ty` is always
ground. -/
public inductive PTy where
  | var : Nat → PTy
  | bool
  | int
  | string
  | option : PTy → PTy
  | except : PTy → PTy → PTy
  | list : PTy → PTy
  | array : PTy → PTy
  | hashmap : PTy → PTy → PTy
  | tuple : List PTy → PTy
  | fn : List PTy → PTy → PTy
  | struct : String → PTy
  | ind : String → PTy
  deriving Repr, Inhabited

/-- What the type variables stand for, as far as matching has fixed them. -/
public abbrev TySubst := List (Nat × Ty)

/-- The type `n` stands for, `bool` where nothing fixed it (a well-formed scheme's result mentions
only variables an operand or a type argument fixes). -/
@[expose] public def TySubst.get (σ : TySubst) (n : Nat) : Ty := (σ.lookup n).getD .bool

/-- `σ'` fixes every variable `σ` does, the same way. -/
@[expose] public def TySubst.Extends (σ σ' : TySubst) : Prop :=
  ∀ n t, σ.lookup n = some t → σ'.lookup n = some t

public theorem TySubst.Extends.refl (σ : TySubst) : σ.Extends σ := fun _ _ h => h

public theorem TySubst.Extends.trans {σ₁ σ₂ σ₃ : TySubst} (h₁ : σ₁.Extends σ₂)
    (h₂ : σ₂.Extends σ₃) : σ₁.Extends σ₃ := fun n t h => h₂ n t (h₁ n t h)

mutual
@[expose] public def PTy.subst (σ : TySubst) : PTy → Ty
  | .var n => σ.get n
  | .bool => .bool
  | .int => .int
  | .string => .string
  | .option p => .option (p.subst σ)
  | .except e p => .except (e.subst σ) (p.subst σ)
  | .list p => .list (p.subst σ)
  | .array p => .array (p.subst σ)
  | .hashmap k v => .hashmap (k.subst σ) (v.subst σ)
  | .tuple ps => .tuple (PTy.substList σ ps)
  | .fn ps r => .fn (PTy.substList σ ps) (r.subst σ)
  | .struct n => .struct n
  | .ind n => .ind n
@[expose] public def PTy.substList (σ : TySubst) : List PTy → List Ty
  | [] => []
  | p :: ps => p.subst σ :: PTy.substList σ ps
end

@[simp] public theorem PTy.substList_eq_map {σ : TySubst} :
    ∀ {ps : List PTy}, PTy.substList σ ps = ps.map (·.subst σ)
  | [] => rfl
  | p :: ps => by simp [PTy.substList, PTy.substList_eq_map (ps := ps)]

mutual
/-- Match a pattern against a ground type, extending `σ` with the variables it fixes; `none` where
the shapes differ or a variable would be fixed twice, differently. -/
@[expose] public def PTy.unify : PTy → Ty → TySubst → Option TySubst
  | .var n, t, σ =>
    match σ.lookup n with
    | some t' => if t' == t then some σ else none
    | none => some ((n, t) :: σ)
  | .bool, .bool, σ => some σ
  | .int, .int, σ => some σ
  | .string, .string, σ => some σ
  | .option p, .option t, σ => p.unify t σ
  | .except p q, .except e t, σ =>
    match p.unify e σ with
    | some σ' => q.unify t σ'
    | none => none
  | .list p, .list t, σ => p.unify t σ
  | .array p, .array t, σ => p.unify t σ
  | .hashmap p q, .hashmap k v, σ =>
    match p.unify k σ with
    | some σ' => q.unify v σ'
    | none => none
  | .tuple ps, .tuple ts, σ => PTy.unifyList ps ts σ
  | .fn ps r, .fn ts t, σ =>
    match PTy.unifyList ps ts σ with
    | some σ' => r.unify t σ'
    | none => none
  | .struct a, .struct b, σ => if a == b then some σ else none
  | .ind a, .ind b, σ => if a == b then some σ else none
  | _, _, _ => none
@[expose] public def PTy.unifyList : List PTy → List Ty → TySubst → Option TySubst
  | [], [], σ => some σ
  | p :: ps, t :: ts, σ =>
    match p.unify t σ with
    | some σ' => PTy.unifyList ps ts σ'
    | none => none
  | _, _, _ => none
end

/-- What a successful match says: it only adds to `σ`, and the pattern is the type under anything
extending what it answered with. -/
@[expose] public def PTy.Fits (p : PTy) (t : Ty) (σ σ' : TySubst) : Prop :=
  σ.Extends σ' ∧ ∀ σ'', σ'.Extends σ'' → p.subst σ'' = t

private theorem PTy.fits_pair {α β : Type} {σ σ₁ σ' : TySubst} {a : α} {b : β}
    {f : TySubst → α} {g : TySubst → β}
    (h₁ : σ.Extends σ₁ ∧ ∀ σ'', σ₁.Extends σ'' → f σ'' = a)
    (h₂ : σ₁.Extends σ' ∧ ∀ σ'', σ'.Extends σ'' → g σ'' = b) :
    σ.Extends σ' ∧ ∀ σ'', σ'.Extends σ'' → f σ'' = a ∧ g σ'' = b :=
  ⟨h₁.1.trans h₂.1, fun σ'' h => ⟨h₁.2 σ'' (h₂.1.trans h), h₂.2 σ'' h⟩⟩

mutual
public theorem PTy.unify_sound : ∀ (p : PTy) (t : Ty) (σ σ' : TySubst),
    p.unify t σ = some σ' → p.Fits t σ σ'
  | .var n, t, σ, σ', h => by
    simp only [PTy.unify] at h
    split at h
    · next t' hl =>
      split at h
      · next heq =>
        cases h
        refine ⟨TySubst.Extends.refl _, fun σ'' hx => ?_⟩
        simp [PTy.subst, TySubst.get, hx n t' hl, (Ty.beq_iff_eq _ _).mp heq]
      · cases h
    · next hl =>
      cases h
      refine ⟨fun m u hm => ?_, fun σ'' hx => ?_⟩
      · have : (m == n) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun e => by subst e; simp [hl] at hm
        simp [List.lookup, this, hm]
      · simp [PTy.subst, TySubst.get, hx n t (by simp [List.lookup])]
  | .bool, t, σ, σ', h | .int, t, σ, σ', h | .string, t, σ, σ', h => by
    cases t <;> simp only [PTy.unify, reduceCtorEq, Option.some.injEq] at h
    all_goals subst h; exact ⟨TySubst.Extends.refl _, fun _ _ => rfl⟩
  | .option p, t, σ, σ', h => by
    cases t <;> simp only [PTy.unify, reduceCtorEq] at h
    have := PTy.unify_sound p _ σ σ' h
    exact ⟨this.1, fun σ'' hx => by simp [PTy.subst, this.2 σ'' hx]⟩
  | .list p, t, σ, σ', h => by
    cases t <;> simp only [PTy.unify, reduceCtorEq] at h
    have := PTy.unify_sound p _ σ σ' h
    exact ⟨this.1, fun σ'' hx => by simp [PTy.subst, this.2 σ'' hx]⟩
  | .array p, t, σ, σ', h => by
    cases t <;> simp only [PTy.unify, reduceCtorEq] at h
    have := PTy.unify_sound p _ σ σ' h
    exact ⟨this.1, fun σ'' hx => by simp [PTy.subst, this.2 σ'' hx]⟩
  | .except p q, t, σ, σ', h => by
    cases t <;> simp only [PTy.unify, reduceCtorEq] at h
    split at h
    · next σ₁ h₁ =>
      have := PTy.fits_pair (PTy.unify_sound p _ σ σ₁ h₁) (PTy.unify_sound q _ σ₁ σ' h)
      exact ⟨this.1, fun σ'' hx => by simp [PTy.subst, this.2 σ'' hx]⟩
    · cases h
  | .hashmap p q, t, σ, σ', h => by
    cases t <;> simp only [PTy.unify, reduceCtorEq] at h
    split at h
    · next σ₁ h₁ =>
      have := PTy.fits_pair (PTy.unify_sound p _ σ σ₁ h₁) (PTy.unify_sound q _ σ₁ σ' h)
      exact ⟨this.1, fun σ'' hx => by simp [PTy.subst, this.2 σ'' hx]⟩
    · cases h
  | .tuple ps, t, σ, σ', h => by
    cases t <;> simp only [PTy.unify, reduceCtorEq] at h
    have := PTy.unifyList_sound ps _ σ σ' h
    exact ⟨this.1, fun σ'' hx => by simp only [PTy.subst, this.2 σ'' hx]⟩
  | .fn ps r, t, σ, σ', h => by
    cases t <;> simp only [PTy.unify, reduceCtorEq] at h
    split at h
    · next σ₁ h₁ =>
      have := PTy.fits_pair (PTy.unifyList_sound ps _ σ σ₁ h₁) (PTy.unify_sound r _ σ₁ σ' h)
      exact ⟨this.1, fun σ'' hx => by simp only [PTy.subst, (this.2 σ'' hx).1, (this.2 σ'' hx).2]⟩
    · cases h
  | .struct a, t, σ, σ', h | .ind a, t, σ, σ', h => by
    cases t <;> simp only [PTy.unify, reduceCtorEq] at h
    split at h
    · next heq =>
      cases h
      exact ⟨TySubst.Extends.refl _, fun _ _ => by simp [PTy.subst, beq_iff_eq.mp heq]⟩
    · cases h
public theorem PTy.unifyList_sound : ∀ (ps : List PTy) (ts : List Ty) (σ σ' : TySubst),
    PTy.unifyList ps ts σ = some σ' →
      σ.Extends σ' ∧ ∀ σ'', σ'.Extends σ'' → PTy.substList σ'' ps = ts
  | [], [], σ, σ', h => by
    simp only [PTy.unifyList, Option.some.injEq] at h
    subst h
    exact ⟨TySubst.Extends.refl _, fun _ _ => rfl⟩
  | p :: ps, t :: ts, σ, σ', h => by
    simp only [PTy.unifyList] at h
    split at h
    · next σ₁ h₁ =>
      have := PTy.fits_pair (PTy.unify_sound p t σ σ₁ h₁) (PTy.unifyList_sound ps ts σ₁ σ' h)
      exact ⟨this.1, fun σ'' hx => by
        simp only [PTy.substList, (this.2 σ'' hx).1, (this.2 σ'' hx).2]⟩
    · cases h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [PTy.unifyList] at h
end

/-- The name a scheme's message gives type variable `n`. -/
public def PTy.varName (n : Nat) : String :=
  if n < 26 then "'" ++ (Char.ofNat (97 + n)).toString else s!"'t{n}"

mutual
/-- `p` written out with the variables `σ` fixes replaced, as `Ty.renderWith` writes a type. -/
public def PTy.renderWith (σ : TySubst) (parens : Bool) : PTy → String
  | .var n =>
    match σ.lookup n with
    | some t => Ty.renderWith parens t
    | none => PTy.varName n
  | .bool => "bool"
  | .int => "int"
  | .string => "string"
  | .option t => s!"option {PTy.renderWith σ true t}"
  | .except e t => s!"except {PTy.renderWith σ true e} {PTy.renderWith σ true t}"
  | .list t => s!"list {PTy.renderWith σ true t}"
  | .array t => s!"array {PTy.renderWith σ true t}"
  | .hashmap k v => s!"hashmap {PTy.renderWith σ true k} {PTy.renderWith σ true v}"
  | .tuple ts => s!"tuple({PTy.renderGroup σ ts})"
  | .fn ps r =>
    let s := s!"({PTy.renderGroup σ ps}) -> {PTy.renderWith σ false r}"
    if parens then s!"({s})" else s
  | .struct name => s!"struct {name}"
  | .ind name => s!"inductive {name}"
public def PTy.renderGroup (σ : TySubst) : List PTy → String
  | [] => ""
  | [t] => PTy.renderWith σ false t
  | t :: ts => s!"{PTy.renderWith σ false t}, {PTy.renderGroup σ ts}"
end

/-- A condition on what a type variable may stand for. -/
public inductive Constraint where
  /-- Its values have an ordering (`Ty.orderable`). -/
  | orderable : Nat → Constraint
  /-- Its values can be compared for equality (`Ty.comparable`). -/
  | comparable : Nat → Constraint
  deriving Repr

@[expose] public def Constraint.check (td : TypeDecls) (σ : TySubst) : Constraint → Bool
  | .orderable n => Ty.orderable (σ.get n)
  | .comparable n => Ty.comparable td (σ.get n)

/-- A primitive's type: its parameters and result over type variables, the constraints on those, and
which variables a `prim`'s type arguments give, in order.  A variable of the result has to be fixed
by a parameter or a type argument. -/
public structure Scheme where
  explicit : List Nat := []
  params : List PTy
  result : PTy
  constraints : List Constraint := []
  deriving Repr

/-- `σ` meets every constraint of `s`. -/
@[expose] public def Scheme.Holds (s : Scheme) (td : TypeDecls) (σ : TySubst) : Prop :=
  ∀ c ∈ s.constraints, c.check td σ = true

/-- Match the operand types `ts` against the parameters `ps`, the first being operand `i + 1`. -/
@[expose] public def Scheme.matchOperands (name : String) :
    Nat → List PTy → List Ty → TySubst → Except String TySubst
  | _, [], [], σ => .ok σ
  | i, p :: ps, t :: ts, σ =>
    match p.unify t σ with
    | some σ' => Scheme.matchOperands name (i + 1) ps ts σ'
    | none =>
      .error s!"operand {i + 1} of `{name}` has type {t} where {PTy.renderWith σ false p} was \
        expected"
  | _, _, _, _ => .error s!"`{name}` is given the wrong number of operands"

/-- The variables `s` fixes from type arguments and operand types, as matching leaves them. -/
@[expose] public def Scheme.solve (name : String) (s : Scheme) (tys ts : List Ty) :
    Except String TySubst :=
  Scheme.matchOperands name 0 s.params ts (s.explicit.zip tys)

mutual
/-- One more than the largest type variable `p` mentions, `0` where it mentions none. -/
public def PTy.varBound : PTy → Nat
  | .var n => n + 1
  | .bool | .int | .string | .struct _ | .ind _ => 0
  | .option p | .list p | .array p => p.varBound
  | .except p q | .hashmap p q => max p.varBound q.varBound
  | .tuple ps => PTy.varBoundList ps
  | .fn ps r => max (PTy.varBoundList ps) r.varBound
public def PTy.varBoundList : List PTy → Nat
  | [] => 0
  | p :: ps => max p.varBound (PTy.varBoundList ps)
end

/-- How many type variables `s` has, counting from `0`. -/
public def Scheme.varCount (s : Scheme) : Nat :=
  max (PTy.varBoundList (s.result :: s.params)) (s.explicit.foldl (fun n v => max n (v + 1)) 0)

/-- What each type variable of `s` stands for at type arguments `tys` and operand types `ts`, in
order: the instantiation a backend reads a primitive's types from. -/
public def Scheme.instantiate (name : String) (s : Scheme) (tys ts : List Ty) :
    Except String (List Ty) := do
  let σ ← s.solve name tys ts
  return (List.range s.varCount).map σ.get

/-- The type a primitive called `name` with scheme `s` has at type arguments `tys` and operand types
`ts`, or why it has none. -/
@[expose] public def Scheme.apply (td : TypeDecls) (name : String) (s : Scheme) (tys ts : List Ty) :
    Except String Ty :=
  if tys.length != s.explicit.length then
    .error s!"`{name}` takes {s.explicit.length} type argument(s), but was given {tys.length}"
  else if ts.length != s.params.length then
    .error s!"`{name}` takes {s.params.length} operand(s), but was given {ts.length}"
  else
    match Scheme.matchOperands name 0 s.params ts (s.explicit.zip tys) with
    | .error m => .error m
    | .ok σ =>
      match s.constraints.find? (fun c => !c.check td σ) with
      | some (.orderable n) =>
        .error s!"`{name}` needs values of {σ.get n} to be ordered, but they cannot be"
      | some (.comparable n) =>
        .error s!"`{name}` needs values of {σ.get n} to be compared, but they cannot be"
      | none => .ok (s.result.subst σ)

public theorem Scheme.matchOperands_sound {name : String} :
    ∀ {i : Nat} {ps : List PTy} {ts : List Ty} {σ σ' : TySubst},
      Scheme.matchOperands name i ps ts σ = .ok σ' →
        σ.Extends σ' ∧ ∀ σ'', σ'.Extends σ'' → ps.map (·.subst σ'') = ts
  | _, [], [], σ, σ', h => by
    simp only [Scheme.matchOperands, Except.ok.injEq] at h
    subst h
    exact ⟨TySubst.Extends.refl _, fun _ _ => rfl⟩
  | i, p :: ps, t :: ts, σ, σ', h => by
    simp only [Scheme.matchOperands] at h
    split at h
    · next σ₁ h₁ =>
      have := PTy.fits_pair (PTy.unify_sound p t σ σ₁ h₁) (Scheme.matchOperands_sound h)
      exact ⟨this.1, fun σ'' hx => by simp [(this.2 σ'' hx).1, (this.2 σ'' hx).2]⟩
    · cases h
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by simp [Scheme.matchOperands] at h

/-- What a type a scheme answers with is: the result under a substitution that makes the parameters
the operand types and meets the constraints. -/
public theorem Scheme.apply_sound {td : TypeDecls} {name : String} {s : Scheme} {tys ts : List Ty}
    {t : Ty} (h : s.apply td name tys ts = .ok t) :
    ∃ σ, ts = s.params.map (·.subst σ) ∧ s.Holds td σ ∧ t = s.result.subst σ := by
  simp only [Scheme.apply] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  next σ hm =>
  split at h <;> try cases h
  next hfind =>
  refine ⟨σ, ((Scheme.matchOperands_sound hm).2 σ (TySubst.Extends.refl _)).symm, ?_, ?_⟩
  · intro c hc
    have := List.find?_eq_none.mp hfind c hc
    simpa using this
  · simp_all

/-- A primitive as the type checker sees it: the name it is written and reported under, its type,
and what it does. -/
public structure PrimSig where
  name : String
  scheme : Scheme
  doc : String

/-- The signature of each builtin. -/
@[expose] public def Builtin.sig : Builtin → PrimSig
  | .listReverse => {
      name := "List.reverse"
      scheme := { params := [.list (.var 0)], result := .list (.var 0) }
      doc := "Reverse the given list." }
  | .listLength => {
      name := "List.length"
      scheme := { params := [.list (.var 0)], result := .int }
      doc := "Calculate the length of the given list." }
  | .listMap => {
      name := "List.map"
      scheme := { params := [.list (.var 0), .fn [.var 0] (.var 1)], result := .list (.var 1) }
      doc := "Map a function over lists.

For a list `l` of type `list a`, and a function `f` of type `(a) -> b`, `map l f` produces a `list b`." }
  | .listSortBy => {
      name := "List.sortBy"
      scheme := {
        params := [.list (.var 0), .fn [.var 0, .var 0] .bool]
        result := .list (.var 0) }
      doc := "Sort the given list, applying the given function to compare two elements

> sortBy lst (fun (item1 : ty) (item2 : ty) => item1 <= item2)

The first argument must be a list.
The second argument is a function that compares two elements and returns a boolean if
the first is less than or equal to the second.

`List.sortOn`'s other half: a key is read off one element and the ordering is the key type's own, where
a comparison is handed two and answers for the pair itself.  So this sort asks nothing of any type — \
`Ty.orderable` is what a key must satisfy and a `bool` is a `bool` — which is what lets
a list of structs be sorted by something no ordering reaches." }
  | .listFilter => {
      name := "List.filter"
      scheme := { params := [.list (.var 0), .fn [.var 0] .bool], result := .list (.var 0) }
      doc := "Filter the list by a predicate.

> filter (lst : list α) (p : α → bool)" }
  | .listFlatMap => {
      name := "List.flatMap"
      scheme := {
        params := [.list (.var 0), .fn [.var 0] (.list (.var 1))]
        result := .list (.var 1) }
      doc := "Map a function over lists to produce lists to concatenate.

> flatMap (l : list a) (f : a → list b) : list b" }
  | .listFindIndex => {
      name := "List.findIndex"
      scheme := { params := [.list (.var 0), .fn [.var 0] .bool], result := .option .int }
      doc := "Find the index of the first element of the given list that matches the predicate.

> findIndex : list α → (a → bool) → option int" }
  | .listSortOn => {
      name := "List.sortOn"
      scheme := {
        params := [.list (.var 0), .fn [.var 0] (.var 1)]
        result := .list (.var 0)
        constraints := [.orderable 1] }
      doc := "Sort the given list, applying the given function to project out the sort key.

> sortOn lst (fun (item : ty) item.foo)

The first argument must be a list.
The projection function in the second argument takes a single argument of the same type as the \
elements of the list.  The return type of the projection function must be comparable with the DSL \
less than operation." }
  | .listFoldl => {
      name := "List.foldl"
      scheme := {
        params := [.list (.var 0), .var 1, .fn [.var 1, .var 0] (.var 1)]
        result := .var 1 }
      doc := "Fold the given list from the left, threading an accumulator through the step function.

> foldl (lst : list α) (init : β) (f : (β, α) → β) : β

The step takes the accumulator first and the element second." }
  | .listIndex => {
      name := "List.get?"
      scheme := { params := [.list (.var 0), .int], result := .option (.var 0) }
      doc := "Index into the given list with an integer index.

> lst[idx]

Returns none if the index is out of range and returns some(elt) otherwise." }
  | .arrayIndex => {
      name := "Array.get?"
      scheme := { params := [.array (.var 0), .int], result := .option (.var 0) }
      doc := "Index into the given array with an integer index.

> arr[idx]

Returns none if the index is out of range and returns some(elt) otherwise." }
  | .arrayToList => {
      name := "Array.toList"
      scheme := { params := [.array (.var 0)], result := .list (.var 0) }
      doc := "The elements of an array, in order, as a list.

> Array.toList : array α → list α" }
  | .arrayFromList => {
      name := "Array.fromList"
      scheme := { params := [.list (.var 0)], result := .array (.var 0) }
      doc := "The array holding the elements of a list, in order.

> Array.fromList : list α → array α" }
  | .hashmapEmpty => {
      name := "Map.empty"
      scheme := {
        explicit := [0, 1]
        params := []
        result := .hashmap (.var 0) (.var 1)
        constraints := [.comparable 0] }
      doc := "The empty hashmap with the given key and value types.

> hashmap(k, v)" }
  | .hashmapPut => {
      name := "Map.insert"
      scheme := {
        params := [.hashmap (.var 0) (.var 1), .var 0, .var 1]
        result := .hashmap (.var 0) (.var 1)
        constraints := [.comparable 0] }
      doc := "Augment the given hashmap `m` with a binding of `k` to `v`

> Map.insert(m, k, v)

Creates a new hashmap with the new binding, discarding any previous binding for `k`." }
  | .hashmapGet => {
      name := "Map.get?"
      scheme := {
        params := [.hashmap (.var 0) (.var 1), .var 0]
        result := .option (.var 1)
        constraints := [.comparable 0] }
      doc := "Get the value bound to `k` in `m`, if any.  Returns an `option v`.

> m[k]" }
  | .hashmapMap => {
      name := "Map.map"
      scheme := {
        params := [.hashmap (.var 0) (.var 1), .fn [.var 0, .var 1] (.var 2)]
        result := .hashmap (.var 0) (.var 2)
        constraints := [.comparable 0] }
      doc := "Map a function over a hashmap to produce a new hashmap.

Given a hashmap of type hashmap(k, v1), the mapping function is of type fun(k, v1) -> v2,
producing a hashmap of type hashmap(k, v2)." }
  | .hashmapToList => {
      name := "Map.toList"
      scheme := {
        params := [.hashmap (.var 0) (.var 1)]
        result := .list (.tuple [.var 0, .var 1])
        constraints := [.comparable 0] }
      doc := "Convert a hashmap to a list of pairs." }
  | .stringLength => {
      name := "String.length"
      scheme := { params := [.string], result := .int }
      doc := "Return the length of the given string.

> String.length : string → int" }
  | .filePathFileName => {
      name := "FilePath.fileName"
      scheme := { params := [.string], result := .option .string }
      doc := "The final component of a POSIX path held in a string: what follows its last `/` (all \
of it if there is none), or nothing where that is empty, `.` or `..`.  See `String.posixFileName`.

> FilePath.fileName : string → option string" }
  | .intMin => {
      name := "Comparable.min"
      scheme := { params := [.int, .int], result := .int }
      doc := "Return the minimum of two integer inputs" }
  | .intMax => {
      name := "Comparable.max"
      scheme := { params := [.int, .int], result := .int }
      doc := "Return the maximum of two integer inputs" }

/-- Every builtin, which is what a surface name is looked up among. -/
@[expose] public def Builtin.all : List Builtin :=
  [.listReverse, .listLength, .listMap, .listSortBy, .listFilter, .listFlatMap, .listFindIndex,
    .listSortOn, .listFoldl, .listIndex, .arrayIndex, .arrayToList, .arrayFromList, .hashmapEmpty,
    .hashmapPut, .hashmapGet, .hashmapMap, .hashmapToList, .stringLength, .filePathFileName, .intMin,
    .intMax]

/-- The builtin written `name`, if any. -/
public def Builtin.ofName? (name : String) : Option Builtin :=
  Builtin.all.find? (·.sig.name == name)

/-- The name a primitive is written and reported under. -/
public def PrimRef.name : PrimRef → String
  | .builtin b => b.sig.name
  | .extern n => n

/-- The signature a primitive resolves to: a builtin's own, and nothing for an extern yet. -/
@[expose] public def PrimRef.sig? : PrimRef → Option PrimSig
  | .builtin b => some b.sig
  | .extern _ => none

/-! Applying a builtin's scheme to concrete operand types is a computation `simp` can carry out, so a
`simp` over `Expression.infer_prim_eq_some` settles a builtin's type the way the per-form inversion
lemmas settle a form's (with `List.lookup`, which the substitutions are read through). -/

attribute [simp] PrimRef.sig? Builtin.sig Scheme.apply Scheme.matchOperands PTy.unify Constraint.check
  PTy.unifyList PTy.subst TySubst.get
