module

public import LgtmDeepLean.Lang.IR
public import LgtmDeepLean.Lang.SimpAttrs
public import LgtmDeepLean.Lang.TypeCheck
meta import LgtmDeepLean.Lang.IR
meta import LgtmDeepLean.Lang.TypeCheck

/-! # Values and environments

What an expression evaluates *to*, and what it evaluates *in*, together with what it means for
either to agree with the types `TypeCheck.lean` assigns.  Everything here is stated without
mentioning `Eval`: the evaluation relation is one consumer of this layer, but the notion of a value
having a type, and of an environment describing a context, stands on its own. -/

public inductive Value where
| bool : Bool → Value
| int : Int → Value
| string : String → Value
/-- A value of option type, or nothing: Lean's own `Option`, since the IR's option is Lean's.

Carrying an `Option Value` rather than splitting this into two constructors is what keeps every rule
about one of these a rule about the `Option` it holds — `Value.beq?` compares two by comparing what
they hold, and `Eval`'s two match rules are the two cases of this field.  It is a nested occurrence,
exactly as `list` is, and it holds no type: an empty option is empty whatever it could have held, the
same way an empty list is, so it is `Value.HasType` that says at which type. -/
| option : Option Value → Value
/-- A value of except type: the value a success carried, or the error a failure did.  Lean's own
`Except`, since the IR's except is Lean's.

Carrying an `Except Value Value` rather than splitting this into two constructors is what keeps every
rule about one of these a rule about the `Except` it holds, exactly as `option` carries an `Option`:
`Value.beq?` compares two by comparing what they hold, and `Eval`'s two match rules are the two cases
of this field.

It holds no types, as `option` holds none — which half it carries says only *one* of the two its
type relates, so an error has every except type whose error half its value has, and `Value.HasType`
is what says at which. -/
| except : Except Value Value → Value
| list : List Value → Value
/-- A value of array type: a Lean `Array`, which the extractor renders as an elisp vector.

Typing, equality and evaluation all read it through its `toList`, so it agrees with `list` everywhere
but in how it is stored. -/
| array : Array Value → Value
/-- A hashmap, as the bindings it carries: one pair per key it binds, each key beside the value it
is bound to.

An association list rather than anything cleverer, for the reason `Value.struct` carries one: what
a hashmap *is* here is a finite map, and a list of pairs is the shape in which `Eval` can both read
one and rebind one with no declaration and no ordering to hand.  `KeyValues.erase?` is what keeps a
key from appearing twice, so a put removes the binding it replaces rather than shadowing it.

The *order* of the bindings is the order they were put in, and nothing canonicalizes it: two maps
binding the same keys to the same values are different `Value`s whenever they were built in
different orders.  That is why `Ty.comparable` turns a hashmap type down — a structural comparison
would answer something other than whether the two are the same map — and it is the one thing a
canonical form would change.

It holds no types, as `list` holds none: at which types its keys and values stand is what
`Value.HasType` says, and an empty hashmap has every hashmap type the way an empty list has every
list type. -/
| hashmap : List (Value × Value) → Value
/-- A fixed-length sequence of values, one per type its tuple type gives: what
`Expression.hashmapToList` makes of one binding of a hashmap.

A `List Value` the way `list` is, and the two are told apart by nothing but which constructor they
are: a list is homogeneous and of any length, a tuple is positional and of the length its type
fixes, and it is `Value.HasType` that says which of those the values are held to.  That is the same
division of labour as between `Value.struct` and its declaration's fields — the value is the values,
and the shape they have to have is the type's business.

It holds no types, as `list` and `hashmap` hold none.  The empty tuple is the one value of
`tuple []`, which is the one tuple type that constrains nothing. -/
| tuple : List Value → Value
/-- A function together with the environment it was written in: the bindings it captured and the
globals it was reached among, then the parameters and body of the `lam` itself.

The parameters are annotated the way `lam` annotates them, so a closure carries everything needed
to say what type it has.

The two halves of the environment are stored separately rather than as an `Env`, because an `Env`
holding `Value`s and a `Value` holding an `Env` would have to be declared in a `mutual` block, and
a structure declared there has neither definitional eta nor reducing projections.  `Env.closure`
is the way to build one of these from an environment, and `Env.HasType` is what says the two halves
belong together. -/
| closure : List (String × Value) → Globals → List (String × Ty) → Expression → Value
/-- An instance of the struct of the given name, with each of its fields bound to a value.

The name is all that says what this is: which fields it ought to have, and at what types, is the
business of the `StructDecl` that name resolves to, and `Value.HasType` is where the two are held
against each other.  A struct value on its own is just a name and an association list, the same way
`Ty.struct` is just a name.

The field names are spelled `String` rather than `FieldName` — the same type — because the automatic
`sizeOf` for a nested inductive treats the abbreviation as a second shape of list and then fails to
prove the two agree.  `FieldValues` is the name to use everywhere else. -/
| struct : String → List (String × Value) → Value
/-- A value of the inductive type of the given name, built by the constructor of the given name out
of one value per data type that constructor declares.

A name, a constructor and its data, and nothing else — the same way `Value.struct` is a name and its
fields.  Which constructors the type has and what each one carries is the business of the
`InductiveDecl` the type's name resolves to, and `Value.HasType` is where the two are held against
each other.

The type's name is carried as well as the constructor's because a constructor name on its own does
not say which declaration to look in, exactly as in `Expression.indNew`.  The values are positional,
because a constructor's data is: the names belong to whichever `indMatch` alternative takes this
apart. -/
| ind : String → CtorName → List Value → Value

/-- The values of the variables in scope, innermost binding first.

This could be thought of as the `Value`-level counterpart of `Context`.

It cannot be used in `Value.closure`, which is where the first such list appears: an abbreviation
mentioning `Value` has to come after it to avoid a `mutual` group that makes proofs more difficult. -/
public abbrev Bindings := List (String × Value)

/-- What a struct's fields are bound to, in the order the expression that built it wrote them.

Which is not necessarily its declaration's order: a `structNew` may name the declaration's fields in
any order, and the value keeps the order it was written in.  Every rule that relates a struct value
to its declaration therefore goes by name — see `Value.HasType`'s struct case.

The `Value`-level counterpart of a `StructDecl`'s `fields`, and, like `Bindings`, an abbreviation
that cannot be used in the constructor it describes: it mentions `Value`, so it has to come after
it. -/
public abbrev FieldValues := List (FieldName × Value)

/-- What a hashmap binds: one pair per key, each key beside its value.

The `Value`-level counterpart of nothing at all — a hashmap type relates two types and names no
declaration — and, like `FieldValues`, an abbreviation that cannot be used in the constructor it
describes.

Both halves are `Value`s, so this is read by `Value.beq?` rather than by `List.lookup`: a key is
found by comparing it with the keys the map carries, which is a comparison that may have no answer.
`KeyValues.lookup?` and `KeyValues.erase?` are where that happens. -/
public abbrev KeyValues := List (Value × Value)

/-- `fvs` with every field `us` names rebound to the value `us` gives it: the fields `structUpdate`
produces.

Rebinding in place rather than pushing the new values in front is what keeps a struct value's fields
exactly the ones it was built with, in the order it was built with, however many times it is updated
— so an update changes what a field is bound to and nothing else.  That is also what makes it
obviously type-preserving: the two halves of `Value.HasType`'s struct case that talk about *which*
fields there are survive it untouched.

A field `us` names that `fvs` does not have is dropped, which is a case the type checker has already
ruled out. -/
@[expose] public def FieldValues.update (fvs us : FieldValues) : FieldValues :=
  fvs.map fun p =>
    match us.lookup p.1 with
    | some v => (p.1, v)
    | none => p

/-- What an update does to a single field: rebinds it if the update names it, leaves it alone
otherwise, and introduces nothing. -/
@[simp] public theorem FieldValues.lookup_update {fvs us : FieldValues} {f : FieldName} :
    (FieldValues.update fvs us).lookup f = (fvs.lookup f).map fun v => (us.lookup f).getD v := by
  induction fvs with
  | nil => simp [FieldValues.update]
  | cons p fvs ih =>
      obtain ⟨g, v⟩ := p
      have hhead : FieldValues.update ((g, v) :: fvs) us
          = (g, (us.lookup g).getD v) :: FieldValues.update fvs us := by
        cases hu : us.lookup g <;> simp [FieldValues.update, hu]
      rw [hhead, List.lookup_cons, List.lookup_cons]
      by_cases h : f == g
      · obtain rfl : f = g := by grind
        simp
      · simpa [h] using ih

/-- And what it does to *which* fields there are: nothing.  Rebinding happens in place, so the names
come out in the order they went in, which is what carries `Value.HasType`'s names clause across an
update. -/
@[simp] public theorem FieldValues.map_fst_update {fvs us : FieldValues} :
    (FieldValues.update fvs us).map Prod.fst = fvs.map Prod.fst := by
  induction fvs with
  | nil => simp [FieldValues.update]
  | cons p fvs ih =>
      obtain ⟨g, v⟩ := p
      cases hu : us.lookup g <;> simpa [FieldValues.update, hu] using ih

/-- Two association lists whose names are a permutation of each other resolve the same names.

`List.lookup_isSome_congr` for a permutation rather than for equal name lists, which is what
`Value.HasType`'s names clause now gives: what a lookup can answer depends on which names are there
and not on their order. -/
public theorem List.lookup_isSome_of_perm_keys {α β γ : Type} [BEq α] [LawfulBEq α]
    {as : List (α × β)} {bs : List (α × γ)}
    (h : (as.map Prod.fst).Perm (bs.map Prod.fst)) (k : α) :
    (as.lookup k).isSome = (bs.lookup k).isSome := by
  have hmem := h.mem_iff (a := k)
  simp only [List.mem_map] at hmem
  have ha : (as.lookup k).isSome = true ↔ ∃ p, p ∈ as ∧ (k == p.fst) = true :=
    List.lookup_isSome_iff
  have hb : (bs.lookup k).isSome = true ↔ ∃ p, p ∈ bs ∧ (k == p.fst) = true :=
    List.lookup_isSome_iff
  rw [Bool.eq_iff_iff, ha, hb]
  grind

/-- The value `f` is bound to in `fvs` beside the fields that are left, or `none` where `fvs` does
not bind `f`.

`List.lookup` with the binding it found taken out.  `Value.beqFields?` walks a struct value's fields
with this, so a field is matched by name rather than by position; taking the binding out is what
keeps two fields of one name from both matching the same field on the other side.  The first binding
for `f` is the one found and the one removed, the way `List.lookup` stops at the first. -/
@[expose] public def FieldValues.extract? (f : FieldName) :
    FieldValues → Option (Value × FieldValues)
  | [] => none
  | (g, b) :: fvs =>
    if f == g then some (b, fvs)
    else (FieldValues.extract? f fvs).map fun p => (p.1, (g, b) :: p.2)

/-- What an extraction found is what a lookup finds: both stop at the first binding for the name.

This is what ties the walk to `Value.HasType`'s struct case, which reads a value's fields by `lookup`
and never by position. -/
public theorem FieldValues.lookup_of_extract? {fvs : FieldValues} {f : FieldName} {b : Value}
    {rest : FieldValues} (h : FieldValues.extract? f fvs = some (b, rest)) :
    fvs.lookup f = some b := by
  induction fvs generalizing b rest with
  | nil => simp [FieldValues.extract?] at h
  | cons p fvs ih =>
      obtain ⟨g, b'⟩ := p
      rw [FieldValues.extract?] at h
      split at h
      · next hfg =>
          obtain ⟨rfl, -⟩ : b = b' ∧ rest = fvs := by simpa using h.symm
          simp [List.lookup_cons, hfg]
      · next hfg =>
          obtain ⟨⟨b'', rest'⟩, hq, hpair⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨rfl, -⟩ : b = b'' ∧ rest = (g, b') :: rest' := by simpa using hpair.symm
          simpa [List.lookup_cons, hfg] using ih hq

/-- And an extraction finds a binding exactly when a lookup does, so a field the other value binds
is one this walk never gives up on — which is how typing makes `Value.beqFields?` total. -/
@[simp] public theorem FieldValues.extract?_isSome {fvs : FieldValues} {f : FieldName} :
    (FieldValues.extract? f fvs).isSome = (fvs.lookup f).isSome := by
  induction fvs with
  | nil => simp [FieldValues.extract?]
  | cons p fvs ih =>
      obtain ⟨g, b⟩ := p
      by_cases hfg : f == g
      · simp [FieldValues.extract?, List.lookup_cons, hfg]
      · simp [FieldValues.extract?, List.lookup_cons, hfg, Option.isSome_map, ih]

/-! ## Structural equality

What `Expression.equals` compares two values with, and where a value of function type stops it.

It is a function rather than a rule of `Eval` because there is nothing about *evaluation* in it: two
values are equal or they are not, and this says which, given that it can be said at all — equal up
to the order a struct carries its fields in, which is `Value.Equiv`.
`Ty.comparable` is the type-level counterpart — the types from which no function type is reachable,
which are exactly the types whose values hold no closure anywhere — so an `equals` that type checks is
one this never has to give up on. -/

mutual

/-- Whether `a` and `b` are the same value, or `none` where they cannot be compared at all.

Deep and structural: two lists are equal when they hold the same values in the same order, two
tuples when they do — the same walk, since a tuple is positional too — two options when they are
both empty or both hold the same value, two struct values when they are of the same struct and every
field holds the same value under the same name, and two values of an inductive type when they are of
the same type, were built by the same constructor, and that constructor's data is the same value for
value.

Every position but a struct's fields is matched up positionally, so what a `true` means is Lean's
own `=` everywhere a struct does not come into it, and equality up to the order a struct carries its
fields in where one does.  `Value.Equiv` is that relation, and `Value.beq?_eq_some_iff` is the
statement that this decides it.

A closure is what `none` is for.  Two functions are the same function when they agree on every
argument, which is a question about what they *do*: no value carries enough to settle it, and a
comparison of the bindings two closures captured would be answering something else — so a comparison
involving one has no answer here rather than a misleading one.

`none` also covers the pairs that disagree about which *type* they carry, an `int` against a `string`
or two struct values of different structs among them.  Those are pairs typing rules out as surely as
a closure is, and there is no equality between values of different types for them to be an answer
about.

What decides `false` without looking further is a difference in shape *within* one type: two lists of
different lengths, an empty option against one that holds a value, a success against an error, and
two values of an inductive type built by different constructors.  All are genuinely different values,
and none needs anything underneath it compared to say so. -/
@[expose] public def Value.beq? : Value → Value → Option Bool
  | .bool a, .bool b => some (a == b)
  | .int a, .int b => some (a == b)
  | .string a, .string b => some (a == b)
  | .option (some a), .option (some b) => Value.beq? a b
  | .option none, .option none => some true
  | .option _, .option _ => some false
  | .except (.ok a), .except (.ok b) => Value.beq? a b
  | .except (.error a), .except (.error b) => Value.beq? a b
  | .except _, .except _ => some false
  | .list as, .list bs => Value.beqList? as bs
  | .array ⟨as⟩, .array ⟨bs⟩ => Value.beqList? as bs
  | .tuple as, .tuple bs => Value.beqList? as bs
  | .struct n fas, .struct m fbs => if n == m then Value.beqFields? fas fbs else none
  | .ind n c as, .ind m d bs =>
    if n == m then (if c == d then Value.beqList? as bs else some false) else none
  | _, _ => none

/-- Whether `as` and `bs` are the same values in the same order: the element type of a list and the
data of a constructor are both compared position by position, and this is the walk both take.

Lists of different lengths are different, which is the one answer reached without comparing anything.
Lists of the same length are compared throughout — the result is `none` if any pair of elements is
incomparable, rather than `false` as soon as one pair differs — so that a comparison succeeds exactly
when it could look everywhere it would have had to. -/
@[expose] public def Value.beqList? : List Value → List Value → Option Bool
  | [], [] => some true
  | a :: as, b :: bs =>
    match Value.beq? a b, Value.beqList? as bs with
    | some x, some y => some (x && y)
    | _, _ => none
  | _, _ => some false

/-- Whether two struct values' fields hold the same values: the same fields, by name, each bound to
equal values, whatever order either value carries them in.

By name rather than by position, which is what makes this total wherever `Ty.comparable` says a
comparison can be made.  A `structNew` may write the declaration's fields in any order (see
`Expression.fieldsComplete`) and the value keeps the order it was written in, so two values of one
struct type need not carry their fields the same way round; compared positionally, such a pair had
no answer at all — two well-typed values a comparison gave up on, which is a failure of progress
rather than a question this cannot be asked.

`FieldValues.extract?` is the walk: each field on the left is found by name on the right and *taken
out*, so two fields of one name on the left match two distinct fields of that name on the right
rather than both matching the first.  A name the right value does not bind, and fields of the right
value left over once the left has run out, are `false` — the answer two lists of different lengths
get in `Value.beqList?`, and for the same reason: those are genuinely different values.

What that costs is the `=` a `true` used to mean.  Two values of one struct type whose fields are in
different orders now compare equal, and they are different `Value`s, so what this decides is
`Value.Equiv` — equality up to the order a struct carries its fields in — and `Value.equiv_of_beq?`
is what a proof reads a `true` with.  `Value.ne_of_beq?` is unaffected: a `false` is still a pair of
values Lean's `=` holds apart.

`none` is left for what `Value.beq?` has no answer for anywhere — a closure, or a hashmap, among the
values two fields of one name hold.

The field names are spelled `String` rather than `FieldName` for the reason `Value.struct` spells
them that way. -/
@[expose] public def Value.beqFields? : List (String × Value) → List (String × Value) →
    Option Bool
  | [], [] => some true
  | [], _ :: _ => some false
  | (f, a) :: fas, fbs =>
    match FieldValues.extract? f fbs with
    | some (b, rest) =>
      match Value.beq? a b, Value.beqFields? fas rest with
      | some x, some y => some (x && y)
      | _, _ => none
    | none => some false

end

/-! ## Equality up to the order a struct carries its fields in

What `Value.beq?` decides.  It is Lean's own `=` at every position but a struct's fields, which are
matched up by name rather than by position: two values of one struct type may carry the declaration's
fields in different orders — a `structNew` may write them in any order, and the value keeps the order
it was written in — and no comparison of two well-typed values should depend on which way round
either of them was built.

So this is the relation two struct values of one type stand in when they bind the same values to the
same names, and `=` otherwise.  A closure and a hashmap fall to the last case and are held to `=`:
`Value.beq?` has no answer for either, so nothing is claimed about them — what the case is for is
the pairs that disagree about which *constructor* they carry, where `=` is already false.

It mirrors `Value.beq?` case for case, which is what makes `Value.beq?_eq_some_iff` the same
induction the positional version was.

Reflexivity is what is proved of it here, because that is what `Value.ne_of_beq?` needs.  Symmetry
and transitivity are not: nothing in the development asks for either yet, and both are a second
induction over the field walk rather than a consequence of this definition. -/

mutual

@[expose] public def Value.Equiv : Value → Value → Prop
  | .bool a, .bool b => a = b
  | .int a, .int b => a = b
  | .string a, .string b => a = b
  | .option (some a), .option (some b) => Value.Equiv a b
  | .except (.ok a), .except (.ok b) => Value.Equiv a b
  | .except (.error a), .except (.error b) => Value.Equiv a b
  | .list as, .list bs => Value.EquivList as bs
  | .array ⟨as⟩, .array ⟨bs⟩ => Value.EquivList as bs
  | .tuple as, .tuple bs => Value.EquivList as bs
  | .struct n fas, .struct m fbs => n = m ∧ Value.EquivFields fas fbs
  | .ind n c as, .ind m d bs => n = m ∧ c = d ∧ Value.EquivList as bs
  | a, b => a = b

/-- Positionally, which is how a list's elements and a constructor's data are compared. -/
@[expose] public def Value.EquivList : List Value → List Value → Prop
  | [], [] => True
  | a :: as, b :: bs => Value.Equiv a b ∧ Value.EquivList as bs
  | _, _ => False

/-- By name, which is the one place this is not `=`: `FieldValues.extract?` is the same walk
`Value.beqFields?` makes, so a field of either value is matched with the field of that name on the
other side and with no other. -/
@[expose] public def Value.EquivFields : List (String × Value) → List (String × Value) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | (f, a) :: fas, fbs =>
    match FieldValues.extract? f fbs with
    | some (b, rest) => Value.Equiv a b ∧ Value.EquivFields fas rest
    | none => False

end

mutual

/-- Every value is equivalent to itself.

Unconditionally, unlike a comparison of a value with itself: `Value.beq?` gives `none` for a closure
and for a hashmap, where this holds of them by `=`.  It is what `Value.ne_of_beq?` is proved from —
a comparison that came out `false` of a value and itself would contradict it. -/
public theorem Value.Equiv.refl : ∀ (a : Value), Value.Equiv a a
  | .bool b => by simp [Value.Equiv]
  | .int i => by simp [Value.Equiv]
  | .string s => by simp [Value.Equiv]
  | .option none => by simp [Value.Equiv]
  | .option (some a) => by simpa [Value.Equiv] using Value.Equiv.refl a
  | .except (.ok a) => by simpa [Value.Equiv] using Value.Equiv.refl a
  | .except (.error a) => by simpa [Value.Equiv] using Value.Equiv.refl a
  | .list as => by simpa [Value.Equiv] using Value.EquivList.refl as
  | .array ⟨as⟩ => by simpa [Value.Equiv] using Value.EquivList.refl as
  | .tuple as => by simpa [Value.Equiv] using Value.EquivList.refl as
  | .hashmap kvs => by simp [Value.Equiv]
  | .closure cb cg ps body => by simp [Value.Equiv]
  | .struct n fvs => by simpa [Value.Equiv] using Value.EquivFields.refl fvs
  | .ind n c vs => by simpa [Value.Equiv] using Value.EquivList.refl vs

public theorem Value.EquivList.refl : ∀ (as : List Value), Value.EquivList as as
  | [] => by simp [Value.EquivList]
  | a :: as => by
    exact ⟨Value.Equiv.refl a, Value.EquivList.refl as⟩

/-- The extraction takes out the very field it matched, so the fields left are the tail — which is
what makes this hold of a value that binds one name twice, where matching by `lookup` alone would
compare the second occurrence with the first. -/
public theorem Value.EquivFields.refl : ∀ (fvs : List (String × Value)), Value.EquivFields fvs fvs
  | [] => by simp [Value.EquivFields]
  | (f, a) :: fvs => by
    have hex : FieldValues.extract? f ((f, a) :: fvs) = some (a, fvs) := by
      simp [FieldValues.extract?]
    simp only [Value.EquivFields, hex]
    exact ⟨Value.Equiv.refl a, Value.EquivFields.refl fvs⟩

end

mutual

/-- A comparison that has an answer gives the right one: `true` exactly when the two values are
equivalent.

This is what makes the form usable in a proof.  `Eval`'s rule hands back whatever `Value.beq?` said,
so without this a `bool` that came from an `equals` would be a `bool` and nothing more; with it, the
`true` an evaluation produced *is* the two values standing in `Value.Equiv` — Lean's own `=` wherever
no struct comes into it.

It is an `iff` under one hypothesis rather than two implications because both directions are the same
induction: that a comparison never reports `true` of values that differ, and that it never reports
`false` of values that do not.  Nothing is claimed where the comparison had no answer — there is no
closure in a value of a comparable type, which is the type checker's side of it.

`Value.equiv_of_beq?` and `Value.ne_of_beq?` are the two halves in the form a proof applies. -/
public theorem Value.beq?_eq_some_iff : ∀ (a b : Value) (r : Bool),
    Value.beq? a b = some r → (r = true ↔ Value.Equiv a b)
  | .bool x, b, r => by cases b <;> simp_all [Value.beq?, Value.Equiv] <;> grind
  | .int x, b, r => by cases b <;> simp_all [Value.beq?, Value.Equiv] <;> grind
  | .string x, b, r => by cases b <;> simp_all [Value.beq?, Value.Equiv] <;> grind
  | .option oa, b, r => by
    cases b with
    | option ob =>
      cases oa with
      | none => cases ob <;> simp [Value.beq?, Value.Equiv]
      | some a =>
        cases ob with
        | none => simp [Value.beq?, Value.Equiv]
        | some b =>
          intro h
          simpa [Value.Equiv] using Value.beq?_eq_some_iff a b r (by simpa [Value.beq?] using h)
    | _ => simp [Value.beq?]
  | .except ra, b, r => by
    cases b with
    | except rb =>
      cases ra with
      | error a =>
        cases rb with
        | error b =>
          intro h
          simpa [Value.Equiv] using Value.beq?_eq_some_iff a b r (by simpa [Value.beq?] using h)
        | ok b => simp [Value.beq?, Value.Equiv]
      | ok a =>
        cases rb with
        | error b => simp [Value.beq?, Value.Equiv]
        | ok b =>
          intro h
          simpa [Value.Equiv] using Value.beq?_eq_some_iff a b r (by simpa [Value.beq?] using h)
    | _ => simp [Value.beq?]
  | .list as, b, r => by
    cases b with
    | list bs =>
      intro h
      simpa [Value.Equiv] using Value.beqList?_eq_some_iff as bs r (by simpa [Value.beq?] using h)
    | _ => simp [Value.beq?]
  | .array ⟨as⟩, b, r => by
    cases b with
    | array bs =>
      obtain ⟨bs⟩ := bs
      intro h
      simpa [Value.Equiv] using Value.beqList?_eq_some_iff as bs r (by simpa [Value.beq?] using h)
    | _ => simp [Value.beq?]
  | .tuple as, b, r => by
    cases b with
    | tuple bs =>
      intro h
      simpa [Value.Equiv] using Value.beqList?_eq_some_iff as bs r (by simpa [Value.beq?] using h)
    | _ => simp [Value.beq?]
  | .hashmap kvs, b, r => by cases b <;> simp [Value.beq?]
  | .closure cb cg ps body, b, r => by cases b <;> simp [Value.beq?]
  | .struct n fas, b, r => by
    cases b with
    | struct m fbs =>
      intro h
      by_cases hn : n == m
      · obtain rfl : n = m := by grind
        simpa [Value.Equiv] using
          Value.beqFields?_eq_some_iff fas fbs r (by simpa [Value.beq?] using h)
      · simp [Value.beq?, hn] at h
    | _ => simp [Value.beq?]
  | .ind n c as, b, r => by
    cases b with
    | ind m d bs =>
      intro h
      by_cases hn : n == m
      · obtain rfl : n = m := by grind
        by_cases hc : c == d
        · obtain rfl : c = d := by grind
          simpa [Value.Equiv] using
            Value.beqList?_eq_some_iff as bs r (by simpa [Value.beq?] using h)
        · obtain rfl : r = false := by simpa [Value.beq?, hc] using h.symm
          simp only [Value.Equiv]
          grind
      · simp [Value.beq?, hn] at h
    | _ => simp [Value.beq?]

/-- The positional version of `Value.beq?_eq_some_iff`: the comparison of two lists that has an
answer is `true` exactly when they are equivalent element for element. -/
public theorem Value.beqList?_eq_some_iff : ∀ (as bs : List Value) (r : Bool),
    Value.beqList? as bs = some r → (r = true ↔ Value.EquivList as bs)
  | [], bs, r => by cases bs <;> simp [Value.beqList?, Value.EquivList]
  | a :: as, bs, r => by
    cases bs with
    | nil => simp [Value.beqList?, Value.EquivList]
    | cons b bs =>
      intro h
      rw [Value.beqList?] at h
      split at h
      · next x y hx hy =>
        obtain rfl : r = (x && y) := by grind
        rw [Bool.and_eq_true, Value.beq?_eq_some_iff a b x hx, Value.beqList?_eq_some_iff as bs y hy]
        simp [Value.EquivList]
      · simp at h

/-- The by-name version of `Value.beq?_eq_some_iff`, for the field lists two struct values carry.
Both walks are `FieldValues.extract?`, so the induction follows the comparison step for step: the
field the comparison matched is the field the relation matches. -/
public theorem Value.beqFields?_eq_some_iff : ∀ (fas fbs : List (String × Value)) (r : Bool),
    Value.beqFields? fas fbs = some r → (r = true ↔ Value.EquivFields fas fbs)
  | [], fbs, r => by cases fbs <;> simp [Value.beqFields?, Value.EquivFields]
  | (f, a) :: fas, fbs, r => by
    intro h
    rw [Value.beqFields?] at h
    split at h
    · next b rest hex =>
      simp only [Value.EquivFields, hex]
      split at h
      · next x y hx hy =>
        obtain rfl : r = (x && y) := by grind
        rw [Bool.and_eq_true, Value.beq?_eq_some_iff a b x hx,
          Value.beqFields?_eq_some_iff fas rest y hy]
      · simp at h
    · next hex =>
      obtain rfl : r = false := by simpa using h.symm
      simp only [Value.EquivFields, hex]
      simp

end

/-- Two values a comparison called equal are equivalent: the same value, up to the order a struct
carries its fields in.

`Value.eq_of_beq?` as it was — Lean's own `=` — is what this gave before `Value.beqFields?` matched
fields by name, and it is what it still comes to wherever no struct is involved: `Value.Equiv` is `=`
at every other position. -/
public theorem Value.equiv_of_beq? {a b : Value} (h : Value.beq? a b = some true) :
    Value.Equiv a b :=
  (Value.beq?_eq_some_iff a b true h).mp rfl

/-- And two it called unequal are unequal — Lean's own `≠`, which the `false` half does still give:
a value is equivalent to itself, so a comparison that said `false` of two equal values would
contradict `Value.Equiv.refl`. -/
public theorem Value.ne_of_beq? {a b : Value} (h : Value.beq? a b = some false) : a ≠ b := by
  intro heq
  subst heq
  simpa using (Value.beq?_eq_some_iff a a false h).mpr (Value.Equiv.refl a)

/-! ## Structural ordering

What `Expression.lt` and `Expression.le` compare two values with, and where a value of a type with
no ordering stops it.

One three-way comparison with `Value.lt?` and `Value.le?` reading an answer off it, rather than two
comparisons walking the values separately.  That is what a lexicographic comparison needs: the first
position two lists disagree at is what decides them, and finding it means asking of each pair in
turn whether it is less, greater, or neither — which is the question the two predicates do not
answer and the one `Ordering` is.  The two forms then differ in nothing but how they read it, which
is also all that typing them differs in.

`Ty.orderable` is the type-level counterpart, as `Ty.comparable` is for `Value.beq?`, and the two
are in step the same way: a `lt` or an `le` that type checks is one this never has to give up on.
It is a function rather than a rule of `Eval` for the reason `Value.beq?` is one — there is nothing
about *evaluation* in it. -/

/-- The three-way comparison Lean's own `<` and `==` make of two values of a type that has both.

`compareOfLessAndEq` written with `==` in place of `DecidableEq`, rather than the library's `compare`
itself, because the `Ord` instance for `String` has no exposed body: a comparison reached through it
is one nothing outside the module it is declared in can reduce, and the `rfl`s that say what a
particular comparison came to are the whole of how the forms are tested.  Written out, the leaves
reduce the way `Value.beq?`'s do. -/
@[expose] public def Ordering.ofLessAndBEq {α : Type} [LT α] [DecidableLT α] [BEq α] (a b : α) :
    Ordering :=
  if a < b then .lt else if a == b then .eq else .gt

/-- One of the three answers is `lt`, and it is the one Lean's `<` gives: the other two branches are
reached only where `<` already said `false`. -/
@[simp] public theorem Ordering.isLT_ofLessAndBEq {α : Type} [LT α] [DecidableLT α] [BEq α]
    {a b : α} : (Ordering.ofLessAndBEq a b).isLT = decide (a < b) := by
  rw [Ordering.ofLessAndBEq]
  split <;> try split
  all_goals simp_all

/-- And `eq` is the one `==` gives, where `==` means equality. -/
public theorem Ordering.eq_of_ofLessAndBEq {α : Type} [LT α] [DecidableLT α] [BEq α] [LawfulBEq α]
    {a b : α} (h : Ordering.ofLessAndBEq a b = .eq) : a = b := by
  rw [Ordering.ofLessAndBEq] at h
  split at h
  · simp at h
  · split at h
    · grind
    · simp at h

mutual

/-- How `a` compares with `b`, or `none` where the two cannot be compared at all.

`int`s and `string`s are compared with Lean's own `<` and `==`, the way `Value.beq?` compares them
with Lean's own `==`.  An empty option comes before one that holds a value, and two that hold values
are their values compared.  Lists and tuples are compared lexicographically by the same walk — a
tuple is positional too — so the first position they disagree at is what decides them.

`none` is what a `bool`, an except, a hashmap, a closure, a struct value and a value of an inductive
type all get, which is fewer answers than `Value.beq?` gives: an ordering is claimed here only for
the types `Ty.orderable` accepts, and those are exactly the ones above.  An except is the one of
them an *option* of the same types would be answered for — see `Ty.orderable_except` for why the two
part company.  It also covers the pairs that
disagree about which type they carry, as `Value.beq?`'s does — those are pairs typing rules out, and
there is no ordering between values of different types to be an answer about. -/
@[expose] public def Value.cmp? : Value → Value → Option Ordering
  | .int a, .int b => some (Ordering.ofLessAndBEq a b)
  | .string a, .string b => some (Ordering.ofLessAndBEq a b)
  | .option none, .option none => some .eq
  | .option none, .option (some _) => some .lt
  | .option (some _), .option none => some .gt
  | .option (some a), .option (some b) => Value.cmp? a b
  | .list as, .list bs => Value.cmpList? as bs
  | .tuple as, .tuple bs => Value.cmpList? as bs
  | _, _ => none

/-- How `as` compares with `bs` lexicographically: the first position they disagree at decides them,
and a list that runs out first comes before one that has not.

The elements after that first disagreement are not compared, which is where this parts company with
`Value.beqList?`.  That one compares throughout and answers `none` if any pair of elements is
incomparable, because an equality has to be able to look everywhere it would have had to; a
lexicographic comparison would not have had to look past the first disagreement, so a pair beyond it
that has no answer is one this never asks about. -/
@[expose] public def Value.cmpList? : List Value → List Value → Option Ordering
  | [], [] => some .eq
  | [], _ :: _ => some .lt
  | _ :: _, [] => some .gt
  | a :: as, b :: bs =>
    match Value.cmp? a b with
    | some .eq => Value.cmpList? as bs
    | some o => some o
    | none => none

end

/-- Whether `a` comes before `b`, or `none` where the two cannot be compared. -/
@[expose] public def Value.lt? (a b : Value) : Option Bool := (Value.cmp? a b).map Ordering.isLT

/-- Whether `a` comes before `b` or is `b`, or `none` where the two cannot be compared.

The same comparison as `Value.lt?` read one answer wider, which is the whole of what the two forms
differ in: `Ordering.eq` is the one result they disagree about. -/
@[expose] public def Value.le? (a b : Value) : Option Bool := (Value.cmp? a b).map Ordering.isLE

mutual

/-- A comparison that called two values equal found two equal values.

This is the ordering's counterpart of `Value.equiv_of_beq?`, and it is what makes the forms usable in
a proof: `Eval` hands back whatever `Value.cmp?` said, so without it an `le` that came out `true` of
two values would say nothing about which of the two cases it came out `true` for.

It is Lean's own `=` rather than `Value.Equiv`, which the equality gives: `Ty.orderable` turns a
struct down, so no field order ever comes into a comparison this answers.

Only this direction holds.  Its converse would be reflexivity — that comparing a value with itself
says `Ordering.eq` — and that is false of a value this gives up on, a closure among them, so it is a
fact about values of orderable types rather than about values. -/
public theorem Value.eq_of_cmp? : ∀ (a b : Value), Value.cmp? a b = some .eq → a = b
  | .int x, b => by
    cases b with
    | int y =>
      intro h
      simp only [Value.cmp?, Option.some.injEq] at h
      simp [Ordering.eq_of_ofLessAndBEq h]
    | _ => simp [Value.cmp?]
  | .string x, b => by
    cases b with
    | string y =>
      intro h
      simp only [Value.cmp?, Option.some.injEq] at h
      simp [Ordering.eq_of_ofLessAndBEq h]
    | _ => simp [Value.cmp?]
  | .option oa, b => by
    cases b with
    | option ob =>
      cases oa with
      | none => cases ob <;> simp [Value.cmp?]
      | some a =>
        cases ob with
        | none => simp [Value.cmp?]
        | some b =>
          intro h
          simpa using Value.eq_of_cmp? a b (by simpa [Value.cmp?] using h)
    | _ => simp [Value.cmp?]
  | .list as, b => by
    cases b with
    | list bs =>
      intro h
      simpa using Value.eq_of_cmpList? as bs (by simpa [Value.cmp?] using h)
    | _ => simp [Value.cmp?]
  | .tuple as, b => by
    cases b with
    | tuple bs =>
      intro h
      simpa using Value.eq_of_cmpList? as bs (by simpa [Value.cmp?] using h)
    | _ => simp [Value.cmp?]
  | .bool x, b => by cases b <;> simp [Value.cmp?]
  | .except r, b => by cases b <;> simp [Value.cmp?]
  | .array as, b => by cases b <;> simp [Value.cmp?]
  | .hashmap kvs, b => by cases b <;> simp [Value.cmp?]
  | .closure cb cg ps body, b => by cases b <;> simp [Value.cmp?]
  | .struct n fvs, b => by cases b <;> simp [Value.cmp?]
  | .ind n c vs, b => by cases b <;> simp [Value.cmp?]

/-- The positional version of `Value.eq_of_cmp?`: two lists a lexicographic comparison called equal
are the same list.

A list that ran out before the other is answered for without the elements coming into it, so the
only way to `Ordering.eq` is through every position, which is what makes this an induction over the
two lists together. -/
public theorem Value.eq_of_cmpList? : ∀ (as bs : List Value),
    Value.cmpList? as bs = some .eq → as = bs
  | [], bs => by cases bs <;> simp [Value.cmpList?]
  | a :: as, bs => by
    cases bs with
    | nil => simp [Value.cmpList?]
    | cons b bs =>
      intro h
      rw [Value.cmpList?] at h
      split at h
      · next heq =>
        rw [Value.eq_of_cmp? a b heq, Value.eq_of_cmpList? as bs h]
      · grind
      · simp at h

end

/-! What the two forms come to at the leaves: Lean's own `<` and `≤` on the `Int`s or the `String`s
two values carry.  This is where a proof about a declaration that compares numbers ends up, so these
are the facts it carries on with. -/

@[simp] public theorem Value.lt?_int {a b : Int} :
    Value.lt? (.int a) (.int b) = some (decide (a < b)) := by
  simp [Value.lt?, Value.cmp?]

@[simp] public theorem Value.lt?_string {a b : String} :
    Value.lt? (.string a) (.string b) = some (decide (a < b)) := by
  simp [Value.lt?, Value.cmp?]

/-! `le?` takes more saying than `lt?` does, at either leaf.  `Ordering.lt` is the answer `<` itself
gave, so `Value.lt?` is that answer and nothing else; `Ordering.gt` is the answer *neither* branch
gave, so reading `le?` off it is where the type's own ordering comes in — that nothing is both
greater and less, and that two values neither below nor above each other are the same value. -/

@[simp] public theorem Value.le?_int {a b : Int} :
    Value.le? (.int a) (.int b) = some (decide (a ≤ b)) := by
  rw [Value.le?, Value.cmp?, Option.map_some, Option.some.injEq, Ordering.ofLessAndBEq]
  split <;> try split
  all_goals simp_all [Ordering.isLE] <;> omega

@[simp] public theorem Value.le?_string {a b : String} :
    Value.le? (.string a) (.string b) = some (decide (a ≤ b)) := by
  rw [Value.le?, Value.cmp?, Option.map_some, Option.some.injEq, Ordering.ofLessAndBEq]
  split
  · next h => simp [Ordering.isLE, Std.le_of_lt h]
  · next h =>
      rw [String.not_lt] at h
      split
      · next heq => simp [Ordering.isLE, show a = b by grind]
      · next hne =>
          simp only [Ordering.isLE, Bool.false_eq, decide_eq_false_iff_not]
          exact fun hle => hne (by simp [String.le_antisymm hle h])

/-! ## Sorting by a key

What `Expression.listSortOn` puts a list in order with: its elements paired with the keys a
projection produced for them, ordered by those keys.

A function rather than a premise saying the result is some sorted permutation of the elements,
because `List.mergeSort` is stable and a permutation is not: a key several elements share is one
that several orderings of them are each sorted under, so a premise would leave the form with no one
value and `Eval` with nothing to hand back.  Equal keys keep the order they came in instead, which
is one answer and the one every stable sort gives.

The comparison is `Value.le?` read as a `Bool`, which is what a `mergeSort` takes.  It has to be
`le?` rather than `lt?`: a merge takes from the left while the left is not *after* the right, and
that is what leaves equal keys where they were.  The pairs the comparison has no answer for are
read as `false` here, and they decide nothing — `Eval`'s rule for the form is stuck on a list whose
keys are not all comparable, exactly as `ELt` is stuck on an operand with no ordering. -/

/-- The pairs of `vks` — an element beside its key — ordered by their keys, with the elements of
equal keys left in the order they came in. -/
@[expose] public def Value.sortByKey (vks : List (Value × Value)) : List (Value × Value) :=
  vks.mergeSort fun p q => Value.le? p.2 q.2 == some true

/-- Sorting rearranges and nothing else: what comes out is a permutation of what went in.

This is what every fact about a sorted list that is not about its order goes through — how long it
is, which elements it holds, and what types those have. -/
public theorem Value.sortByKey_perm {vks : List (Value × Value)} : (Value.sortByKey vks).Perm vks :=
  List.mergeSort_perm vks _

/-- So an element of a sorted list is an element of the list it came from, and conversely. -/
@[simp] public theorem Value.mem_sortByKey {p : Value × Value} {vks : List (Value × Value)} :
    p ∈ Value.sortByKey vks ↔ p ∈ vks :=
  Value.sortByKey_perm.mem_iff

/-- And it is as long as the list it came from, which is what a sort has in common with a reversal
and with a mapping over a list: one element out per element in. -/
@[simp] public theorem Value.length_sortByKey {vks : List (Value × Value)} :
    (Value.sortByKey vks).length = vks.length :=
  Value.sortByKey_perm.length_eq

/-! ## Sorting with a comparison

What `Expression.listSortBy` puts a list in order with: its elements, ordered by a comparison given
as a function on two of them.

The same `List.mergeSort` and the same stability, so the three facts below are the three above; what
is gone is the pairing, since there are no keys to carry alongside the elements.  The comparison is
the one thing it takes rather than computes: `Value.le?` is what a key-sort compares with, and here
`Eval` supplies a `Value → Value → Bool` that its premises hold to what the DSL function answered on
each pair.  So nothing here is partial — a comparison that could not be evaluated is a sort with no
such function at all, which is what leaves the form stuck. -/

/-- The elements of `vs` ordered by `cmp`, with elements it does not separate left in the order they
came in. -/
@[expose] public def Value.sortWith (cmp : Value → Value → Bool) (vs : List Value) : List Value :=
  vs.mergeSort cmp

/-- Sorting rearranges and nothing else, exactly as `Value.sortByKey_perm` says of the other sort. -/
public theorem Value.sortWith_perm {cmp : Value → Value → Bool} {vs : List Value} :
    (Value.sortWith cmp vs).Perm vs :=
  List.mergeSort_perm vs _

/-- So an element of a sorted list is an element of the list it came from, and conversely. -/
@[simp] public theorem Value.mem_sortWith {v : Value} {cmp : Value → Value → Bool}
    {vs : List Value} : v ∈ Value.sortWith cmp vs ↔ v ∈ vs :=
  Value.sortWith_perm.mem_iff

/-- And it is as long as the list it came from. -/
@[simp] public theorem Value.length_sortWith {cmp : Value → Value → Bool} {vs : List Value} :
    (Value.sortWith cmp vs).length = vs.length :=
  Value.sortWith_perm.length_eq

/-! ### A sort only asks about the elements it was given

`EListSortBy` holds its `cmp` to the DSL function at pairs drawn from the list and says nothing
about any other pair, so two derivations of one `listSortBy` hand back `Value.sortWith` of two
comparisons that agree only on members of the list.  Determinism (`Eval.unique`) therefore needs the
sort to be blind to what a comparison answers off the list, and nothing in Lean core says so:
`Init/Data/List/Sort/Lemmas.lean` has `mergeSort_perm`, `mergeSort_cons`, `mergeSort_append` and
`mergeSort_of_pairwise`, and no congruence.

So the two lemmas below, each following the recursion of the function it is about.  `List.merge`
compares a head against a head and recurses on one side or the other, which is an induction on the
two lengths together; `List.mergeSort` splits, sorts the halves and merges, which is an induction on
the one length through `List.mergeSort_append` — the handle that gives the split without unfolding a
definition the module system does not expose.  Both are stated over *membership* rather than over
all of `α`, which is the whole point: that is the hypothesis `Eval` can supply. -/

/-- Merging is blind to what the comparison answers about a pair it is never asked about: only a
left element against a right one is ever compared. -/
public theorem List.merge_congr {α : Type} {le₁ le₂ : α → α → Bool} :
    ∀ (xs ys : List α), (∀ a ∈ xs, ∀ b ∈ ys, le₁ a b = le₂ a b) →
      List.merge xs ys le₁ = List.merge xs ys le₂
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: xs, y :: ys, h => by
    rw [List.cons_merge_cons, List.cons_merge_cons, h x (by simp) y (by simp)]
    split
    · rw [List.merge_congr xs (y :: ys) fun a ha b hb => h a (by simp [ha]) b hb]
    · rw [List.merge_congr (x :: xs) ys fun a ha b hb => h a ha b (by simp [hb])]
termination_by xs ys => xs.length + ys.length

/-- And so is sorting: two comparisons that agree on every pair of elements of the list sort it the
same way, whatever they say about anything else.

The halves are `take` and `drop` at the balanced point, which is the split `List.mergeSort_append`
asks for; their elements are elements of the list (a sublist's are), so the hypothesis descends to
each half, and `List.mem_mergeSort` carries it through the sorted halves to the merge. -/
public theorem List.mergeSort_congr {α : Type} {le₁ le₂ : α → α → Bool} :
    ∀ (xs : List α), (∀ a ∈ xs, ∀ b ∈ xs, le₁ a b = le₂ a b) →
      xs.mergeSort le₁ = xs.mergeSort le₂
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: xs, h => by
    have hlen : ((a :: b :: xs).take ((xs.length + 3) / 2)).length = (xs.length + 3) / 2 := by
      simp; omega
    have hlen' : ((a :: b :: xs).drop ((xs.length + 3) / 2)).length = (xs.length + 2) / 2 := by
      simp; omega
    have hle₁ : ((a :: b :: xs).drop ((xs.length + 3) / 2)).length ≤
        ((a :: b :: xs).take ((xs.length + 3) / 2)).length := by rw [hlen, hlen']; omega
    have hle₂ : ((a :: b :: xs).take ((xs.length + 3) / 2)).length ≤
        ((a :: b :: xs).drop ((xs.length + 3) / 2)).length + 1 := by rw [hlen, hlen']; omega
    have hmem : ∀ x ∈ (a :: b :: xs).take ((xs.length + 3) / 2), x ∈ a :: b :: xs :=
      fun x hx => (List.take_sublist _ _).mem hx
    have hmem' : ∀ x ∈ (a :: b :: xs).drop ((xs.length + 3) / 2), x ∈ a :: b :: xs :=
      fun x hx => (List.drop_sublist _ _).mem hx
    -- The two halves are shorter than the list, which is what the recursion is on.
    have hdec : ((a :: b :: xs).take ((xs.length + 3) / 2)).length < (a :: b :: xs).length := by
      rw [hlen]; simp; omega
    have hdec' : ((a :: b :: xs).drop ((xs.length + 3) / 2)).length < (a :: b :: xs).length := by
      rw [hlen']; simp; omega
    have happ₁ := List.mergeSort_append (le := le₁) _ _ hle₁ hle₂
    have happ₂ := List.mergeSort_append (le := le₂) _ _ hle₁ hle₂
    rw [List.take_append_drop] at happ₁ happ₂
    rw [happ₁, happ₂,
      List.mergeSort_congr _ fun p hp q hq => h p (hmem p hp) q (hmem q hq),
      List.mergeSort_congr _ fun p hp q hq => h p (hmem' p hp) q (hmem' q hq),
      List.merge_congr _ _ fun p hp q hq =>
        h p (hmem p (List.mem_mergeSort.mp hp)) q (hmem' q (List.mem_mergeSort.mp hq))]
termination_by xs => xs.length

/-- Which is the congruence `Eval.unique` spends at `EListSortBy`: the sort is settled by what the
comparison answers about pairs of elements of the list, and `EListSortBy` pins exactly those. -/
public theorem Value.sortWith_congr {cmp₁ cmp₂ : Value → Value → Bool} {vs : List Value}
    (h : ∀ a ∈ vs, ∀ b ∈ vs, cmp₁ a b = cmp₂ a b) :
    Value.sortWith cmp₁ vs = Value.sortWith cmp₂ vs :=
  List.mergeSort_congr vs h

/-! ## Folding from the left

What `Expression.listFoldl` threads through a list.  `EListFoldl` names the accumulator after each
step, and `List.foldSteps` lines the steps up: the accumulator a step started from, the element, and
the accumulator it produced. -/

/-- The steps of a left fold from `a` over `vs`, where `accs` are the accumulators after each step. -/
@[expose] public def List.foldSteps {α β : Type} (a : α) (vs : List β) (accs : List α) :
    List ((α × β) × α) :=
  ((a :: accs).zip vs).zip accs

@[simp] public theorem List.foldSteps_nil {α β : Type} {a : α} {accs : List α} :
    List.foldSteps a ([] : List β) accs = [] := by
  simp [List.foldSteps]

@[simp] public theorem List.foldSteps_cons_cons {α β : Type} {a b : α} {x : β} {vs : List β}
    {accs : List α} :
    List.foldSteps a (x :: vs) (b :: accs) = ((a, x), b) :: List.foldSteps b vs accs := by
  simp [List.foldSteps]

/-- A step's element is one of the list's. -/
public theorem List.mem_of_mem_foldSteps {α β : Type} {a : α} {vs : List β} {accs : List α}
    {p : (α × β) × α} (h : p ∈ List.foldSteps a vs accs) : p.1.2 ∈ vs :=
  (List.of_mem_zip (List.of_mem_zip h).1).2

/-- A property every step preserves holds of where the fold ends up. -/
public theorem List.foldSteps_induct {α β : Type} {P : α → Prop} :
    ∀ {a : α} {vs : List β} {accs : List α}, vs.length = accs.length → P a →
      (∀ p ∈ List.foldSteps a vs accs, P p.1.1 → P p.2) → P (accs.getLastD a)
  | _, [], [], _, ha, _ => ha
  | a, x :: vs, b :: accs, hlen, ha, hstep => by
    rw [List.getLastD_cons]
    have hb : P b := hstep ((a, x), b) (by simp) ha
    exact List.foldSteps_induct (by simpa using hlen) hb fun p hp => hstep p (by simp [hp])

/-- Two runs of one fold whose steps are each determined by where they start are the same run. -/
public theorem List.foldSteps_unique {α β : Type} {R : α → β → α → Prop} :
    ∀ {a : α} {vs : List β} {accs accs' : List α}, vs.length = accs.length →
      vs.length = accs'.length →
      (∀ p ∈ List.foldSteps a vs accs, ∀ c, R p.1.1 p.1.2 c → c = p.2) →
      (∀ p ∈ List.foldSteps a vs accs', R p.1.1 p.1.2 p.2) → accs = accs'
  | _, [], [], [], _, _, _, _ => rfl
  | a, x :: vs, b :: accs, b' :: accs', hlen, hlen', huniq, hrun => by
    obtain rfl : b' = b := huniq ((a, x), b) (by simp) b' (hrun ((a, x), b') (by simp))
    rw [List.foldSteps_unique (R := R) (a := b') (vs := vs) (accs := accs) (accs' := accs')
      (by simpa using hlen) (by simpa using hlen')
      (fun p hp => huniq p (by simp [hp])) (fun p hp => hrun p (by simp [hp]))]

/-- A run over a prefix of the list agrees with a determined run over the whole list, so the step
after that prefix starts from where the prefix ended up. -/
public theorem List.foldSteps_prefix {α β : Type} {R : α → β → α → Prop} {x : β} {post : List β} :
    ∀ {a : α} {pre : List β} {accs accs' : List α}, (pre ++ x :: post).length = accs.length →
      pre.length = accs'.length →
      (∀ p ∈ List.foldSteps a (pre ++ x :: post) accs, ∀ c, R p.1.1 p.1.2 c → c = p.2) →
      (∀ p ∈ List.foldSteps a pre accs', R p.1.1 p.1.2 p.2) →
      ∃ c, ((accs'.getLastD a, x), c) ∈ List.foldSteps a (pre ++ x :: post) accs
  | a, [], c :: accs, [], _, _, _, _ => ⟨c, by simp⟩
  | a, y :: pre, b :: accs, b' :: accs', hlen, hlen', huniq, hrun => by
    obtain rfl : b' = b := huniq ((a, y), b) (by simp) b' (hrun ((a, y), b') (by simp))
    obtain ⟨c, hc⟩ := List.foldSteps_prefix (R := R) (x := x) (post := post) (a := b') (pre := pre)
      (accs := accs) (accs' := accs') (by simpa using hlen) (by simpa using hlen')
      (fun p hp => huniq p (by simp [hp])) (fun p hp => hrun p (by simp [hp]))
    exact ⟨c, by rw [List.getLastD_cons]; exact List.mem_cons_of_mem _ hc⟩

/-! ## The file name of a path

What `Expression.filePathFileName` hands back. -/

/-- The final component of the POSIX path `s`: what follows its last `/` (all of `s` if there is
none), or `none` where that is empty, `.` or `..`.  This is `(System.FilePath.mk s).fileName` on
POSIX, written out so that it does not depend on the platform's separators. -/
@[expose] public def String.posixFileName (s : String) : Option String :=
  let n := ((s.splitOn "/").getLast?).getD s
  if n == "" || n == "." || n == ".." then none else some n

/-! ## Reading an element of a list

What `Expression.listIndex` hands back: the element at a position, or nothing where the list has no
element there.

A function rather than a premise for the reason `KeyValues.lookup?` is one — there is nothing about
evaluation in it — and total where that is partial: a list either has an element at a position or it
does not, and no value is compared to say which.  So the form has no rule of `Stuck` for a lookup
with no answer, where a get on a hashmap has one. -/

/-- The element of `vs` at `i`, or `none` where `i` is not a position `vs` has.

The index is an `Int` because the IR has no natural number type, so a negative one is a position no
list has rather than something ruled out before the lookup: `i.toNat` reads a negative index as `0`,
which is the one position almost every list does have. -/
@[expose] public def Value.index? (vs : List Value) (i : Int) : Option Value :=
  if i < 0 then none else vs[i.toNat]?

/-- A lookup that found an element found one the list holds.

This is the whole of what typing an index needs about it: a list is homogeneous, so which position
produced the element does not matter — having found one at all is what gives it the element type.
The counterpart of `KeyValues.mem_of_lookup?`, whose key is existential for the same reason. -/
public theorem Value.mem_of_index? {vs : List Value} {i : Int} {v : Value}
    (h : Value.index? vs i = some v) : v ∈ vs := by
  simp only [Value.index?] at h
  split at h
  · simp at h
  · exact List.mem_of_getElem? h

/-- The element of the array `vs` at `i`, or `none` where `i` is not a position it has: what
`Expression.arrayIndex` hands back.  `Value.index?` over an `Array`. -/
@[expose] public def Value.arrayIndex? (vs : Array Value) (i : Int) : Option Value :=
  if i < 0 then none else vs[i.toNat]?

/-- Reading an array is reading its list. -/
public theorem Value.arrayIndex?_eq_index? {vs : Array Value} {i : Int} :
    Value.arrayIndex? vs i = Value.index? vs.toList i := by
  simp [Value.arrayIndex?, Value.index?]

/-- A lookup that found an element found one the array holds. -/
public theorem Value.mem_of_arrayIndex? {vs : Array Value} {i : Int} {v : Value}
    (h : Value.arrayIndex? vs i = some v) : v ∈ vs.toList :=
  Value.mem_of_index? (Value.arrayIndex?_eq_index? ▸ h)

/-! ## Reading and rebinding a hashmap

The two walks along a hashmap's bindings, and what each of them finds.  Both are `Value.beq?` run
along the keys, so both are partial for the reason it is: a key the given one cannot be compared
with is one no answer about that key could be given over, and that is the `none` of the outer
option.  `Ty.comparable` on the key type is what the three typing rules rule it out with, exactly as
`equals` rules out an incomparable operand — a well-typed hashmap form is one neither of these ever
gives up on.

They are functions rather than rules of `Eval` for the reason `Value.beq?` is one: there is nothing
about *evaluation* in either.  A key is bound to a value or it is not, and these say which, given
that it can be said at all. -/

/-- The value `k` is bound to in `kvs`, or `none` where a key cannot be compared with `k`.

The two options are not the same question.  The outer one is whether the lookup has an answer; the
inner one is the answer, and `some none` — a map that does not bind `k` — is as ordinary a result as
a value is.  That is why `hashmapGet` has an option type: a key the map does not bind is not an
error, and `optionMatch` is what reads the two cases.

The first match wins and the keys after it go uncompared, the way `List.lookup` stops at the first
binding.  Nothing is lost by that: `KeyValues.erase?` is what a put rebinds with, so no key is bound
twice for a later binding to be the one meant. -/
@[expose] public def KeyValues.lookup? : KeyValues → Value → Option (Option Value)
  | [], _ => some none
  | (k', v') :: kvs, k =>
    match Value.beq? k' k with
    | some true => some (some v')
    | some false => KeyValues.lookup? kvs k
    | none => none

/-- `kvs` with any binding for `k` dropped, or `none` where a key cannot be compared with `k`.

This is what a put rebinds with: the new binding goes on the front of this, so the previous binding
for that key is gone rather than shadowed and a key is never bound twice.  Rebinding this way rather
than in place — which is what `FieldValues.update` does for a struct — is the difference between a
map, whose keys arrive as values and may be new, and a struct, whose fields are its declaration's
and are all of them there already.

Every key is compared, including those after the one that matched: a map carrying a key that cannot
be compared with `k` has no answer here even where an earlier key already matched, so an erase
succeeds exactly when it could look everywhere it would have had to.  `Value.beqList?` is partial in
the same way and for the same reason. -/
@[expose] public def KeyValues.erase? : KeyValues → Value → Option KeyValues
  | [], _ => some []
  | (k', v') :: kvs, k =>
    match Value.beq? k' k, KeyValues.erase? kvs k with
    | some true, some rest => some rest
    | some false, some rest => some ((k', v') :: rest)
    | _, _ => none

/-- Erasing introduces nothing: every binding the result carries is one the map already carried.

This is the whole of what typing a put needs about it.  A put's value is the new binding on the
front of an erase, so the new binding is typed by the induction hypotheses for the key and the value
expressions, and every other binding is one the map had — which the map's own `Value.HasType`
already speaks for. -/
public theorem KeyValues.mem_of_erase? {kvs kvs' : KeyValues} {k : Value}
    (h : KeyValues.erase? kvs k = some kvs') {p : Value × Value} (hp : p ∈ kvs') : p ∈ kvs := by
  induction kvs generalizing kvs' with
  | nil =>
      obtain rfl : kvs' = [] := by simpa [KeyValues.erase?] using h.symm
      simp at hp
  | cons q kvs ih =>
      obtain ⟨k', v'⟩ := q
      rw [KeyValues.erase?] at h
      cases hb : Value.beq? k' k with
      | none => simp [hb] at h
      | some b =>
          cases hrest : KeyValues.erase? kvs k with
          | none => cases b <;> simp [hb, hrest] at h
          | some rest =>
              cases b with
              | true =>
                  obtain rfl : kvs' = rest := by simpa [hb, hrest] using h.symm
                  exact List.mem_cons_of_mem _ (ih hrest hp)
              | false =>
                  obtain rfl : kvs' = (k', v') :: rest := by simpa [hb, hrest] using h.symm
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih hrest hp')

/-- A lookup that found a value found one the map binds, under whichever key it was bound to.

The key is existential because the type of a get's value has nothing to do with which key produced
it: every value a hashmap carries is at the one type its hashmap type gives, so finding the binding
at all is what types the result. -/
public theorem KeyValues.mem_of_lookup? {kvs : KeyValues} {k v : Value}
    (h : KeyValues.lookup? kvs k = some (some v)) : ∃ k', (k', v) ∈ kvs := by
  induction kvs with
  | nil => simp [KeyValues.lookup?] at h
  | cons q kvs ih =>
      obtain ⟨k', v'⟩ := q
      rw [KeyValues.lookup?] at h
      split at h
      · obtain rfl : v' = v := by grind
        exact ⟨k', List.mem_cons_self ..⟩
      · obtain ⟨k'', hk''⟩ := ih h
        exact ⟨k'', List.mem_cons_of_mem _ hk''⟩
      · simp at h

/-- What a name is bound to while an expression runs: the local bindings, innermost first, over the
globals every expression can see.

`bindings` is ordered, and `Env.lookup` reads the first binding of a name, so pushing onto the front
shadows what was there.

`globals` holds *declarations* rather than values, which is what makes globals recursive.  A table
of values would have to contain, for each global function, a closure that had captured the table —
a value that is its own descendant, which no inductive type has.  Resolving a global's name to its
closure is deferred to `Env.lookup` instead, where the table is to hand. -/
public structure Env where
  bindings : Bindings
  globals : Globals

/-- The closure a `lam` reached in `env` evaluates to: the two halves of `env`, kept apart the way
`Value.closure` stores them. -/
@[expose] public def Env.closure (env : Env) (ps : List (String × Ty)) (body : Expression) :
    Value :=
  .closure env.bindings env.globals ps body

/-! The definitions a concrete evaluation computes with are exposed, the way `Program.lookup` and
its neighbours are: running `Eval` on an environment built out of them leaves goals like
`env.lookup "x" = some (.int 1)`, which are `rfl` only if the module the evaluation is written in
can see through every step of the way that environment was built. -/

/-- The environment a global's body runs in: no local bindings, and the same globals, so a global
can reach its siblings and itself. -/
@[expose] public def Globals.env (gs : Globals) : Env := ⟨[], gs⟩

@[simp] public theorem Globals.bindings_env (gs : Globals) : (Globals.env gs).bindings = [] := by
  simp [Globals.env]

@[simp] public theorem Globals.globals_env (gs : Globals) : (Globals.env gs).globals = gs := by
  simp [Globals.env]

/-- The value a global's name denotes: its body as a closure over the globals and nothing else.

Building this at each mention rather than once up front is what sidesteps the cyclic value a
recursive global would otherwise need. -/
@[expose] public def Globals.value (gs : Globals) (d : FuncDecl) : Value :=
  (Globals.env gs).closure d.parameters d.body

/-- The value `x` is bound to, or `none` when it is unbound.

The local bindings are searched first, so a parameter shadows a global of the same name — the same
way round as `FuncDecl.check`, which puts the parameters in front of `Globals.types`.  Keeping those
two orders together is what makes `Eval.hasType`'s variable case go through. -/
@[expose] public def Env.lookup (env : Env) (x : String) : Option Value :=
  match env.bindings.lookup x with
  | some v => some v
  | none => (env.globals.lookup x).map (Globals.value env.globals)

/-- The environment binding nothing and declaring nothing. -/
public instance : EmptyCollection Env := ⟨⟨[], []⟩⟩

@[simp] public theorem Env.bindings_empty : (∅ : Env).bindings = [] := by
  simp [EmptyCollection.emptyCollection]

@[simp] public theorem Env.globals_empty : (∅ : Env).globals = [] := by
  simp [EmptyCollection.emptyCollection]

/-- A name the bindings supply resolves to the value they give it, globals unconsulted. -/
public theorem Env.lookup_of_bindings {env : Env} {x : String} {v : Value}
    (h : env.bindings.lookup x = some v) : env.lookup x = some v := by
  simp [Env.lookup, h]

/-- A name the bindings do not supply falls through to the globals. -/
public theorem Env.lookup_of_globals {env : Env} {x : String}
    (h : env.bindings.lookup x = none) :
    env.lookup x = (env.globals.lookup x).map (Globals.value env.globals) := by
  simp [Env.lookup, h]

/-! ### The walk, one binding at a time

`Env.lookup` reads the bindings and then the globals, and a proof about a body spends almost nothing
else: every `varRef` in it is one of these.  Unfolding `Env.lookup` into `List.lookup` and that into
its `if`s reduces the walk and is what these proofs used to do, at the cost of leaving the whole
environment to `decide` at every step.  The three lemmas below are the same walk as *rewrites* — one
per shape the bindings can have — so a lookup in an environment with a variable in it, which has no
`if` to reduce, takes the same steps as one in an environment written out.

`lgtm_env`, below `FuncDecl.callEnv`, is the set these are gathered in, together with the two that
put `Env.extend` and `FuncDecl.callEnv` into this shape. -/

/-- No bindings left: the globals are what answers, which is where `Globals.value` builds the
closure a global's name denotes. -/
@[lgtm_env] public theorem Env.lookup_nil_bindings {gs : Globals} {x : String} :
    (Env.mk [] gs).lookup x = (gs.lookup x).map (Globals.value gs) := rfl

@[lgtm_env]
public theorem Env.lookup_cons_self {bs : Bindings} {gs : Globals} {x : String} {v : Value} :
    (Env.mk ((x, v) :: bs) gs).lookup x = some v := by
  simp [Env.lookup]

/-- And a binding of another name is stepped over, which is the one step with a side condition: two
string literals are `decide`d, and a name that is not a literal is where a caller has to say. -/
@[lgtm_env]
public theorem Env.lookup_cons_of_ne {bs : Bindings} {gs : Globals} {x y : String} {v : Value}
    (h : ¬y = x) : (Env.mk ((x, v) :: bs) gs).lookup y = (Env.mk bs gs).lookup y := by
  simp [Env.lookup, List.lookup_cons, show (y == x) = false by simpa using h]

/-- Rebuilding an environment out of its own halves, which is what the step above leaves behind when
the bindings it walks into are a hypothesis's rather than a literal list. -/
@[lgtm_env]
public theorem Env.mk_bindings_globals {env : Env} : Env.mk env.bindings env.globals = env := rfl

/-- `Env.Describes env gs binds free`: everything a lemma about a body needs to know about the
environment that body runs in.  The globals it can reach, the names it reads and what they are bound
to, and the names it must resolve *through* the globals rather than through a binding.

Three facts rather than a claim about the environment itself, because an environment a progress proof
builds is never in hand as a value: a lemma stated under every environment with these properties
applies at whatever the `let`s above it turn out to have built, which is what lets the facts about a
body be had before the body is reached.  That is why these are stated at `env.bindings` rather than
at `Env.lookup` — a name a global of that name would also answer for is not the same name read, and
`free` is the clause that settles the difference: `Env.lookup` reads the bindings first, so a global
is the value of its name only where nothing local has that name.

Both lists are literal at every call, so a caller builds one of these with `constructor` and one
environment-lookup discharge apiece rather than one hypothesis apiece. -/
public structure Env.Describes (env : Env) (gs : Globals) (binds : Bindings)
    (free : List String) : Prop where
  globals : env.globals = gs
  bound : ∀ p ∈ binds, env.bindings.lookup p.1 = some p.2
  unshadowed : ∀ x ∈ free, env.bindings.lookup x = none

/-- One of the named bindings read out, which is the form `Eval.EVarRef` and `Eval.Yields.varRef`
ask for: the membership is `by simp` wherever `binds` is written out. -/
public theorem Env.Describes.lookup {env : Env} {gs : Globals} {binds : Bindings}
    {free : List String} (h : Env.Describes env gs binds free) {x : String} {v : Value}
    (hp : (x, v) ∈ binds) : env.lookup x = some v :=
  Env.lookup_of_bindings (h.bound (x, v) hp)

/-- The `Ty` a value's representation agrees with.

A list value is homogeneous: every element has the list's single element type.

An option value holds nothing or one value of the type the option type gives, so an empty one has
every option type for the reason an empty list has every list type.

A closure has a function type when its body checks against the result type under its parameters and
*some* context its captured environment agrees with.  That agreement is `Env.HasType`, but it cannot
be named here — `Env.HasType` is a definition, and it is defined in terms of `Value.HasType` — and it
cannot even be written out as it stands, because the kernel refuses a recursive occurrence under an
`∃`.  So the three halves of it are separated: the captured bindings and the context cover the same
names, and every value bound has the type promised for it.  `Value.hasType_closure_iff` puts them
back together and is the form to use.

Only the *local* bindings descend into `HasType` like that.  The globals the closure carries are
held to `Globals.WellTyped`, a condition on their syntax, precisely so that they do not: a global's
value is a closure over the globals, so typing one value-wise would ask for the same judgement
again, and this relation would have no least fixed point.

A struct value has a struct type when the name it carries is declared and its fields are that
declaration's fields at the declaration's types.  Being nominal, `Ty.struct` says only the name, so
`td.ss` is what makes this a judgement about anything at all — and unlike the context a closure's
type leaves existential, it is fixed: type declarations are a property of the whole program, so one
bundle runs through the entire relation as a parameter.

`td.ss` is where the value and the declaration are compared field by field, always by `lookup` and
never by position, so that an update — which rebinds fields without reordering them — and a
`structNew` — which may write them in any order — are typed by the same clauses. -/
public inductive Value.HasType (td : TypeDecls) : Value → Ty → Prop where
| bool (b : Bool) : HasType td (.bool b) .bool
| int (i : Int) : HasType td (.int i) .int
| string (s : String) : HasType td (.string s) .string
| list {vs : List Value} {t : Ty} :
    (∀ v ∈ vs, HasType td v t) → HasType td (.list vs) (.list t)
/-- An array is homogeneous, as a list is: every element it holds is of the element type. -/
| array {vs : Array Value} {t : Ty} :
    (∀ v ∈ vs.toList, HasType td v t) → HasType td (.array vs) (.array t)
/-- A hashmap is homogeneous twice over: every key it binds is of the key type and every value it
binds is of the value type.

Two clauses rather than one over the pair, because they are two unrelated conditions: nothing here
relates a key to the value beside it, and the one hashmap type gives both halves separately.  An
empty hashmap therefore has every hashmap type, the way an empty list has every list type and for
the same reason — there is nothing in it for either type to be required of. -/
| hashmap {kvs : List (Value × Value)} {kt vt : Ty} :
    (∀ p ∈ kvs, HasType td p.1 kt) → (∀ p ∈ kvs, HasType td p.2 vt) →
    HasType td (.hashmap kvs) (.hashmap kt vt)
/-- A tuple carries one value per type its tuple type lists, each of the type in that position.

Where the `list` case holds every element to one type, this holds the values to the types
positionally and pins the length down as well — which is the `ind` case's clauses without a
declaration to find them in, since a tuple type carries the types itself. -/
| tuple {vs : List Value} {ts : List Ty} :
    vs.length = ts.length → (∀ p ∈ vs.zip ts, HasType td p.1 p.2) →
    HasType td (.tuple vs) (.tuple ts)
/-- An empty option has every option type, the way an empty list has every list type: there is no
value in it for a type to be required of.  Which one it has in a given place is what the annotation
on `Expression.optionNone` settles. -/
| optionNone {t : Ty} : HasType td (.option none) (.option t)
/-- And one that holds a value has the option type of that value's type. -/
| optionSome {v : Value} {t : Ty} : HasType td v t → HasType td (.option (some v)) (.option t)
/-- A success has every except type whose payload half is the type of the value it carries: the
error half is unconstrained, because there is no error in it for a type to be required of.  Which
one it has in a given place is what the annotation on `Expression.exceptOk` settles.

The option case split in two, with half of each one left over: an empty option constrains neither
half of an `option t` because it holds nothing, where a success constrains exactly the half it
carries a value at. -/
| exceptOk {v : Value} {e t : Ty} : HasType td v t → HasType td (.except (.ok v)) (.except e t)
/-- And a failure the other way round: the error half is the type of the value it carries and the
payload half is what `Expression.exceptError`'s annotation settles. -/
| exceptError {v : Value} {e t : Ty} :
    HasType td v e → HasType td (.except (.error v)) (.except e t)
| closure {cbindings : Bindings} {cglobals : Globals} {ps : Context}
    {body : Expression} {cctx : Context} {r : Ty} :
    Globals.WellTyped td cglobals →
    (∀ x, (cctx.lookup x).isSome → (cbindings.lookup x).isSome) →
    (∀ x, (cbindings.lookup x).isSome → (cctx.lookup x).isSome) →
    (∀ x t v, cctx.lookup x = some t → cbindings.lookup x = some v → HasType td v t) →
    body.infer td (ps ++ cctx ++ Globals.types cglobals) = some r →
    HasType td (.closure cbindings cglobals ps body) (.fn (ps.map Prod.snd) r)
/-- The name is declared, the value is bound at exactly the fields the declaration lists, and each
one holds a value of the type declared for it.

The names have to match for the same reason a closure's domains do: a field the declaration has not
heard of would make `structGet` on it ill typed while the value carried something anyway, and a
declared field the value lacks would make `structGet` well typed with nothing to hand back.

A permutation of the declaration's names rather than agreement about which names a `lookup`
answers for, which is the weaker statement it used to be and the reason `Progress` was false.
`List.lookup` stops at the first binding, so agreement about what it answers says nothing about a
*second* binding of a declared field: it may hold anything, a hashmap or a closure among them, and
then `Value.beq?` has no answer for two such values — a well-typed pair a comparison gives up on,
which is `Stuck.equalsIncomparable` at an expression that checks.  Counting the names rules that
out, since a repeated name makes the value's list one longer than the declaration's.

It costs nothing to establish.  `Expression.fieldsComplete` already asks for this very permutation
of a `structNew` — a field given twice is one of the three things it turns down — and
`FieldValues.update` rebinds in place (`FieldValues.map_fst_update`), so neither way of building a
struct value can produce a repeat.  `List.lookup_isSome_of_perm_keys` recovers the old clause where
a proof wants it. -/
| struct {name : String} {sd : StructDecl} {fvs : FieldValues} :
    td.ss.lookup name = some sd →
    (fvs.map Prod.fst).Perm (sd.fields.map Prod.fst) →
    (∀ f t v, sd.fields.lookup f = some t → fvs.lookup f = some v → HasType td v t) →
    HasType td (.struct name fvs) (.struct name)
/-- The type's name is declared, that declaration has the constructor the value was built by, and
the value carries one value per data type that constructor takes, each of the type it takes there.

Positional where the struct case is by name, because that is how the two kinds of declaration list
what they hold: the length and the zip are what "one per data type, in order" comes to.

Recursion needs nothing extra.  A constructor may take the very type it belongs to, so this rule may
ask for a value of `.ind name` again — of a value the one in hand carries, which is smaller, so the
relation is as well founded here as it is for `list`. -/
| ind {name : String} {d : InductiveDecl} {c : CtorName} {ts : List Ty} {vs : List Value} :
    td.is.lookup name = some d →
    d.constructors.lookup c = some ts →
    vs.length = ts.length →
    (∀ p ∈ vs.zip ts, HasType td p.1 p.2) →
    HasType td (.ind name c vs) (.ind name)

/-- `env`'s globals all check, and its bindings are exactly the names `ctx` promises, at the types
`ctx` gives them.

This is the environment-level counterpart of `Value.HasType`: it is what makes a `varRef` safe to
evaluate, and it is the only thing `Eval.hasType` needs to know about an environment.

The domains have to match in *both* directions now that globals exist.  A binding the context has
not heard of would be read by `Env.lookup` in preference to a global of the same name, while
`Expression.infer` would have gone to the global for its type — so without the second clause a
stray binding could hand a `varRef` a value of the wrong type.

It is exposed, like `Globals.WellTyped`, because proofs elsewhere build one of these and take one
apart as the conjunction it is. -/
@[expose] public def Env.HasType (td : TypeDecls) (env : Env) (ctx : Context) : Prop :=
  Globals.WellTyped td env.globals
    ∧ (∀ x, (env.bindings.lookup x).isSome → (ctx.lookup x).isSome)
    ∧ (∀ x t, ctx.lookup x = some t → ∃ v, env.bindings.lookup x = some v ∧ v.HasType td t)

/-- What it takes for a closure to have a type, in terms of `Env.HasType`.

The context is existential: a closure's type says nothing about which names it captured, only that
whatever it captured was enough to type its body.

The two halves the closure stores are put back together here as the `Env` they came from, which is
what lets `Eval.hasType` hand `Env.HasType` straight to the induction hypothesis for the body. -/
@[simp] public theorem Value.hasType_closure_iff {td : TypeDecls} {cbindings : Bindings}
    {cglobals : Globals} {ps : Context} {body : Expression} {t : Ty} :
    Value.HasType td (.closure cbindings cglobals ps body) t ↔
      ∃ cctx r, Env.HasType td ⟨cbindings, cglobals⟩ cctx
        ∧ body.infer td (ps ++ cctx ++ Globals.types cglobals) = some r
        ∧ t = .fn (ps.map Prod.snd) r := by
  constructor
  · intro h
    cases h with
    | closure hgs hbinds hdom htypes hbody =>
        refine ⟨_, _, ⟨hgs, hdom, fun x t hx => ?_⟩, hbody, rfl⟩
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hbinds x (by simp [hx]))
        exact ⟨v, hv, htypes x t v hx hv⟩
  · rintro ⟨cctx, r, ⟨hgs, hdom, hval⟩, hbody, rfl⟩
    refine .closure hgs (fun x hx => ?_) hdom (fun x t v hx hv => ?_) hbody
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨v, hv, -⟩ := hval x t ht
      simp [hv]
    · obtain ⟨v', hv', hty⟩ := hval x t hx
      grind

/-- What it takes for an empty option to have a type: the type is an option type, and that is the
whole of it.

The element type is existential and stays that way — nothing in the value constrains it — which is
exactly why `Expression.optionNone` carries an annotation. -/
@[simp] public theorem Value.hasType_option_none_iff {td : TypeDecls} {t : Ty} :
    Value.HasType td (.option none) t ↔ ∃ t', t = .option t' := by
  constructor
  · intro h
    cases h with
    | optionNone => exact ⟨_, rfl⟩
  · rintro ⟨t', rfl⟩
    exact .optionNone

/-- And what it takes for an option holding a value: the type it holds is the value's. -/
@[simp] public theorem Value.hasType_option_some_iff {td : TypeDecls} {v : Value} {t : Ty} :
    Value.HasType td (.option (some v)) t ↔
      ∃ t', Value.HasType td v t' ∧ t = .option t' := by
  constructor
  · intro h
    cases h with
    | optionSome hv => exact ⟨_, hv, rfl⟩
  · rintro ⟨t', hv, rfl⟩
    exact .optionSome hv

/-- What it takes for a success to have a type: the type is an except type whose payload half is the
type of the value it carries, and the error half is anything at all.

Two existentials where `Value.hasType_option_some_iff` has one, and only one of them is pinned by
the value: the error half is what `Expression.exceptOk` carries an annotation for. -/
@[simp] public theorem Value.hasType_except_ok_iff {td : TypeDecls} {v : Value} {t : Ty} :
    Value.HasType td (.except (.ok v)) t ↔
      ∃ e t', Value.HasType td v t' ∧ t = .except e t' := by
  constructor
  · intro h
    cases h with
    | exceptOk hv => exact ⟨_, _, hv, rfl⟩
  · rintro ⟨e, t', hv, rfl⟩
    exact .exceptOk hv

/-- And what it takes for a failure: the same read at the other half. -/
@[simp] public theorem Value.hasType_except_error_iff {td : TypeDecls} {v : Value} {t : Ty} :
    Value.HasType td (.except (.error v)) t ↔
      ∃ e' t', Value.HasType td v e' ∧ t = .except e' t' := by
  constructor
  · intro h
    cases h with
    | exceptError hv => exact ⟨_, _, hv, rfl⟩
  · rintro ⟨e', t', hv, rfl⟩
    exact .exceptError hv

/-- The elements a mapping over a list produces are all of the type its function returns: every
element of the result is what the call for the element in that position produced.

One clause where `KeyValues.hasType_map` has two, and it mentions nothing of the list it was given:
a list is homogeneous once where a hashmap is twice over, and nothing of the original elements'
type survives into the result — a mapping replaces it, where a mapping over a hashmap carries the
key type through.

What takes the place of the keys agreeing is the lengths agreeing, which is what makes every element
of the result one of the pairs the premise speaks for. -/
public theorem Value.hasType_listMap {td : TypeDecls} {vs vs' : List Value} {t : Ty}
    (hlen : vs.length = vs'.length) (hvs : ∀ p ∈ vs.zip vs', Value.HasType td p.2 t) :
    ∀ v ∈ vs', Value.HasType td v t := by
  induction vs generalizing vs' with
  | nil =>
      obtain rfl : vs' = [] := by simpa using hlen.symm
      simp
  | cons w vs ih =>
      cases vs' with
      | nil => simp
      | cons w' vs' =>
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hvs (w, v) (by simp)
          · exact ih (by simpa using hlen) (fun p hp => hvs p (by simp [hp])) v hv'

/-- The elements a flat mapping over a list produces are all of the element type of the lists its
function returns: every element of the result came out of one of those lists.

`Value.hasType_listMap` one layer in, and the one place in the development where a list of lists is
what a premise speaks for.  A mapping's calls each produced an element, so the pairs are an element
beside an element; here each produced a *list*, so a pair is an element beside the list it became and
the premise has to reach into that list to say anything about what ends up in the result.

The lengths still agree — one list produced per element — but that says nothing about how long the
result is, which is the whole of what flattening costs: a mapping's result is as long as its
operand, where this one's length is the lengths of the calls' lists added up and no premise here
mentions it. -/
public theorem Value.hasType_listFlatMap {td : TypeDecls} {vs : List Value}
    {vss : List (List Value)} {t : Ty} (hlen : vs.length = vss.length)
    (hvs : ∀ p ∈ vs.zip vss, ∀ v ∈ p.2, Value.HasType td v t) :
    ∀ v ∈ vss.flatten, Value.HasType td v t := by
  induction vs generalizing vss with
  | nil =>
      obtain rfl : vss = [] := by simpa using hlen.symm
      simp
  | cons w vs ih =>
      cases vss with
      | nil => simp
      | cons ws vss =>
          intro v hv
          rw [List.flatten_cons] at hv
          rcases List.mem_append.mp hv with hv' | hv'
          · exact hvs (w, ws) (by simp) v hv'
          · exact ih (by simpa using hlen) (fun p hp => hvs p (by simp [hp])) v hv'

/-- The elements a sort produces are of the type the elements it was given were: every element of
the result is one of the list's own, carried over into another order.

Shorter than `Value.hasType_listMap` and for the reason the two forms' typing rules differ: a
mapping's elements are what its calls produced, so the function's result type is what types them,
while a sort's are the ones it was handed.  The keys the calls produced are what the order was
decided by and are of no type this says anything about — they come in paired with the elements and
are dropped on the way out. -/
public theorem Value.hasType_sortByKey {td : TypeDecls} {vs ks : List Value} {t : Ty}
    (hvs : ∀ v ∈ vs, Value.HasType td v t) :
    ∀ v ∈ (Value.sortByKey (vs.zip ks)).map Prod.fst, Value.HasType td v t := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  exact hvs p.1 (List.of_mem_zip (Value.mem_sortByKey.mp hp)).1

/-- The same of a sort by a comparison, and shorter still: there are no keys paired with the elements
to be dropped on the way out, so every element of the result is already one of the list's own. -/
public theorem Value.hasType_sortWith {td : TypeDecls} {cmp : Value → Value → Bool}
    {vs : List Value} {t : Ty} (hvs : ∀ v ∈ vs, Value.HasType td v t) :
    ∀ v ∈ Value.sortWith cmp vs, Value.HasType td v t :=
  fun v hv => hvs v (Value.mem_sortWith.mp hv)

/-- What it takes for a hashmap value to have a type: the type is a hashmap type, and the two halves
of it are what the keys and the values are held to.

Both are existential, and both stay that way for an empty map — nothing in the value constrains
either — which is exactly why `Expression.hashmapEmpty` carries two annotations where
`Expression.optionNone` carries one. -/
@[simp] public theorem Value.hasType_hashmap_iff {td : TypeDecls} {kvs : List (Value × Value)}
    {t : Ty} :
    Value.HasType td (.hashmap kvs) t ↔
      ∃ kt vt, (∀ p ∈ kvs, Value.HasType td p.1 kt) ∧ (∀ p ∈ kvs, Value.HasType td p.2 vt)
        ∧ t = .hashmap kt vt := by
  constructor
  · intro h
    cases h with
    | hashmap hkeys hvals => exact ⟨_, _, hkeys, hvals, rfl⟩
  · rintro ⟨kt, vt, hkeys, hvals, rfl⟩
    exact .hashmap hkeys hvals

/-- The bindings a mapping produces are typed by the map it was given and by the values its function
returned: every key is one that map bound, and every value is what the function returned for the
binding in that position.

The two clauses `Value.HasType`'s hashmap case takes, rather than the judgement itself, because that
is the shape a proof builds one from.  They are two unrelated conditions here as they are there: the
keys are the map's own — which is what `kvs.map Prod.fst = kvs'.map Prod.fst` says, and it is the
whole of what carries the map's key type to the new map — while the values are the function's
results, and nothing relates a key to the value beside it.

The values are reached through the zip, so the binding at a position and the value produced for it
are a pair the premise already speaks for: the keys agreeing says the two lists are as long as each
other, which is what makes every binding of the result one such pair. -/
public theorem KeyValues.hasType_map {td : TypeDecls} {kvs kvs' : KeyValues} {kt vt : Ty}
    (hkeys : kvs.map Prod.fst = kvs'.map Prod.fst) (hk : ∀ p ∈ kvs, Value.HasType td p.1 kt)
    (hv : ∀ p ∈ kvs.zip kvs', Value.HasType td p.2.2 vt) :
    (∀ p ∈ kvs', Value.HasType td p.1 kt) ∧ ∀ p ∈ kvs', Value.HasType td p.2 vt := by
  induction kvs generalizing kvs' with
  | nil =>
      obtain rfl : kvs' = [] := by simpa using hkeys.symm
      simp
  | cons q kvs ih =>
      cases kvs' with
      | nil => simp
      | cons q' kvs' =>
          simp only [List.map_cons, List.cons.injEq] at hkeys
          obtain ⟨hkey, hkeys'⟩ := hkeys
          obtain ⟨ihk, ihv⟩ := ih hkeys' (fun p hp => hk p (List.mem_cons_of_mem _ hp))
            fun p hp => hv p (by simp [hp])
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact hkey ▸ hk q (List.mem_cons_self ..)
            · exact ihk p hp'
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact hv (q, p) (by simp)
            · exact ihv p hp'

/-- What it takes for a tuple value to have a type: the type is a tuple type of as many types as the
value has values, each of which the value in that position has.

Nothing is existential — a tuple type carries its types, so a tuple value has at most one type, and
there is no declaration to resolve the way the `struct` and `ind` cases have one. -/
@[simp] public theorem Value.hasType_tuple_iff {td : TypeDecls} {vs : List Value} {t : Ty} :
    Value.HasType td (.tuple vs) t ↔
      ∃ ts, vs.length = ts.length ∧ (∀ p ∈ vs.zip ts, Value.HasType td p.1 p.2)
        ∧ t = .tuple ts := by
  constructor
  · intro h
    cases h with
    | tuple hlen htys => exact ⟨_, hlen, htys, rfl⟩
  · rintro ⟨ts, hlen, htys, rfl⟩
    exact .tuple hlen htys

/-- What it takes for a struct value to have a type, as one existential over the declaration its name
resolves to.

The name is not existential the way a closure's context is: it appears in the value and in the type
alike, so a struct value has at most one type, and it is the declaration — the only thing a
`Ty.struct` does not carry — that has to be found. -/
@[simp] public theorem Value.hasType_struct_iff {td : TypeDecls} {name : String} {fvs : FieldValues}
    {t : Ty} :
    Value.HasType td (.struct name fvs) t ↔
      ∃ sd, td.ss.lookup name = some sd
        ∧ (fvs.map Prod.fst).Perm (sd.fields.map Prod.fst)
        ∧ (∀ f t' v, sd.fields.lookup f = some t' → fvs.lookup f = some v → Value.HasType td v t')
        ∧ t = .struct name := by
  constructor
  · intro h
    cases h with
    | struct hsd hnames htys => exact ⟨_, hsd, hnames, htys, rfl⟩
  · rintro ⟨sd, hsd, hnames, htys, rfl⟩
    exact .struct hsd hnames htys

/-- What it takes for a value of an inductive type to have a type, as one existential over the
declaration its type's name resolves to and the data types its constructor takes.

Neither the type's name nor the constructor's is existential: both appear in the value, and the
type's appears in the type as well.  What has to be found is what a `Ty.ind` does not carry — the
declaration, and through it the types the constructor's data is held to. -/
@[simp] public theorem Value.hasType_ind_iff {td : TypeDecls} {name : String} {c : CtorName}
    {vs : List Value} {t : Ty} :
    Value.HasType td (.ind name c vs) t ↔
      ∃ d ts, td.is.lookup name = some d ∧ d.constructors.lookup c = some ts
        ∧ vs.length = ts.length ∧ (∀ p ∈ vs.zip ts, Value.HasType td p.1 p.2)
        ∧ t = .ind name := by
  constructor
  · intro h
    cases h with
    | ind hd hc hlen htys => exact ⟨_, _, hd, hc, hlen, htys, rfl⟩
  · rintro ⟨d, ts, hd, hc, hlen, htys, rfl⟩
    exact .ind hd hc hlen htys

/-! ### What a value of a base type is

The inversions above are indexed on the value's constructor and answer what its type must be.  These
three go the other way — the type is given and the value's shape is the unknown — which is the
direction a reader of a well-typed value needs: a declaration says a field is an `int`, and what
follows is that whatever is bound there is an `.int`.  Nothing is existential beyond the payload,
since a base type is carried by exactly one constructor. -/

/-- A value of type `.int` is an `.int`. -/
@[simp] public theorem Value.hasType_int_iff {td : TypeDecls} {v : Value} :
    Value.HasType td v .int ↔ ∃ i : Int, v = .int i := by
  constructor
  · intro h
    cases h with
    | int i => exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact .int i

/-- A value of type `.string` is a `.string`. -/
@[simp] public theorem Value.hasType_string_iff {td : TypeDecls} {v : Value} :
    Value.HasType td v .string ↔ ∃ s : String, v = .string s := by
  constructor
  · intro h
    cases h with
    | string s => exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact .string s

/-- A value of type `.bool` is a `.bool`. -/
@[simp] public theorem Value.hasType_bool_iff {td : TypeDecls} {v : Value} :
    Value.HasType td v .bool ↔ ∃ b : Bool, v = .bool b := by
  constructor
  · intro h
    cases h with
    | bool b => exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact .bool b

/-- And a value of a hashmap type is a `.hashmap`.

The same direction as the three above — the type is given and the value's shape is the unknown — for
the one compound type whose bindings a reader of the value need not be told anything about: what a
proof building an `Eval.EHashmapGet` needs of the map is the `KeyValues` the rule matches on, and
the types its keys and values stand at are `Value.hasType_hashmap_iff`'s business rather than this
read's.  An `∃` rather than an `iff` for that reason: the converse would have to produce those
types, which is the clause this deliberately drops. -/
public theorem Value.eq_hashmap_of_hasType {td : TypeDecls} {v : Value} {kt vt : Ty}
    (hv : v.HasType td (.hashmap kt vt)) : ∃ kvs, v = .hashmap kvs := by
  cases hv with
  | hashmap _ _ => exact ⟨_, rfl⟩

/-! ### Reading a struct value's fields

What `Eval`'s `EStructGet` and `hashmapGet` read off a value, with the shapes neither of them can
reach answered `none`, and what typing then gives about the result.  Both are language-level
notions: the declaration appears in the lemmas, never in the definitions.  `Value.fieldOf` is where
the two meet — the struct read given its declaration and its typing up front, and so total. -/

/-- The value `f` is bound to in a struct value, or `none` where `v` is not a struct that carries
`f`.

The value's own fields, as `Eval`'s `EStructGet` reads them: a field is found by name in what the
value carries, and no declaration is consulted. -/
@[expose] public def Value.field? : Value → FieldName → Option Value
  | .struct _ fvs, f => fvs.lookup f
  | _, _ => none

/-- The value a hashmap-valued field of `v` binds `k` to, where it binds one.

`KeyValues.lookup?`'s two options collapsed into one: a field that is not a hashmap, a key no answer
could be given about, and a key the map does not bind are all `none` here, because nothing stated
over this distinguishes them. -/
@[expose] public def Value.lookupField? (v : Value) (f : FieldName) (k : Value) : Option Value :=
  match v.field? f with
  | some (.hashmap kvs) => (KeyValues.lookup? kvs k).join
  | _ => none

/-- A declared field of a well-typed struct value is there, at the type declared for it.

This is what makes typing worth having to a reader of a value: `Value.field?` is partial because a
value carries whatever it was built with, and the two halves of `Value.HasType`'s struct case remove
both ways it can fail — the domains agreeing says a declared field is bound at all, and the typing
clause says what is bound there is of the declared type.  The declaration is a hypothesis rather
than existential so that a caller who already has `td.ss.lookup name = some sd` to hand — which is
how a field name is known to be declared in the first place — spends it here. -/
public theorem Value.hasType_field {td : TypeDecls} {v : Value} {name : String} {sd : StructDecl}
    {f : FieldName} {t : Ty} (hv : v.HasType td (.struct name))
    (hsd : td.ss.lookup name = some sd) (hf : sd.fields.lookup f = some t) :
    ∃ w, v.field? f = some w ∧ w.HasType td t := by
  cases hv with
  | @struct _ sd' fvs hsd' hnames htys =>
      obtain rfl : sd' = sd := by grind
      have hdomf : (fvs.lookup f).isSome := by
        rw [List.lookup_isSome_of_perm_keys hnames f, hf]; rfl
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hdomf
      exact ⟨w, by simpa [Value.field?] using hw, htys f t w hf hw⟩

/-- Every value a hashmap-valued field binds is of that map's value type.

`Value.lookupField?` is three failures deep, and typing closes all three: the field is declared, so
it is there; its declared type is a hashmap type, so what is there is a `.hashmap`; and a hashmap's
values are homogeneous, so the binding the lookup found — whichever key it was found under — is at
the value type.  The key's type never comes into it, which is why it is not mentioned in the
conclusion. -/
public theorem Value.hasType_lookupField {td : TypeDecls} {v : Value} {name : String}
    {sd : StructDecl} {f : FieldName} {kt vt : Ty} {k w : Value}
    (hv : v.HasType td (.struct name)) (hsd : td.ss.lookup name = some sd)
    (hf : sd.fields.lookup f = some (.hashmap kt vt)) (h : v.lookupField? f k = some w) :
    w.HasType td vt := by
  obtain ⟨m, hm, hmty⟩ := Value.hasType_field hv hsd hf
  rw [Value.lookupField?, hm] at h
  cases hmty with
  | @hashmap kvs _ _ hkeys hvals =>
      have hj : KeyValues.lookup? kvs k = some (some w) := by
        cases hl : KeyValues.lookup? kvs k with
        | none => simp [hl] at h
        | some o => cases o <;> simp_all
      obtain ⟨k', hk'⟩ := KeyValues.mem_of_lookup? hj
      exact hvals (k', w) hk'

/-- The value `f` is bound to in a well-typed struct value, with no `Option` for the caller to case
on.

Total where `Value.field?` is partial, because `Value.hasType_field` says a declared field of a
well-typed struct value is bound: this is that `isSome` spent on an `Option.get`.  The `:= by rfl` on
`hf` is what makes the read checked — at a use site `sd` is a `StructDecl` constant, so the side
condition really is `rfl`, a field name nothing declares is an elaboration error rather than a silent
`none`, and the field's type `t` is read off the declaration rather than written out.

A hashmap read stays `Option`-valued (`Value.lookupField?`): an unbound key is a legitimate `none`,
and nothing here proves `Value.beq?` total even on `Ty.comparable` key types — `Progress.lean`
enumerates `hashmapGetIncomparable` in `Stuck` rather than ruling it out. -/
@[expose] public def Value.fieldOf {td : TypeDecls} {name : String} {sd : StructDecl} {t : Ty}
    (v : Value) (hv : v.HasType td (.struct name)) (hsd : td.ss.lookup name = some sd)
    (f : FieldName) (hf : sd.fields.lookup f = some t := by rfl) : Value :=
  (v.field? f).get <| by
    obtain ⟨w, hw, -⟩ := Value.hasType_field hv hsd hf
    rw [hw]
    rfl

/-- `Value.fieldOf` answers what `Value.field?` answers, which is what makes the two forms
interchangeable: every statement phrased over `field?` — `refMatchesKey`, `rootMatchesKey`,
`CommentManager.rootTimestamp?` — reads as one about the total form by rewriting with this. -/
public theorem Value.field?_fieldOf {td : TypeDecls} {v : Value} {name : String} {sd : StructDecl}
    {t : Ty} (hv : v.HasType td (.struct name)) (hsd : td.ss.lookup name = some sd)
    (f : FieldName) (hf : sd.fields.lookup f = some t := by rfl) :
    v.field? f = some (v.fieldOf hv hsd f hf) :=
  (Option.some_get _).symm

/-- A field read at its declared type, which is what lets reads chain: this is the `hv` the next read
takes, so `(c.fieldOf hc hd.comment "ref").fieldOf (hasType_fieldOf hc hd.comment "ref") hcr "id"`
reads a field of a field with no intervening `obtain`.  `Value.hasType_field` over the total form. -/
public theorem Value.hasType_fieldOf {td : TypeDecls} {v : Value} {name : String} {sd : StructDecl}
    {t : Ty} (hv : v.HasType td (.struct name)) (hsd : td.ss.lookup name = some sd)
    (f : FieldName) (hf : sd.fields.lookup f = some t := by rfl) :
    (v.fieldOf hv hsd f hf).HasType td t := by
  obtain ⟨w, hw, hty⟩ := Value.hasType_field hv hsd hf
  obtain rfl : w = v.fieldOf hv hsd f hf :=
    Option.some.inj (hw.symm.trans (Value.field?_fieldOf hv hsd f hf))
  exact hty

/-- The values a list of expressions evaluated to have the types inference gave those expressions,
one for one and in order.

This is the positional counterpart of `Expression.lookup_of_inferFields`: a struct's fields are
matched up by name, where a constructor's data is matched up by position, so what a constructor
application needs about its arguments is stated over the zip.  It is a fact about `inferList` and an
assumption about the values, so it says nothing about *how* they were arrived at — `Eval.hasType`
supplies the assumption from its induction hypothesis. -/
public theorem Value.hasType_zip_of_inferList {td : TypeDecls} {ctx : Context}
    {es : List Expression} {vs : List Value} {ts : List Ty} (hlen : es.length = vs.length)
    (hts : Expression.inferList td ctx es = some ts)
    (hev : ∀ p ∈ es.zip vs, ∀ t, p.1.infer td ctx = some t → Value.HasType td p.2 t) :
    vs.length = ts.length ∧ ∀ p ∈ vs.zip ts, Value.HasType td p.1 p.2 := by
  induction es generalizing vs ts with
  | nil =>
      obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero hlen.symm
      simp_all
  | cons e es ih =>
      obtain ⟨t, ts', ht, hts', rfl⟩ := Expression.inferList_cons_eq_some.mp hts
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          obtain ⟨hlen', hall⟩ := ih (by simpa using hlen) hts'
            fun p hp t' ht' => hev p (List.mem_cons_of_mem _ hp) t' ht'
          refine ⟨by simpa using hlen', fun p hp => ?_⟩
          rcases List.mem_cons.mp (by simpa using hp) with rfl | hp'
          · exact hev (e, v) (by simp) t ht
          · exact hall p hp'

/-- A struct value whose fields are the declaration's fields, name for name and in order, each with a
value of its declared type, has that declaration's struct type.

This is the positional view of the struct case, and the form to build one with where the orders do
line up — which a value written out as a literal beside the declaration it is of generally does.
Where they do not, the rule itself is the thing to use: it is stated over `lookup` throughout, so a
`structNew` that named the fields in another order, like an update that rebinds some of them, is
covered by the same clauses. -/
public theorem Value.hasType_struct_of_fields {td : TypeDecls} {name : String} {sd : StructDecl}
    {fvs : FieldValues} (hsd : td.ss.lookup name = some sd)
    (hnames : fvs.map Prod.fst = sd.fields.map Prod.fst)
    (hall : ∀ p ∈ fvs.zip sd.fields, Value.HasType td p.1.2 p.2.2) :
    Value.HasType td (.struct name fvs) (.struct name) :=
  .struct hsd (hnames ▸ List.Perm.refl _)
    fun _ _ _ hft hfv => hall _ (List.mem_zip_of_lookup hnames hfv hft)

/-- Updating preserves the types the fields are held to.

Every field of the result is either the one the struct had or the one the update gave it, so it is
enough that both agree with `fts` field by field — which is exactly what the struct's own
`Value.HasType` gives for the first and what the type checker gives for the second. -/
public theorem FieldValues.hasType_update {td : TypeDecls} {fts : List (FieldName × Ty)}
    {fvs us : FieldValues}
    (hfvs : ∀ f t v, fts.lookup f = some t → fvs.lookup f = some v → Value.HasType td v t)
    (hus : ∀ f t v, fts.lookup f = some t → us.lookup f = some v → Value.HasType td v t)
    {f : FieldName} {t : Ty} {v : Value} (hft : fts.lookup f = some t)
    (hfv : (FieldValues.update fvs us).lookup f = some v) : Value.HasType td v t := by
  rw [FieldValues.lookup_update] at hfv
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hfv
  cases h : us.lookup f with
  | none => simpa [h] using hfvs f t w hft hw
  | some v' => simpa [h] using hus f t v' hft h

/-- A globals table that checks is an environment describing the empty context: it has no local
bindings for the context to disagree with. -/
public theorem Globals.hasType_env {td : TypeDecls} {gs : Globals} (h : Globals.WellTyped td gs) :
    Env.HasType td (Globals.env gs) [] :=
  ⟨by simpa [Globals.env] using h, by simp [Globals.env], by simp⟩

/-- `env` with each name in `ps` bound to the value in `vs` at the same position, in front of what
`env` had, so the new bindings shadow it.  The globals are carried through untouched.

`List.zip` stops at the shorter list, so this only describes a call once the two are known to be the
same length; `ArgsHaveType` is what supplies that. -/
@[expose] public def Env.extend (env : Env) (ps : Context) (vs : List Value) : Env :=
  { env with bindings := (ps.map Prod.fst).zip vs ++ env.bindings }

@[simp] public theorem Env.globals_extend (env : Env) (ps : Context) (vs : List Value) :
    (env.extend ps vs).globals = env.globals := by simp [Env.extend]

/-! An extension read as a run of bindings on the front of the environment, which is the shape
`Env.lookup_cons_self` and `Env.lookup_cons_of_ne` walk.  One parameter apiece and nothing said
about the lengths: the zip stops at the shorter list, so a parameter list that runs out is an
extension by nothing, which is what `Env.extend_nil` covers from either side. -/

@[lgtm_env]
public theorem Env.extend_nil {env : Env} {vs : List Value} : env.extend [] vs = env := by
  simp [Env.extend]

@[lgtm_env]
public theorem Env.extend_nil_args {env : Env} {ps : Context} : env.extend ps [] = env := by
  simp [Env.extend]

@[lgtm_env]
public theorem Env.extend_cons {env : Env} {x : String} {t : Ty} {ps : Context} {v : Value}
    {vs : List Value} :
    env.extend ((x, t) :: ps) (v :: vs) =
      Env.mk ((x, v) :: (env.extend ps vs).bindings) env.globals := by
  simp [Env.extend]

/-- `ArgsHaveType ps args`: `args` are values a function with parameters `ps` can be called with,
one argument per parameter and each of the type its parameter declares.

Walking the two lists together also pins the arity down: a call passing too few or too many
arguments has no such proof. -/
public inductive ArgsHaveType (td : TypeDecls) : Context → List Value → Prop where
| nil : ArgsHaveType td [] []
| cons (x : String) :
    v.HasType td t → ArgsHaveType td ps args → ArgsHaveType td ((x, t) :: ps) (v :: args)

/-- One well-typed binding on the front of the environment and its type on the front of the context
keeps the two in step.

Both domain clauses of `Env.HasType` are settled by the same case split: the new name is in both
lists or in neither. -/
public theorem Env.hasType_cons {td : TypeDecls} {env : Env} {ctx : Context} {x : String}
    {v : Value} {t : Ty} (hv : v.HasType td t) (henv : Env.HasType td env ctx) :
    Env.HasType td ⟨(x, v) :: env.bindings, env.globals⟩ ((x, t) :: ctx) := by
  obtain ⟨hgs, hdom, hval⟩ := henv
  refine ⟨by simpa using hgs, fun y hy => ?_, fun y t' hy => ?_⟩ <;>
    simp only [List.lookup_cons] at hy ⊢ <;>
    split at hy
  · simp_all
  · simpa [show ¬ (y == x) = true by grind] using hdom y hy
  · exact ⟨v, by simp_all, by grind⟩
  · obtain ⟨v', hv', hty⟩ := hval y t' hy
    exact ⟨v', by simpa [show ¬ (y == x) = true by grind] using hv', hty⟩

/-- Binding well-typed arguments to their parameters in front of an environment gives an environment
the extended context describes.

The parameters shadow the captured environment on both sides at once — in the environment because
`Env.extend` puts them first, and in the context because they are appended on the left — which is
what keeps the two in step. -/
public theorem Env.hasType_extend {td : TypeDecls} {ps : Context} {vs : List Value} {env : Env}
    {ctx : Context} (h : ArgsHaveType td ps vs) (henv : Env.HasType td env ctx) :
    Env.HasType td (env.extend ps vs) (ps ++ ctx) := by
  induction h with
  | nil => simpa [Env.extend] using henv
  | cons _ hv _ ih => simpa [Env.extend] using Env.hasType_cons hv ih

/-- Values of a constructor's data types are arguments for parameters of those types under any names
at all, provided there is a name for each of them.

A constructor's data has no names, and a match alternative's names have no types; putting the two
lists together with `zip` is what makes a `Context` out of them, and this is what says the values
still fit. -/
public theorem ArgsHaveType.zip {td : TypeDecls} {xs : List String} {ts : List Ty}
    {vs : List Value} (hxs : xs.length = ts.length) (hvs : vs.length = ts.length)
    (hall : ∀ p ∈ vs.zip ts, Value.HasType td p.1 p.2) : ArgsHaveType td (xs.zip ts) vs := by
  induction xs generalizing ts vs with
  | nil =>
      obtain rfl : ts = [] := List.eq_nil_of_length_eq_zero hxs.symm
      obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero hvs
      exact .nil
  | cons x xs ih =>
      cases ts with
      | nil => simp at hxs
      | cons t ts =>
          cases vs with
          | nil => simp at hvs
          | cons v vs =>
              refine .cons x (hall (v, t) (by simp)) (ih (by simpa using hxs) (by simpa using hvs)
                fun p hp => hall p (by simp [hp]))

/-- Binding a constructor's values to the names a match alternative gives them describes the context
that alternative's expression is checked in.

This is `Env.hasType_extend` read for a match rather than for a call: the names and the types arrive
separately — the names from the alternative, the types from the declaration — so the context is their
zip, and the bindings are the names zipped with the values instead.  The two agree because the names
are as many as the types, which is what the type checker made sure of. -/
public theorem Env.hasType_match {td : TypeDecls} {env : Env} {ctx : Context} {xs : List String}
    {ts : List Ty} {vs : List Value} (hxs : xs.length = ts.length) (hvs : vs.length = ts.length)
    (hall : ∀ p ∈ vs.zip ts, Value.HasType td p.1 p.2) (henv : Env.HasType td env ctx) :
    Env.HasType td ⟨xs.zip vs ++ env.bindings, env.globals⟩ (xs.zip ts ++ ctx) := by
  have h := Env.hasType_extend (ArgsHaveType.zip hxs hvs hall) henv
  rwa [show env.extend (xs.zip ts) vs = ⟨xs.zip vs ++ env.bindings, env.globals⟩ by
    simp [Env.extend, List.map_fst_zip (Nat.le_of_eq hxs)]] at h

/-- The environment a call to `d` evaluates its body in: each parameter name bound to its
argument, over the globals and nothing else.

`Env.lookup` reads the first binding of a name, so a parameter repeated in `d.parameters` takes
the argument of its leftmost occurrence, and a parameter named like a global shadows it. -/
@[expose] public def FuncDecl.callEnv (d : FuncDecl) (gs : Globals) (args : List Value) : Env :=
  (Globals.env gs).extend d.parameters args

/-- `FuncDecl.callEnv` with `Globals.env` already taken apart, which is where the walk of
`Env.lookup_cons_self` and its neighbours starts for a call: the parameters in front of no bindings
at all. -/
@[lgtm_env] public theorem FuncDecl.callEnv_eq {d : FuncDecl} {gs : Globals} {args : List Value} :
    d.callEnv gs args = (Env.mk [] gs).extend d.parameters args := rfl

section
open Lean.Parser.Tactic

/-! `Env.closure` is unfolded rather than rewritten — it is a definition, and what a proof needs of
it is the `Value.closure` it builds — and `List.lookup`'s own two equations are for the places a
proof reads `env.bindings` directly.  Neither is declared here, so both are added to the set rather
than tagged. -/

attribute [lgtm_env] Env.closure List.lookup_cons List.lookup_nil

end

/-- Binding well-typed arguments to a declaration's parameters over its globals gives an environment
the parameter list describes.

`FuncDecl.parameters` is a `Context`, so this is what lets a call use it as one: the types the
body was written against and the types the arguments arrive with are the same list. -/
public theorem Env.hasType_callEnv {td : TypeDecls} {d : FuncDecl} {gs : Globals}
    {args : List Value} (hgs : Globals.WellTyped td gs) (h : ArgsHaveType td d.parameters args) :
    Env.HasType td (d.callEnv gs args) d.parameters := by
  simpa [FuncDecl.callEnv] using Env.hasType_extend h (Globals.hasType_env hgs)

/-! ## The shapes a rule asks of a value

One predicate per `Value` constructor that a rule of `Eval` pattern matches on.  A mismatch rule
negates one of these: `¬v.IsBool` is what leaves a conditional stuck on a condition neither
`EIteTrue` nor `EIteFalse` accepts. -/

/-- `v` is a `bool`: what a conditional asks of its condition, `boolAnd` and `boolOr` of their
operands, `listSortBy` of what its comparison answered, and `listFilter` and `listFindIndex` of what
their predicates answered. -/
@[expose] public def Value.IsBool (v : Value) : Prop := ∃ b, v = .bool b

/-- `v` is an `int`: what `plus`, `minus`, `min` and `max` ask of their operands, and `listIndex` of
its index. -/
@[expose] public def Value.IsInt (v : Value) : Prop := ∃ i, v = .int i

/-- `v` is a `string`: what `stringLength` and `filePathFileName` ask of their operands. -/
@[expose] public def Value.IsString (v : Value) : Prop := ∃ s, v = .string s

/-- `v` is an option: what `optionMatch` asks of its scrutinee. -/
@[expose] public def Value.IsOption (v : Value) : Prop := ∃ o, v = .option o

/-- `v` is an except: what `exceptMatch` asks of its scrutinee. -/
@[expose] public def Value.IsExcept (v : Value) : Prop := ∃ r, v = .except r

/-- `v` is a list: what the list forms ask of their first operand, and `listFlatMap` of what each of
its calls produced. -/
@[expose] public def Value.IsList (v : Value) : Prop := ∃ vs, v = .list vs

/-- `v` is an array: what the array forms ask of their first operand. -/
@[expose] public def Value.IsArray (v : Value) : Prop := ∃ vs, v = .array vs

/-- `v` is a hashmap: what the hashmap forms ask of their first operand. -/
@[expose] public def Value.IsHashmap (v : Value) : Prop := ∃ kvs, v = .hashmap kvs

/-- `v` is a tuple: what `tupleGet` asks of its operand. -/
@[expose] public def Value.IsTuple (v : Value) : Prop := ∃ vs, v = .tuple vs

/-- `v` is a closure: what a call asks of its function, and every form that calls one per element or
per binding asks of its second operand. -/
@[expose] public def Value.IsClosure (v : Value) : Prop :=
  ∃ cbindings cglobals ps body, v = .closure cbindings cglobals ps body

/-- `v` is a struct value: what `structGet` and `structUpdate` ask of their operand. -/
@[expose] public def Value.IsStruct (v : Value) : Prop := ∃ name fvs, v = .struct name fvs

/-- `v` is a value of an inductive type: what `indMatch` asks of its scrutinee. -/
@[expose] public def Value.IsInd (v : Value) : Prop := ∃ name c vs, v = .ind name c vs

/-! ### The shapes as one datum

The eleven predicates above read as one function, so that a fact about *which* shape a value has can be
carried as an equation rather than as a choice of predicate.  `Eval.shape` (Eval.lean) is what that
buys: one theorem answers for every form whose rules all build a value of one shape, where the
predicates would need one lemma per form.

Nothing a constructor carries appears here — a struct's name included, so this says `.struct` of
every struct value whatever it was declared as.  The names are nominal and `Eval`'s mismatch rules
do not ask about them: `Stuck.structGetNotStruct` objects to a value that is not a struct at all. -/

public inductive Value.Shape where
  | bool | int | string | option | except | list | array | hashmap | tuple | closure | struct | ind
  deriving DecidableEq

@[expose] public def Value.shape : Value → Value.Shape
  | .bool _ => .bool
  | .int _ => .int
  | .string _ => .string
  | .option _ => .option
  | .except _ => .except
  | .list _ => .list
  | .array _ => .array
  | .hashmap _ => .hashmap
  | .tuple _ => .tuple
  | .closure .. => .closure
  | .struct .. => .struct
  | .ind .. => .ind

/-! And back: a shape known by its equation read as the predicate a mismatch rule negates.  One per
predicate, each one `cases` on the value and nothing else — which is the whole of what makes a
`Eval.shape` fact spendable where a `Stuck.not_*` lemma wants an `IsBool`. -/

public theorem Value.isBool_of_shape {v : Value} (h : v.shape = .bool) : v.IsBool := by
  cases v <;> simp_all [Value.shape, Value.IsBool]

public theorem Value.isInt_of_shape {v : Value} (h : v.shape = .int) : v.IsInt := by
  cases v <;> simp_all [Value.shape, Value.IsInt]

public theorem Value.isString_of_shape {v : Value} (h : v.shape = .string) :
    ∃ s, v = .string s := by
  cases v <;> simp_all [Value.shape]

public theorem Value.isOption_of_shape {v : Value} (h : v.shape = .option) : v.IsOption := by
  cases v <;> simp_all [Value.shape, Value.IsOption]

public theorem Value.isExcept_of_shape {v : Value} (h : v.shape = .except) : v.IsExcept := by
  cases v <;> simp_all [Value.shape, Value.IsExcept]

public theorem Value.isList_of_shape {v : Value} (h : v.shape = .list) : v.IsList := by
  cases v <;> simp_all [Value.shape, Value.IsList]

public theorem Value.isArray_of_shape {v : Value} (h : v.shape = .array) : v.IsArray := by
  cases v <;> simp_all [Value.shape, Value.IsArray]

public theorem Value.isHashmap_of_shape {v : Value} (h : v.shape = .hashmap) : v.IsHashmap := by
  cases v <;> simp_all [Value.shape, Value.IsHashmap]

public theorem Value.isTuple_of_shape {v : Value} (h : v.shape = .tuple) : v.IsTuple := by
  cases v <;> simp_all [Value.shape, Value.IsTuple]

public theorem Value.isClosure_of_shape {v : Value} (h : v.shape = .closure) : v.IsClosure := by
  cases v <;> simp_all [Value.shape, Value.IsClosure]

public theorem Value.isStruct_of_shape {v : Value} (h : v.shape = .struct) : v.IsStruct := by
  cases v <;> simp_all [Value.shape, Value.IsStruct]

public theorem Value.isInd_of_shape {v : Value} (h : v.shape = .ind) : v.IsInd := by
  cases v <;> simp_all [Value.shape, Value.IsInd]

/-! ### The shapes typing gives

A value of a type is of the shape that type's values have.  This is what refutes a mismatch rule
where the value in hand is known only by its type — a call's result, read off the declaration's
`resultType` through `FuncDecl.Apply.hasType`, is the case that keeps arising — and it is the
`Value.hasType_*_iff` lemmas read at the shape rather than at the payload.

Only the four shapes carried by one constructor need stating.  `Value.IsStruct` and
`Value.IsHashmap` are already what `Value.eq_struct_of_hasType` and `Value.eq_hashmap_of_hasType`
produce, and nothing here asks a type for a closure or a tuple. -/

public theorem Value.isBool_of_hasType {td : TypeDecls} {v : Value} (h : v.HasType td .bool) :
    v.IsBool := by
  cases h with
  | bool b => exact ⟨b, rfl⟩

public theorem Value.isInt_of_hasType {td : TypeDecls} {v : Value} (h : v.HasType td .int) :
    v.IsInt := by
  cases h with
  | int i => exact ⟨i, rfl⟩

public theorem Value.isList_of_hasType {td : TypeDecls} {v : Value} {t : Ty}
    (h : v.HasType td (.list t)) : v.IsList := by
  cases h with
  | list _ => exact ⟨_, rfl⟩

public theorem Value.isArray_of_hasType {td : TypeDecls} {v : Value} {t : Ty}
    (h : v.HasType td (.array t)) : v.IsArray := by
  cases h with
  | array _ => exact ⟨_, rfl⟩

/-- Both shapes an option type's values have, which is why this says nothing about what is inside:
an empty option and one holding a value are equally what `Stuck.optionMatchNotOption` is refuted
by. -/
public theorem Value.isOption_of_hasType {td : TypeDecls} {v : Value} {t : Ty}
    (h : v.HasType td (.option t)) : v.IsOption := by
  cases h with
  | optionNone => exact ⟨_, rfl⟩
  | optionSome _ => exact ⟨_, rfl⟩

/-- Both shapes an except type's values have, and it says nothing about which of the two halves is
carried for the reason the option version says nothing about what is inside: a success and a failure
are equally what `Stuck.exceptMatchNotExcept` is refuted by. -/
public theorem Value.isExcept_of_hasType {td : TypeDecls} {v : Value} {e t : Ty}
    (h : v.HasType td (.except e t)) : v.IsExcept := by
  cases h with
  | exceptOk _ => exact ⟨_, rfl⟩
  | exceptError _ => exact ⟨_, rfl⟩

/-- A value a field can be read off is a struct value: `Value.field?` answers for nothing else.
What `Stuck.structGetNotStruct` is refuted by, stated over `field?` so that a caller holding a field
read of its own spends it directly. -/
public theorem Value.isStruct_of_field? {v : Value} {f : FieldName} {w : Value}
    (h : v.field? f = some w) : v.IsStruct := by
  cases v <;> first
    | exact ⟨_, _, rfl⟩
    | simp [Value.field?] at h

/-! ## Helpers over values

A value typed as a struct or as a list is, in fact, one: canonical forms over `Value.HasType`, read
as existentials rather than as the `Value.hasType_*_iff` lemmas' equations, so a forward proof that
only has an abstract `v : Value` and a `v.HasType ...` in hand can replace `v` by the literal shape
`Eval`'s rules need to pattern-match on — `Eval.EStructGet` and friends ask for `Eval td env e
(.struct name fvs)`, not for `v.HasType td (.struct name)`, and no inversion principle here has had
to bridge the two before: every one of them is handed a value already known to be shaped like this,
by the `Eval` it inverts. -/

public theorem Value.eq_struct_of_hasType {td : TypeDecls} {v : Value} {name : String}
    (hv : v.HasType td (.struct name)) : ∃ fvs, v = .struct name fvs := by
  cases hv with
  | struct _ _ _ => exact ⟨_, rfl⟩

public theorem Value.eq_list_of_hasType {td : TypeDecls} {v : Value} {t : Ty}
    (hv : v.HasType td (.list t)) : ∃ vs, v = .list vs ∧ ∀ w ∈ vs, w.HasType td t := by
  cases hv with
  | list hall => exact ⟨_, rfl, hall⟩

public theorem Value.eq_array_of_hasType {td : TypeDecls} {v : Value} {t : Ty}
    (hv : v.HasType td (.array t)) : ∃ vs, v = .array vs ∧ ∀ w ∈ vs.toList, w.HasType td t := by
  cases hv with
  | array hall => exact ⟨_, rfl, hall⟩

/-- What it takes for an array value to have a type: an array type whose element type every element
has. -/
@[simp] public theorem Value.hasType_array_iff {td : TypeDecls} {vs : Array Value} {t : Ty} :
    Value.HasType td (.array vs) t ↔ ∃ t', (∀ v ∈ vs.toList, Value.HasType td v t') ∧ t = .array t' := by
  constructor
  · intro h
    cases h with
    | array hall => exact ⟨_, hall, rfl⟩
  · rintro ⟨t', hall, rfl⟩
    exact .array hall

/-! ## Types whose values always compare

`Value.beq?` is partial; these say where typing makes it total, which is what a hashmap read or
write at a key of such a type needs in order to answer. -/

/-- Any two values of type `t` have an answer from `Value.beq?`. -/
@[expose] public def Value.Comparable (td : TypeDecls) (t : Ty) : Prop :=
  ∀ a b, a.HasType td t → b.HasType td t → ∃ x, Value.beq? a b = some x

public theorem Value.comparable_string {td : TypeDecls} : Value.Comparable td .string := by
  intro a b ha hb
  obtain ⟨s, rfl⟩ := Value.hasType_string_iff.mp ha
  obtain ⟨t, rfl⟩ := Value.hasType_string_iff.mp hb
  exact ⟨_, rfl⟩

/-- An inductive whose constructors carry nothing compares by constructor name alone. -/
public theorem Value.comparable_ind_nullary {td : TypeDecls} {name : String} {d : InductiveDecl}
    (hd : td.is.lookup name = some d) (hnull : ∀ c ts, d.constructors.lookup c = some ts → ts = []) :
    Value.Comparable td (.ind name) := by
  have hnil : ∀ v : Value, v.HasType td (.ind name) → ∃ c, v = .ind name c [] := by
    intro v hv
    cases hv with
    | @ind _ d' c ts vs hd' hc hlen _ =>
      obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hd)
      obtain rfl := hnull c ts hc
      exact ⟨c, by simp [List.eq_nil_of_length_eq_zero hlen]⟩
  intro a b ha hb
  obtain ⟨c, rfl⟩ := hnil a ha
  obtain ⟨c', rfl⟩ := hnil b hb
  by_cases h : c = c' <;> simp [Value.beq?, Value.beqList?, h]

/-- Extracting a field a value binds answers, with a binding it has and the rest of its fields. -/
public theorem FieldValues.extract?_spec {fvs : FieldValues} {f : FieldName}
    (h : f ∈ fvs.map Prod.fst) :
    ∃ b rest, FieldValues.extract? f fvs = some (b, rest) ∧ (f, b) ∈ fvs ∧
      (∀ p ∈ rest, p ∈ fvs) ∧ rest.map Prod.fst = (fvs.map Prod.fst).erase f := by
  induction fvs with
  | nil => simp at h
  | cons p fvs ih =>
    obtain ⟨g, b⟩ := p
    by_cases hfg : f = g
    · subst hfg
      exact ⟨b, fvs, by simp [FieldValues.extract?], by simp, fun q hq => by simp [hq],
        by simp⟩
    · have hmem : f ∈ fvs.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left hfg
      obtain ⟨b', rest, hex, hb', hrest, hnames⟩ := ih hmem
      refine ⟨b', (g, b) :: rest, by simp [FieldValues.extract?, hfg, hex], by simp [hb'],
        fun q hq => ?_, ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · simp [hrest q hq]
      · simp [hnames, Ne.symm hfg]

/-- Two field lists over the same distinct names compare wherever each same-named pair does. -/
public theorem Value.beqFields?_isSome {fas fbs : FieldValues}
    (hnodup : (fas.map Prod.fst).Nodup) (hperm : (fas.map Prod.fst).Perm (fbs.map Prod.fst))
    (hcmp : ∀ f a b, (f, a) ∈ fas → (f, b) ∈ fbs → ∃ x, Value.beq? a b = some x) :
    ∃ x, Value.beqFields? fas fbs = some x := by
  induction fas generalizing fbs with
  | nil =>
    obtain rfl : fbs = [] := by simpa using hperm.symm
    exact ⟨true, by simp [Value.beqFields?]⟩
  | cons p fas ih =>
    obtain ⟨f, a⟩ := p
    have hf : f ∈ fbs.map Prod.fst := hperm.subset (by simp)
    obtain ⟨b, rest, hex, hb, hrest, hnames⟩ := FieldValues.extract?_spec hf
    obtain ⟨x, hx⟩ := hcmp f a b (by simp) hb
    obtain ⟨y, hy⟩ := ih (List.nodup_cons.mp hnodup).2
      (by rw [hnames]; simpa using hperm.erase f)
      (fun g a' b' ha' hb' => hcmp g a' b' (by simp [ha']) (hrest _ hb'))
    exact ⟨x && y, by simp [Value.beqFields?, hex, hx, hy]⟩

/-- With distinct keys, a member pair is what `lookup` finds. -/
public theorem List.lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (hnodup : (l.map Prod.fst).Nodup) (h : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a', b'⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · have hne : a ≠ a' := fun he => hnodup.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) h)
      have hne' : (a == a') = false := by simpa using hne
      simp [List.lookup, hne', ih hnodup.2 h]

/-- A struct whose field names are distinct and whose fields are all comparable is comparable. -/
public theorem Value.comparable_struct {td : TypeDecls} {name : String} {sd : StructDecl}
    (hsd : td.ss.lookup name = some sd) (hnodup : (sd.fields.map Prod.fst).Nodup)
    (hf : ∀ p ∈ sd.fields, Value.Comparable td p.2) : Value.Comparable td (.struct name) := by
  intro a b ha hb
  obtain ⟨fas, rfl⟩ := Value.eq_struct_of_hasType ha
  obtain ⟨fbs, rfl⟩ := Value.eq_struct_of_hasType hb
  obtain ⟨sd', hsd', hna, hta, -⟩ := Value.hasType_struct_iff.mp ha
  obtain rfl : sd' = sd := Option.some.inj (hsd'.symm.trans hsd)
  obtain ⟨sd'', hsd'', hnb, htb, -⟩ := Value.hasType_struct_iff.mp hb
  obtain rfl : sd'' = sd' := Option.some.inj (hsd''.symm.trans hsd)
  have hnda : (fas.map Prod.fst).Nodup := hna.nodup_iff.mpr hnodup
  have hndb : (fbs.map Prod.fst).Nodup := hnb.nodup_iff.mpr hnodup
  have hx := Value.beqFields?_isSome hnda (hna.trans hnb.symm) fun f a b ha' hb' => by
    have hfm : f ∈ sd''.fields.map Prod.fst := hna.subset (List.mem_map_of_mem (f := Prod.fst) ha')
    obtain ⟨⟨g, t⟩, hgt, rfl⟩ := List.mem_map.mp hfm
    have ht := List.lookup_of_mem_nodup hnodup hgt
    exact hf (g, t) hgt a b (hta g t a ht (List.lookup_of_mem_nodup hnda ha'))
      (htb g t b ht (List.lookup_of_mem_nodup hndb hb'))
  simpa [Value.beq?] using hx

/-- A lookup at a key of a comparable key type answers. -/
public theorem KeyValues.lookup?_of_comparable {td : TypeDecls} {kt : Ty} (hK : Value.Comparable td kt)
    {kvs : KeyValues} (hkeys : ∀ p ∈ kvs, p.1.HasType td kt) {k : Value}
    (hk : k.HasType td kt) : ∃ o, KeyValues.lookup? kvs k = some o := by
  induction kvs with
  | nil => exact ⟨none, rfl⟩
  | cons p kvs ih =>
    obtain ⟨a, w⟩ := p
    obtain ⟨b, hb⟩ := hK a k (hkeys (a, w) List.mem_cons_self) hk
    cases b with
    | true => exact ⟨some w, by simp [KeyValues.lookup?, hb]⟩
    | false =>
      obtain ⟨o, ho⟩ := ih fun q hq => hkeys q (List.mem_cons_of_mem _ hq)
      exact ⟨o, by simp [KeyValues.lookup?, hb, ho]⟩

/-- And so does an erase. -/
public theorem KeyValues.erase?_of_comparable {td : TypeDecls} {kt : Ty} (hK : Value.Comparable td kt)
    {kvs : KeyValues} (hkeys : ∀ p ∈ kvs, p.1.HasType td kt) {k : Value}
    (hk : k.HasType td kt) : ∃ kvs', KeyValues.erase? kvs k = some kvs' := by
  induction kvs with
  | nil => exact ⟨[], rfl⟩
  | cons p kvs ih =>
    obtain ⟨a, w⟩ := p
    obtain ⟨b, hb⟩ := hK a k (hkeys (a, w) List.mem_cons_self) hk
    obtain ⟨r, hr⟩ := ih fun q hq => hkeys q (List.mem_cons_of_mem _ hq)
    cases b with
    | true => exact ⟨r, by simp [KeyValues.erase?, hb, hr]⟩
    | false => exact ⟨(a, w) :: r, by simp [KeyValues.erase?, hb, hr]⟩

/-- An update of a well-typed struct value at declared fields of their declared types is well typed. -/
public theorem Value.hasType_struct_update {td : TypeDecls} {name : String} {sd : StructDecl}
    {fvs us : FieldValues} (hsd : td.ss.lookup name = some sd)
    (hv : (Value.struct name fvs).HasType td (.struct name))
    (hus : ∀ f t w, sd.fields.lookup f = some t → us.lookup f = some w → w.HasType td t) :
    (Value.struct name (FieldValues.update fvs us)).HasType td (.struct name) := by
  obtain ⟨sd', hsd', hnames, htys, -⟩ := Value.hasType_struct_iff.mp hv
  obtain rfl : sd' = sd := Option.some.inj (hsd'.symm.trans hsd)
  exact .struct hsd (by simpa using hnames) fun f t w hft hfw =>
    FieldValues.hasType_update (htys) hus hft hfw
