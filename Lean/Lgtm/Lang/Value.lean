module

public import Lgtm.Lang.IR
public import Lgtm.Lang.SimpAttrs
public import Lgtm.Lang.TypeCheck
meta import Lgtm.Lang.IR
meta import Lgtm.Lang.TypeCheck

/-! # Values and environments

Runtime values and environments, and their typing (`Value.HasType`, `Env.HasType`).  Nothing here
mentions `Eval`. -/

/-- Runtime values.

Values carry no types [tag:values_carry_no_types]: an empty option, list, hashmap or error has every
type of the right shape, and `Value.HasType` says which. -/
public inductive Value where
| bool : Bool → Value
| int : Int → Value
| string : String → Value
/-- Lean's `Option`, so rules about it are rules about the `Option` it holds. -/
| option : Option Value → Value
/-- Lean's `Except`, so rules about it are rules about the `Except` it holds. -/
| except : Except Value Value → Value
| list : List Value → Value
/-- Extracted to an elisp vector.  Typing, equality and evaluation read it through `toList`. -/
| array : Array Value → Value
/-- An association list of bindings, kept free of duplicate keys by `KeyValues.erase?`.

Bindings are in insertion order and nothing canonicalizes it [tag:hashmap_binding_order]: equal maps
built in different orders are different `Value`s.  Hence hashmaps are not comparable
[ref:hashmap_not_comparable]. -/
| hashmap : List (Value × Value) → Value
/-- Positional and heterogeneous; `Value.HasType` distinguishes it from `list`. -/
| tuple : List Value → Value
/-- Captured bindings, globals, annotated parameters and body.

The environment is stored as two halves rather than an `Env` to avoid a `mutual` block, where a
structure has neither definitional eta nor reducing projections.  Build one with `Env.closure`. -/
| closure : List (String × Value) → Globals → List (String × Ty) → Expression → Value
/-- A struct name and its fields.  Checked against its `StructDecl` by `Value.HasType`.

Fields are spelled `String` rather than `FieldName` [tag:value_struct_string_fields]: the
auto-generated `sizeOf` for a nested inductive treats the abbreviation as a different list type and
fails.  Use `FieldValues` elsewhere. -/
| struct : String → List (String × Value) → Value
/-- Type name, constructor name and positional data.  The type name is needed because constructor
names are only unique per type. -/
| ind : String → CtorName → List Value → Value
/-- An elisp object the core only stores and passes along.  The number distinguishes opaque values;
`Value.beq?` has no answer for them. -/
| opaque : Nat → Value

/-- Local variable values, innermost first: the `Value`-level `Context`.

Declared after `Value` (so not usable in `Value.closure`) to avoid a `mutual` group. -/
public abbrev Bindings := List (String × Value)

/-- A struct value's fields, in the order the `structNew` wrote them.

That need not be the declaration's order [tag:struct_value_field_order], so every rule relating a
struct value to its declaration, or comparing two struct values, goes by name. -/
public abbrev FieldValues := List (FieldName × Value)

/-- A hashmap's bindings.  Keys are found with `Value.beq?` (which may have no answer), via
`KeyValues.lookup?` and `KeyValues.erase?`. -/
public abbrev KeyValues := List (Value × Value)

/-- `fvs` with every field `us` names rebound in place: the fields `structUpdate` produces.

Rebinding in place keeps the field names and their order unchanged, so typing is preserved.  A
field of `us` missing from `fvs` is dropped; the type checker rules that out. -/
@[expose] public def FieldValues.update (fvs us : FieldValues) : FieldValues :=
  fvs.map fun p =>
    match us.lookup p.1 with
    | some v => (p.1, v)
    | none => p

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

@[simp] public theorem FieldValues.map_fst_update {fvs us : FieldValues} :
    (FieldValues.update fvs us).map Prod.fst = fvs.map Prod.fst := by
  induction fvs with
  | nil => simp [FieldValues.update]
  | cons p fvs ih =>
      obtain ⟨g, v⟩ := p
      cases hu : us.lookup g <;> simpa [FieldValues.update, hu] using ih

/-- Association lists whose keys are permutations of each other resolve the same keys. -/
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

/-- `List.lookup` that also returns the remaining fields with the first binding for `f` removed.

`Value.beqFields?` matches fields by name with this; removing the match keeps two same-named fields
from both matching one field on the other side. -/
@[expose] public def FieldValues.extract? (f : FieldName) :
    FieldValues → Option (Value × FieldValues)
  | [] => none
  | (g, b) :: fvs =>
    if f == g then some (b, fvs)
    else (FieldValues.extract? f fvs).map fun p => (p.1, (g, b) :: p.2)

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

What `Expression.equals` compares values with.  An `equals` that type checks (`Ty.comparable`)
always gets an answer. -/

mutual

/-- Deep structural equality, or `none` where the values cannot be compared.

This decides `Value.Equiv` (`Value.beq?_eq_some_iff`): `=`, except that struct fields are matched by
name [ref:struct_value_field_order].

`none` is for closures (function equality is undecidable), hashmaps
[ref:hashmap_binding_order], opaque values, and pairs of different types.  `false` is for different
shapes within one type: lengths, `none`/`some`, `ok`/`error`, or constructors. -/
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

/-- Positional comparison.  Different lengths give `false`; otherwise every pair is compared, and
any `none` makes the result `none` (no short-circuit on `false`). -/
@[expose] public def Value.beqList? : List Value → List Value → Option Bool
  | [], [] => some true
  | a :: as, b :: bs =>
    match Value.beq? a b, Value.beqList? as bs with
    | some x, some y => some (x && y)
    | _, _ => none
  | _, _ => some false

/-- Compares struct fields by name, whatever order each value carries them in
[ref:struct_value_field_order].

Each left field is found and removed on the right with `FieldValues.extract?`.  A missing name or
leftover right fields give `false`.  Consequently `true` means `Value.Equiv`, not `=`.

Spelled `String` [ref:value_struct_string_fields]. -/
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

What `Value.beq?` decides: `=`, except struct fields are matched by name
[ref:struct_value_field_order].  The fallback `=` case covers closures, hashmaps and mismatched
constructors.  It mirrors `Value.beq?` case for case so that `Value.beq?_eq_some_iff` is a direct
induction.

Only reflexivity is proved (for `Value.ne_of_beq?`); symmetry and transitivity are not needed. -/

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

@[expose] public def Value.EquivList : List Value → List Value → Prop
  | [], [] => True
  | a :: as, b :: bs => Value.Equiv a b ∧ Value.EquivList as bs
  | _, _ => False

/-- By name, with the same `FieldValues.extract?` walk as `Value.beqFields?`. -/
@[expose] public def Value.EquivFields : List (String × Value) → List (String × Value) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | (f, a) :: fas, fbs =>
    match FieldValues.extract? f fbs with
    | some (b, rest) => Value.Equiv a b ∧ Value.EquivFields fas rest
    | none => False

end

mutual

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
  | .opaque n => by simp [Value.Equiv]

public theorem Value.EquivList.refl : ∀ (as : List Value), Value.EquivList as as
  | [] => by simp [Value.EquivList]
  | a :: as => by
    exact ⟨Value.Equiv.refl a, Value.EquivList.refl as⟩

/-- Holds even with duplicate names, since extraction removes the field it matched. -/
public theorem Value.EquivFields.refl : ∀ (fvs : List (String × Value)), Value.EquivFields fvs fvs
  | [] => by simp [Value.EquivFields]
  | (f, a) :: fvs => by
    have hex : FieldValues.extract? f ((f, a) :: fvs) = some (a, fvs) := by
      simp [FieldValues.extract?]
    simp only [Value.EquivFields, hex]
    exact ⟨Value.Equiv.refl a, Value.EquivFields.refl fvs⟩

end

mutual

/-- When `Value.beq?` answers, it decides `Value.Equiv`.  Use `Value.equiv_of_beq?` and
`Value.ne_of_beq?` in proofs. -/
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
  | .opaque n, b, r => by cases b <;> simp [Value.beq?]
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

public theorem Value.equiv_of_beq? {a b : Value} (h : Value.beq? a b = some true) :
    Value.Equiv a b :=
  (Value.beq?_eq_some_iff a b true h).mp rfl

/-- A `false` means `≠`, not just non-equivalence. -/
public theorem Value.ne_of_beq? {a b : Value} (h : Value.beq? a b = some false) : a ≠ b := by
  intro heq
  subst heq
  simpa using (Value.beq?_eq_some_iff a a false h).mpr (Value.Equiv.refl a)

/-! ## Structural ordering

What `Expression.lt` and `Expression.le` compare values with: one three-way comparison
(`Value.cmp?`), read by `Value.lt?` and `Value.le?`.  Three-way is what lexicographic comparison
needs.  A `lt`/`le` that type checks (`Ty.orderable`) always gets an answer. -/

/-- `compareOfLessAndEq` with `==` instead of `DecidableEq`.

Not the library's `compare`: the `Ord String` instance has no exposed body, so comparisons through it
do not reduce, and tests rely on `rfl`. -/
@[expose] public def Ordering.ofLessAndBEq {α : Type} [LT α] [DecidableLT α] [BEq α] (a b : α) :
    Ordering :=
  if a < b then .lt else if a == b then .eq else .gt

@[simp] public theorem Ordering.isLT_ofLessAndBEq {α : Type} [LT α] [DecidableLT α] [BEq α]
    {a b : α} : (Ordering.ofLessAndBEq a b).isLT = decide (a < b) := by
  rw [Ordering.ofLessAndBEq]
  split <;> try split
  all_goals simp_all

public theorem Ordering.eq_of_ofLessAndBEq {α : Type} [LT α] [DecidableLT α] [BEq α] [LawfulBEq α]
    {a b : α} (h : Ordering.ofLessAndBEq a b = .eq) : a = b := by
  rw [Ordering.ofLessAndBEq] at h
  split at h
  · simp at h
  · split at h
    · grind
    · simp at h

mutual

/-- Three-way comparison, or `none` where the values cannot be ordered.

Orders ints, strings, options (`none` first), and lists and tuples (lexicographically).  Everything
else, including mismatched pairs, is `none`; these are exactly the `Ty.orderable` types (see
`Ty.orderable_except` for why except is excluded). -/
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

/-- Lexicographic; a shorter prefix comes first.  Unlike `Value.beqList?`, stops at the first
difference, so incomparable elements after it do not matter. -/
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

@[expose] public def Value.lt? (a b : Value) : Option Bool := (Value.cmp? a b).map Ordering.isLT

@[expose] public def Value.le? (a b : Value) : Option Bool := (Value.cmp? a b).map Ordering.isLE

mutual

/-- `=` rather than `Value.Equiv`, since structs are not orderable.  The converse fails for values
`Value.cmp?` gives up on. -/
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
  | .opaque n, b => by cases b <;> simp [Value.cmp?]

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

/-! `lt?`/`le?` on ints and strings are Lean's `<`/`≤`. -/

@[simp] public theorem Value.lt?_int {a b : Int} :
    Value.lt? (.int a) (.int b) = some (decide (a < b)) := by
  simp [Value.lt?, Value.cmp?]

@[simp] public theorem Value.lt?_string {a b : String} :
    Value.lt? (.string a) (.string b) = some (decide (a < b)) := by
  simp [Value.lt?, Value.cmp?]

/-! `le?` needs the type's order laws (antisymmetry, totality), since `Ordering.gt` is what neither
`<` nor `==` said. -/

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

What `List.sortOn` uses.  A stable `List.mergeSort` rather than "some sorted permutation", so the
result is determined when keys tie.

The comparison is `le?` (not `lt?`), which is what makes the merge stable.  Incomparable pairs read
as `false` here but never matter: `Eval` is stuck when keys are not all comparable. -/

/-- `(element, key)` pairs sorted stably by key. -/
@[expose] public def Value.sortByKey (vks : List (Value × Value)) : List (Value × Value) :=
  vks.mergeSort fun p q => Value.le? p.2 q.2 == some true

public theorem Value.sortByKey_perm {vks : List (Value × Value)} : (Value.sortByKey vks).Perm vks :=
  List.mergeSort_perm vks _

@[simp] public theorem Value.mem_sortByKey {p : Value × Value} {vks : List (Value × Value)} :
    p ∈ Value.sortByKey vks ↔ p ∈ vks :=
  Value.sortByKey_perm.mem_iff

@[simp] public theorem Value.length_sortByKey {vks : List (Value × Value)} :
    (Value.sortByKey vks).length = vks.length :=
  Value.sortByKey_perm.length_eq

/-! ## Sorting with a comparison

What the `List.sortBy` primitive uses: the same stable merge sort, with a comparison `Eval` supplies
(constrained by its premises to agree with the DSL function on each pair). -/

/-- `vs` sorted stably by `cmp`. -/
@[expose] public def Value.sortWith (cmp : Value → Value → Bool) (vs : List Value) : List Value :=
  vs.mergeSort cmp

public theorem Value.sortWith_perm {cmp : Value → Value → Bool} {vs : List Value} :
    (Value.sortWith cmp vs).Perm vs :=
  List.mergeSort_perm vs _

@[simp] public theorem Value.mem_sortWith {v : Value} {cmp : Value → Value → Bool}
    {vs : List Value} : v ∈ Value.sortWith cmp vs ↔ v ∈ vs :=
  Value.sortWith_perm.mem_iff

@[simp] public theorem Value.length_sortWith {cmp : Value → Value → Bool} {vs : List Value} :
    (Value.sortWith cmp vs).length = vs.length :=
  Value.sortWith_perm.length_eq

/-! ## Folding from the left

`List.foldSteps` lines up each step of a fold (as used by `Eval.listFoldl_intro`) as
`((acc before, element), acc after)`. -/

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

public theorem List.mem_of_mem_foldSteps {α β : Type} {a : α} {vs : List β} {accs : List α}
    {p : (α × β) × α} (h : p ∈ List.foldSteps a vs accs) : p.1.2 ∈ vs :=
  (List.of_mem_zip (List.of_mem_zip h).1).2

/-! ## The file name of a path -/

/-- What follows the last `/` of `s` (all of `s` if none), or `none` if that is empty, `.` or `..`.
`(System.FilePath.mk s).fileName` on POSIX, written out to be platform-independent. -/
@[expose] public def String.posixFileName (s : String) : Option String :=
  let n := ((s.splitOn "/").getLast?).getD s
  if n == "" || n == "." || n == ".." then none else some n

/-! ## Reading an element of a list

Total, unlike `KeyValues.lookup?`, so there is no `Stuck` rule for a failed index. -/

/-- The element at `i`, or `none`.  The IR has no naturals, so `i` is an `Int`; negative indices
must be checked explicitly since `i.toNat` maps them to `0`. -/
@[expose] public def Value.index? (vs : List Value) (i : Int) : Option Value :=
  if i < 0 then none else vs[i.toNat]?

/-- All typing an index needs: lists are homogeneous, so the position does not matter. -/
public theorem Value.mem_of_index? {vs : List Value} {i : Int} {v : Value}
    (h : Value.index? vs i = some v) : v ∈ vs := by
  simp only [Value.index?] at h
  split at h
  · simp at h
  · exact List.mem_of_getElem? h

/-- `Value.index?` over an `Array`. -/
@[expose] public def Value.arrayIndex? (vs : Array Value) (i : Int) : Option Value :=
  if i < 0 then none else vs[i.toNat]?

public theorem Value.arrayIndex?_eq_index? {vs : Array Value} {i : Int} :
    Value.arrayIndex? vs i = Value.index? vs.toList i := by
  simp [Value.arrayIndex?, Value.index?]

public theorem Value.mem_of_arrayIndex? {vs : Array Value} {i : Int} {v : Value}
    (h : Value.arrayIndex? vs i = some v) : v ∈ vs.toList :=
  Value.mem_of_index? (Value.arrayIndex?_eq_index? ▸ h)

/-! ## Reading and rebinding a hashmap

Keys are compared with `Value.beq?`, so these are `none` when a key is incomparable.  Requiring
`Ty.comparable` key types rules that out for well-typed maps. -/

/-- The outer `none` means a key was incomparable; `some none` means `k` is unbound.  Stops at the
first match; keys are unique since puts go through `KeyValues.erase?`. -/
@[expose] public def KeyValues.lookup? : KeyValues → Value → Option (Option Value)
  | [], _ => some none
  | (k', v') :: kvs, k =>
    match Value.beq? k' k with
    | some true => some (some v')
    | some false => KeyValues.lookup? kvs k
    | none => none

/-- `kvs` without its binding for `k`, or `none` if any key is incomparable with `k` (all keys are
compared, as in `Value.beqList?`).  A put conses the new binding onto this, so keys stay unique
[ref:hashmap_binding_order]. -/
@[expose] public def KeyValues.erase? : KeyValues → Value → Option KeyValues
  | [], _ => some []
  | (k', v') :: kvs, k =>
    match Value.beq? k' k, KeyValues.erase? kvs k with
    | some true, some rest => some rest
    | some false, some rest => some ((k', v') :: rest)
    | _, _ => none

/-- All typing a put needs about the erase. -/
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

/-- The key is existential: all values share the map's value type, so it does not matter. -/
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

/-- Local bindings (innermost first) over the globals.

`globals` holds declarations, not values [ref:globals_are_declarations]; `Env.lookup` builds a
global's closure on demand. -/
public structure Env where
  bindings : Bindings
  globals : Globals

/-- The closure a `lam` evaluates to in `env`. -/
@[expose] public def Env.closure (env : Env) (ps : List (String × Ty)) (body : Expression) :
    Value :=
  .closure env.bindings env.globals ps body

/-! These are `@[expose]`d so that goals like `env.lookup "x" = some (.int 1)` in concrete
evaluations close by `rfl`. -/

/-- The environment a global's body runs in. -/
@[expose] public def Globals.env (gs : Globals) : Env := ⟨[], gs⟩

@[simp] public theorem Globals.bindings_env (gs : Globals) : (Globals.env gs).bindings = [] := by
  simp [Globals.env]

@[simp] public theorem Globals.globals_env (gs : Globals) : (Globals.env gs).globals = gs := by
  simp [Globals.env]

/-- A global's closure, built at each mention to avoid a cyclic value. -/
@[expose] public def Globals.value (gs : Globals) (d : FuncDecl) : Value :=
  (Globals.env gs).closure d.parameters d.body

/-- Locals shadow globals [tag:locals_shadow_globals].  This must match the typing context order
(`FuncDecl.check` puts parameters before `Globals.types`) for `Eval.hasType`'s variable case. -/
@[expose] public def Env.lookup (env : Env) (x : String) : Option Value :=
  match env.bindings.lookup x with
  | some v => some v
  | none => (env.globals.lookup x).map (Globals.value env.globals)

public instance : EmptyCollection Env := ⟨⟨[], []⟩⟩

@[simp] public theorem Env.bindings_empty : (∅ : Env).bindings = [] := by
  simp [EmptyCollection.emptyCollection]

@[simp] public theorem Env.globals_empty : (∅ : Env).globals = [] := by
  simp [EmptyCollection.emptyCollection]

public theorem Env.lookup_of_bindings {env : Env} {x : String} {v : Value}
    (h : env.bindings.lookup x = some v) : env.lookup x = some v := by
  simp [Env.lookup, h]

public theorem Env.lookup_of_globals {env : Env} {x : String}
    (h : env.bindings.lookup x = none) :
    env.lookup x = (env.globals.lookup x).map (Globals.value env.globals) := by
  simp [Env.lookup, h]

/-! ### The walk, one binding at a time

`Env.lookup` as one rewrite per shape of the bindings, so lookups in environments with symbolic
parts reduce without unfolding into `if`-chains.  Gathered in `lgtm_env` (see SimpAttrs.lean)
together with lemmas putting `Env.extend` and `FuncDecl.callEnv` into this shape. -/

@[lgtm_env] public theorem Env.lookup_nil_bindings {gs : Globals} {x : String} :
    (Env.mk [] gs).lookup x = (gs.lookup x).map (Globals.value gs) := rfl

@[lgtm_env]
public theorem Env.lookup_cons_self {bs : Bindings} {gs : Globals} {x : String} {v : Value} :
    (Env.mk ((x, v) :: bs) gs).lookup x = some v := by
  simp [Env.lookup]

/-- The side condition is `decide`d for literals. -/
@[lgtm_env]
public theorem Env.lookup_cons_of_ne {bs : Bindings} {gs : Globals} {x y : String} {v : Value}
    (h : ¬y = x) : (Env.mk ((x, v) :: bs) gs).lookup y = (Env.mk bs gs).lookup y := by
  simp [Env.lookup, List.lookup_cons, show (y == x) = false by simpa using h]

/-- Cleans up after the steps above when the bindings are not a literal list. -/
@[lgtm_env]
public theorem Env.mk_bindings_globals {env : Env} : Env.mk env.bindings env.globals = env := rfl

/-- What a lemma about a body needs of its environment: the globals, the local bindings it reads
(`binds`), and the names that must resolve to globals (`free`, i.e. not shadowed
[ref:locals_shadow_globals]).

Stated as properties rather than a concrete `Env`, so a lemma applies to whatever environment the
enclosing `let`s build.  `binds` and `free` are literal lists at call sites, so `constructor` plus
one lookup discharge each builds one. -/
public structure Env.Describes (env : Env) (gs : Globals) (binds : Bindings)
    (free : List String) : Prop where
  globals : env.globals = gs
  bound : ∀ p ∈ binds, env.bindings.lookup p.1 = some p.2
  unshadowed : ∀ x ∈ free, env.bindings.lookup x = none

/-- In the form `Eval.EVarRef` and `Eval.Yields.varRef` need; `hp` is usually `by simp`. -/
public theorem Env.Describes.lookup {env : Env} {gs : Globals} {binds : Bindings}
    {free : List String} (h : Env.Describes env gs binds free) {x : String} {v : Value}
    (hp : (x, v) ∈ binds) : env.lookup x = some v :=
  Env.lookup_of_bindings (h.bound (x, v) hp)

/-- Value typing.

The closure case inlines `Env.HasType` for some existential context (it cannot be referenced, as
`Env.HasType` is defined from this, and the kernel rejects the recursive occurrence under `∃`).  Use
`Value.hasType_closure_iff`.  Captured globals are held to the syntactic `Globals.WellTyped`
instead: typing them as values would recurse through their own closures, with no least fixed point. -/
public inductive Value.HasType (td : TypeDecls) : Value → Ty → Prop where
| bool (b : Bool) : HasType td (.bool b) .bool
| int (i : Int) : HasType td (.int i) .int
| string (s : String) : HasType td (.string s) .string
| opaque (n : Nat) : HasType td (.opaque n) .opaque
| list {vs : List Value} {t : Ty} :
    (∀ v ∈ vs, HasType td v t) → HasType td (.list vs) (.list t)
| array {vs : Array Value} {t : Ty} :
    (∀ v ∈ vs.toList, HasType td v t) → HasType td (.array vs) (.array t)
| hashmap {kvs : List (Value × Value)} {kt vt : Ty} :
    (∀ p ∈ kvs, HasType td p.1 kt) → (∀ p ∈ kvs, HasType td p.2 vt) →
    HasType td (.hashmap kvs) (.hashmap kt vt)
| tuple {vs : List Value} {ts : List Ty} :
    vs.length = ts.length → (∀ p ∈ vs.zip ts, HasType td p.1 p.2) →
    HasType td (.tuple vs) (.tuple ts)
/-- Any option type [ref:values_carry_no_types]. -/
| optionNone {t : Ty} : HasType td (.option none) (.option t)
| optionSome {v : Value} {t : Ty} : HasType td v t → HasType td (.option (some v)) (.option t)
/-- The error type is unconstrained [ref:values_carry_no_types]. -/
| exceptOk {v : Value} {e t : Ty} : HasType td v t → HasType td (.except (.ok v)) (.except e t)
/-- The payload type is unconstrained [ref:values_carry_no_types]. -/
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
/-- Fields match the declaration by name [ref:struct_value_field_order].

The names must be a permutation of the declaration's, not just agree on what `lookup` finds: an
untyped second binding of a field could hold an incomparable value, making a well-typed `equals`
stuck.  `Expression.fieldsComplete` and `FieldValues.update` both ensure this.

If the declaration itself repeats a name, only the first binding is typed
[ref:struct_duplicate_field_not_comparable]. -/
| struct {name : String} {sd : StructDecl} {fvs : FieldValues} :
    td.ss.lookup name = some sd →
    (fvs.map Prod.fst).Perm (sd.fields.map Prod.fst) →
    (∀ f t v, sd.fields.lookup f = some t → fvs.lookup f = some v → HasType td v t) →
    HasType td (.struct name fvs) (.struct name)
| ind {name : String} {d : InductiveDecl} {c : CtorName} {ts : List Ty} {vs : List Value} :
    td.is.lookup name = some d →
    d.constructors.lookup c = some ts →
    vs.length = ts.length →
    (∀ p ∈ vs.zip ts, HasType td p.1 p.2) →
    HasType td (.ind name c vs) (.ind name)

/-- `env`'s globals check, and its bindings have exactly the names in `ctx`, at their types.

Domains must match both ways: a binding missing from `ctx` would shadow a global at runtime
[ref:locals_shadow_globals] while inference used the global's type. -/
@[expose] public def Env.HasType (td : TypeDecls) (env : Env) (ctx : Context) : Prop :=
  Globals.WellTyped td env.globals
    ∧ (∀ x, (env.bindings.lookup x).isSome → (ctx.lookup x).isSome)
    ∧ (∀ x t, ctx.lookup x = some t → ∃ v, env.bindings.lookup x = some v ∧ v.HasType td t)

/-- The closure case of `Value.HasType` restated with `Env.HasType`. -/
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

@[simp] public theorem Value.hasType_option_none_iff {td : TypeDecls} {t : Ty} :
    Value.HasType td (.option none) t ↔ ∃ t', t = .option t' := by
  constructor
  · intro h
    cases h with
    | optionNone => exact ⟨_, rfl⟩
  · rintro ⟨t', rfl⟩
    exact .optionNone

@[simp] public theorem Value.hasType_option_some_iff {td : TypeDecls} {v : Value} {t : Ty} :
    Value.HasType td (.option (some v)) t ↔
      ∃ t', Value.HasType td v t' ∧ t = .option t' := by
  constructor
  · intro h
    cases h with
    | optionSome hv => exact ⟨_, hv, rfl⟩
  · rintro ⟨t', hv, rfl⟩
    exact .optionSome hv

@[simp] public theorem Value.hasType_except_ok_iff {td : TypeDecls} {v : Value} {t : Ty} :
    Value.HasType td (.except (.ok v)) t ↔
      ∃ e t', Value.HasType td v t' ∧ t = .except e t' := by
  constructor
  · intro h
    cases h with
    | exceptOk hv => exact ⟨_, _, hv, rfl⟩
  · rintro ⟨e, t', hv, rfl⟩
    exact .exceptOk hv

@[simp] public theorem Value.hasType_except_error_iff {td : TypeDecls} {v : Value} {t : Ty} :
    Value.HasType td (.except (.error v)) t ↔
      ∃ e' t', Value.HasType td v e' ∧ t = .except e' t' := by
  constructor
  · intro h
    cases h with
    | exceptError hv => exact ⟨_, _, hv, rfl⟩
  · rintro ⟨e', t', hv, rfl⟩
    exact .exceptError hv

public theorem Value.hasType_sortByKey {td : TypeDecls} {vs ks : List Value} {t : Ty}
    (hvs : ∀ v ∈ vs, Value.HasType td v t) :
    ∀ v ∈ (Value.sortByKey (vs.zip ks)).map Prod.fst, Value.HasType td v t := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  exact hvs p.1 (List.of_mem_zip (Value.mem_sortByKey.mp hp)).1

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

Inversions indexed by the type rather than the value. -/

@[simp] public theorem Value.hasType_int_iff {td : TypeDecls} {v : Value} :
    Value.HasType td v .int ↔ ∃ i : Int, v = .int i := by
  constructor
  · intro h
    cases h with
    | int i => exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact .int i

@[simp] public theorem Value.hasType_string_iff {td : TypeDecls} {v : Value} :
    Value.HasType td v .string ↔ ∃ s : String, v = .string s := by
  constructor
  · intro h
    cases h with
    | string s => exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact .string s

@[simp] public theorem Value.hasType_bool_iff {td : TypeDecls} {v : Value} :
    Value.HasType td v .bool ↔ ∃ b : Bool, v = .bool b := by
  constructor
  · intro h
    cases h with
    | bool b => exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact .bool b

/-- Not an `iff`: drops the key/value typing, which `Value.hasType_hashmap_iff` gives. -/
public theorem Value.eq_hashmap_of_hasType {td : TypeDecls} {v : Value} {kt vt : Ty}
    (hv : v.HasType td (.hashmap kt vt)) : ∃ kvs, v = .hashmap kvs := by
  cases hv with
  | hashmap _ _ => exact ⟨_, rfl⟩

/-! ### Reading a struct value's fields

Partial reads (`Value.field?`, `Value.lookupField?`), what typing gives about them, and the total
`Value.fieldOf` for well-typed struct values. -/

/-- A struct field by name, as `EStructGet` reads it; no declaration is consulted. -/
@[expose] public def Value.field? : Value → FieldName → Option Value
  | .struct _ fvs, f => fvs.lookup f
  | _, _ => none

/-- `k`'s binding in the hashmap field `f`.  All failures (not a hashmap, incomparable key, unbound
key) collapse to `none`. -/
@[expose] public def Value.lookupField? (v : Value) (f : FieldName) (k : Value) : Option Value :=
  match v.field? f with
  | some (.hashmap kvs) => (KeyValues.lookup? kvs k).join
  | _ => none

/-- A declared field of a well-typed struct value is present at its declared type. -/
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

/-- Total `Value.field?` for a well-typed struct value.

At use sites `sd` is a constant, so `hf`'s default `rfl` makes an undeclared field name an
elaboration error and infers `t` from the declaration.

Hashmap reads stay partial (`Value.lookupField?`): unbound keys are a legitimate `none`. -/
@[expose] public def Value.fieldOf {td : TypeDecls} {name : String} {sd : StructDecl} {t : Ty}
    (v : Value) (hv : v.HasType td (.struct name)) (hsd : td.ss.lookup name = some sd)
    (f : FieldName) (hf : sd.fields.lookup f = some t := by rfl) : Value :=
  (v.field? f).get <| by
    obtain ⟨w, hw, -⟩ := Value.hasType_field hv hsd hf
    rw [hw]
    rfl

/-- Rewrites statements over `field?` into ones over `fieldOf`. -/
public theorem Value.field?_fieldOf {td : TypeDecls} {v : Value} {name : String} {sd : StructDecl}
    {t : Ty} (hv : v.HasType td (.struct name)) (hsd : td.ss.lookup name = some sd)
    (f : FieldName) (hf : sd.fields.lookup f = some t := by rfl) :
    v.field? f = some (v.fieldOf hv hsd f hf) :=
  (Option.some_get _).symm

/-- Lets reads chain: `(c.fieldOf hc hd.comment "ref").fieldOf (hasType_fieldOf hc hd.comment "ref")
hcr "id"`. -/
public theorem Value.hasType_fieldOf {td : TypeDecls} {v : Value} {name : String} {sd : StructDecl}
    {t : Ty} (hv : v.HasType td (.struct name)) (hsd : td.ss.lookup name = some sd)
    (f : FieldName) (hf : sd.fields.lookup f = some t := by rfl) :
    (v.fieldOf hv hsd f hf).HasType td t := by
  obtain ⟨w, hw, hty⟩ := Value.hasType_field hv hsd hf
  obtain rfl : w = v.fieldOf hv hsd f hf :=
    Option.some.inj (hw.symm.trans (Value.field?_fieldOf hv hsd f hf))
  exact hty

/-- If each value has its expression's inferred type, the values match `inferList`'s types
positionally.  The positional counterpart of `Expression.lookup_of_inferFields`. -/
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

/-- Struct typing when the fields are in declaration order.  Otherwise use `Value.HasType.struct`
directly. -/
public theorem Value.hasType_struct_of_fields {td : TypeDecls} {name : String} {sd : StructDecl}
    {fvs : FieldValues} (hsd : td.ss.lookup name = some sd)
    (hnames : fvs.map Prod.fst = sd.fields.map Prod.fst)
    (hall : ∀ p ∈ fvs.zip sd.fields, Value.HasType td p.1.2 p.2.2) :
    Value.HasType td (.struct name fvs) (.struct name) :=
  .struct hsd (hnames ▸ List.Perm.refl _)
    fun _ _ _ hft hfv => hall _ (List.mem_zip_of_lookup hnames hfv hft)

/-- Updating preserves field typing. -/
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

public theorem Globals.hasType_env {td : TypeDecls} {gs : Globals} (h : Globals.WellTyped td gs) :
    Env.HasType td (Globals.env gs) [] :=
  ⟨by simpa [Globals.env] using h, by simp [Globals.env], by simp⟩

/-- Binds `ps` to `vs` in front of `env`'s bindings.  Truncates to the shorter list; `ArgsHaveType`
supplies equal lengths. -/
@[expose] public def Env.extend (env : Env) (ps : Context) (vs : List Value) : Env :=
  { env with bindings := (ps.map Prod.fst).zip vs ++ env.bindings }

@[simp] public theorem Env.globals_extend (env : Env) (ps : Context) (vs : List Value) :
    (env.extend ps vs).globals = env.globals := by simp [Env.extend]

/-! `Env.extend` as bindings consed one at a time, for `Env.lookup_cons_self` and
`Env.lookup_cons_of_ne`. -/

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

/-- `args` match the parameters `ps` in number and type. -/
public inductive ArgsHaveType (td : TypeDecls) : Context → List Value → Prop where
| nil : ArgsHaveType td [] []
| cons (x : String) :
    v.HasType td t → ArgsHaveType td ps args → ArgsHaveType td ((x, t) :: ps) (v :: args)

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

public theorem Env.hasType_extend {td : TypeDecls} {ps : Context} {vs : List Value} {env : Env}
    {ctx : Context} (h : ArgsHaveType td ps vs) (henv : Env.HasType td env ctx) :
    Env.HasType td (env.extend ps vs) (ps ++ ctx) := by
  induction h with
  | nil => simpa [Env.extend] using henv
  | cons _ hv _ ih => simpa [Env.extend] using Env.hasType_cons hv ih

/-- Pairs a match alternative's names with a constructor's data types into a `Context`. -/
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

/-- `Env.hasType_extend` for a match alternative, whose names and types arrive separately. -/
public theorem Env.hasType_match {td : TypeDecls} {env : Env} {ctx : Context} {xs : List String}
    {ts : List Ty} {vs : List Value} (hxs : xs.length = ts.length) (hvs : vs.length = ts.length)
    (hall : ∀ p ∈ vs.zip ts, Value.HasType td p.1 p.2) (henv : Env.HasType td env ctx) :
    Env.HasType td ⟨xs.zip vs ++ env.bindings, env.globals⟩ (xs.zip ts ++ ctx) := by
  have h := Env.hasType_extend (ArgsHaveType.zip hxs hvs hall) henv
  rwa [show env.extend (xs.zip ts) vs = ⟨xs.zip vs ++ env.bindings, env.globals⟩ by
    simp [Env.extend, List.map_fst_zip (Nat.le_of_eq hxs)]] at h

/-- The environment a call to `d` evaluates its body in.  A repeated parameter name takes its
leftmost argument. -/
@[expose] public def FuncDecl.callEnv (d : FuncDecl) (gs : Globals) (args : List Value) : Env :=
  (Globals.env gs).extend d.parameters args

/-- `FuncDecl.callEnv` in the shape the `lgtm_env` lookup walk starts from. -/
@[lgtm_env] public theorem FuncDecl.callEnv_eq {d : FuncDecl} {gs : Globals} {args : List Value} :
    d.callEnv gs args = (Env.mk [] gs).extend d.parameters args := rfl

section
open Lean.Parser.Tactic

/-! Unfold `Env.closure`; `List.lookup`'s equations are for proofs reading `env.bindings`
directly. -/

attribute [lgtm_env] Env.closure List.lookup_cons List.lookup_nil

end

public theorem Env.hasType_callEnv {td : TypeDecls} {d : FuncDecl} {gs : Globals}
    {args : List Value} (hgs : Globals.WellTyped td gs) (h : ArgsHaveType td d.parameters args) :
    Env.HasType td (d.callEnv gs args) d.parameters := by
  simpa [FuncDecl.callEnv] using Env.hasType_extend h (Globals.hasType_env hgs)

/-! ## The shapes a rule asks of a value

One predicate per `Value` constructor an `Eval` rule matches on.  `Stuck`'s mismatch rules negate
these (e.g. `¬v.IsBool` for a conditional). -/

/-- `v` is a `bool`: what a conditional asks of its condition, `boolAnd` and `boolOr` of their
operands, `List.sortBy` of what its comparison answered, and `listFilter` and `listFindIndex` of what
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

The predicates above as one function, so a shape is an equation.  `Eval.shape` (Eval.lean) uses this
to cover every form with one theorem.  Constructor payloads, including struct names, are ignored. -/

public inductive Value.Shape where
  | bool | int | string | option | except | list | array | hashmap | tuple | closure | struct | ind
  | opaque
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
  | .opaque _ => .opaque

/-! Converts an `Eval.shape` fact into the predicate a `Stuck.not_*` lemma wants. -/

public theorem Value.isBool_of_shape {v : Value} (h : v.shape = .bool) : v.IsBool := by
  cases v <;> simp_all [Value.shape, Value.IsBool]

/-! ### The shapes typing gives

Refutes mismatch rules for values known only by type (typically a call's result, via
`FuncDecl.Apply.hasType`).  Only the shapes needed so far are stated. -/

public theorem Value.isBool_of_hasType {td : TypeDecls} {v : Value} (h : v.HasType td .bool) :
    v.IsBool := by
  cases h with
  | bool b => exact ⟨b, rfl⟩

public theorem Value.isOption_of_hasType {td : TypeDecls} {v : Value} {t : Ty}
    (h : v.HasType td (.option t)) : v.IsOption := by
  cases h with
  | optionNone => exact ⟨_, rfl⟩
  | optionSome _ => exact ⟨_, rfl⟩

/-- Refutes `Stuck.structGetNotStruct` from a successful field read. -/
public theorem Value.isStruct_of_field? {v : Value} {f : FieldName} {w : Value}
    (h : v.field? f = some w) : v.IsStruct := by
  cases v <;> first
    | exact ⟨_, _, rfl⟩
    | simp [Value.field?] at h

/-! ## Helpers over values

Canonical forms: rewrite an abstract well-typed `v` into the constructor shape `Eval`'s rules match
on. -/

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

@[simp] public theorem Value.hasType_array_iff {td : TypeDecls} {vs : Array Value} {t : Ty} :
    Value.HasType td (.array vs) t ↔ ∃ t', (∀ v ∈ vs.toList, Value.HasType td v t') ∧ t = .array t' := by
  constructor
  · intro h
    cases h with
    | array hall => exact ⟨_, hall, rfl⟩
  · rintro ⟨t', hall, rfl⟩
    exact .array hall

/-! ## Types whose values always compare

Where typing makes `Value.beq?` total, as hashmap reads and writes need. -/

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

/-- Two lists compare wherever the pairs at their common positions do. -/
public theorem Value.beqList?_isSome : ∀ {as bs : List Value},
    (∀ p ∈ as.zip bs, (Value.beq? p.1 p.2).isSome) → (Value.beqList? as bs).isSome
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by simp [Value.beqList?]
  | a :: as, b :: bs, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h (a, b) (by simp))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
      (Value.beqList?_isSome (as := as) (bs := bs) fun p hp => h p (by simp [hp]))
    simp [Value.beqList?, hx, hy]

/-- A pair at a common position of two lists typed position by position by `ts` is typed alike. -/
private theorem Value.zip_zip_mem {α β γ : Type} :
    ∀ {as : List α} {bs : List β} {ts : List γ}, as.length = ts.length → bs.length = ts.length →
      ∀ p ∈ as.zip bs, ∃ t, (p.1, t) ∈ as.zip ts ∧ (p.2, t) ∈ bs.zip ts ∧ t ∈ ts
  | [], _, _, _, _, _, hp | _ :: _, [], _, _, _, _, hp => by simp at hp
  | _ :: _, _ :: _, [], h, _, _, _ => by simp at h
  | a :: as, b :: bs, t :: ts, h₁, h₂, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨t, by simp, by simp, by simp⟩
    · obtain ⟨u, hu₁, hu₂, hu⟩ :=
        Value.zip_zip_mem (by simpa using h₁) (by simpa using h₂) p hp
      exact ⟨u, by simp [hu₁], by simp [hu₂], by simp [hu]⟩

/-- Induction for `Value.beq?_isSome_of_comparable`; quantifying over every budget is what survives
entering a declaration. -/
private theorem Value.beq?_isSome_of_comparableWith {td : TypeDecls}
    {v : Value} {t : Ty} (hv : v.HasType td t) :
    (∀ n, Ty.comparableWith (td.structComparable n) (td.indComparable n) t = true) →
      ∀ w, w.HasType td t → (Value.beq? v w).isSome := by
  induction hv with
  | bool | int | string => intro _ w hw; cases hw; simp [Value.beq?]
  | list _ ih =>
    intro hc w hw
    obtain ⟨ws, rfl, hall⟩ := Value.eq_list_of_hasType hw
    simpa [Value.beq?] using Value.beqList?_isSome fun p hp =>
      ih p.1 (List.of_mem_zip hp).1 hc p.2 (hall p.2 (List.of_mem_zip hp).2)
  | @array vs _ _ ih =>
    intro hc w hw
    obtain ⟨ws, rfl, hall⟩ := Value.eq_array_of_hasType hw
    obtain ⟨vs⟩ := vs
    obtain ⟨ws⟩ := ws
    simpa [Value.beq?] using Value.beqList?_isSome fun p hp =>
      ih p.1 (List.of_mem_zip hp).1 hc p.2 (hall p.2 (List.of_mem_zip hp).2)
  | hashmap | closure | «opaque» => intro hc; simp [Ty.comparableWith] at hc
  | @tuple vs ts hlen _ ih =>
    intro hc w hw
    cases hw with
    | tuple hlen' hall' =>
      simpa [Value.beq?] using Value.beqList?_isSome fun p hp => by
        obtain ⟨u, hu₁, hu₂, hu⟩ := Value.zip_zip_mem hlen hlen' p hp
        refine ih (p.1, u) hu₁ (fun n => ?_) p.2 (hall' _ hu₂)
        have := hc n
        simp only [Ty.comparableWith, Ty.comparableWithList_eq_all, List.all_eq_true] at this
        exact this u hu
  | optionNone => intro _ w hw; cases hw <;> simp [Value.beq?]
  | optionSome _ ih =>
    intro hc w hw
    cases hw with
    | optionNone => simp [Value.beq?]
    | optionSome hw' => simpa [Value.beq?] using ih hc _ hw'
  | exceptOk _ ih =>
    intro hc w hw
    cases hw with
    | exceptOk hw' =>
      simpa [Value.beq?] using ih (fun n => by
        have := hc n
        simp only [Ty.comparableWith, Bool.and_eq_true] at this
        exact this.2) _ hw'
    | exceptError => simp [Value.beq?]
  | exceptError _ ih =>
    intro hc w hw
    cases hw with
    | exceptOk => simp [Value.beq?]
    | exceptError hw' =>
      simpa [Value.beq?] using ih (fun n => by
        have := hc n
        simp only [Ty.comparableWith, Bool.and_eq_true] at this
        exact this.1) _ hw'
  | @struct name sd fas hsd hna _ ih =>
    intro hc w hw
    have hfc : ∀ n, (sd.fields.map Prod.fst).Nodup ∧ ∀ p ∈ sd.fields,
        Ty.comparableWith (td.structComparable n) (td.indComparable n) p.2 = true := by
      intro n
      have := hc (n + 1)
      simp only [Ty.comparableWith, TypeDecls.structComparable_succ, hsd, Option.map_some,
        Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
      exact this
    obtain ⟨fbs, rfl⟩ := Value.eq_struct_of_hasType hw
    obtain ⟨sd', hsd', hnb, htb, -⟩ := Value.hasType_struct_iff.mp hw
    obtain rfl : sd' = sd := Option.some.inj (hsd'.symm.trans hsd)
    have hnodup := (hfc 0).1
    have hnda : (fas.map Prod.fst).Nodup := hna.nodup_iff.mpr hnodup
    have hndb : (fbs.map Prod.fst).Nodup := hnb.nodup_iff.mpr hnodup
    have hx := Value.beqFields?_isSome hnda (hna.trans hnb.symm) fun f a b ha' hb' => by
      have hfm : f ∈ sd'.fields.map Prod.fst := hna.subset (List.mem_map_of_mem (f := Prod.fst) ha')
      obtain ⟨⟨g, u⟩, hgu, rfl⟩ := List.mem_map.mp hfm
      have hu := List.lookup_of_mem_nodup hnodup hgu
      exact Option.isSome_iff_exists.mp (ih g u a hu (List.lookup_of_mem_nodup hnda ha')
        (fun n => (hfc n).2 _ hgu) b (htb g u b hu (List.lookup_of_mem_nodup hndb hb')))
    obtain ⟨x, hx⟩ := hx
    simp [Value.beq?, hx]
  | @ind name d c ts vs hd hc' hlen _ ih =>
    intro hc w hw
    cases hw with
    | @ind _ d' c' ts' ws hd' hc'' hlen' hall' =>
      obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hd)
      by_cases hcc : c = c'
      · subst hcc
        obtain rfl : ts' = ts := Option.some.inj (hc''.symm.trans hc')
        have hx := Value.beqList?_isSome fun p hp => by
          obtain ⟨u, hu₁, hu₂, hu⟩ := Value.zip_zip_mem hlen hlen' p hp
          refine ih (p.1, u) hu₁ (fun n => ?_) p.2 (hall' _ hu₂)
          have := hc (n + 1)
          simp only [Ty.comparableWith, TypeDecls.indComparable_succ, hd, Option.map_some,
            Option.getD_some, List.all_eq_true] at this
          exact this (c, ts') (List.mem_of_lookup hc') u hu
        simpa [Value.beq?] using hx
      · simp [Value.beq?, hcc]

/-- Any two values of one `Ty.comparable` type have an answer from `Value.beq?`
[ref:struct_duplicate_field_not_comparable]. -/
public theorem Value.beq?_isSome_of_comparable {td : TypeDecls}
    {v w : Value} {t : Ty} (hv : v.HasType td t) (hw : w.HasType td t)
    (ht : Ty.comparable td t = true) : (Value.beq? v w).isSome :=
  Value.beq?_isSome_of_comparableWith hv (Ty.comparableWith_of_comparable ht) w hw

/-- In the form `KeyValues.lookup?_of_comparable` and `KeyValues.erase?_of_comparable` take. -/
public theorem Value.comparable_of_comparable {td : TypeDecls}
    {t : Ty} (ht : Ty.comparable td t = true) : Value.Comparable td t := fun _ _ hv hw =>
  Option.isSome_iff_exists.mp (Value.beq?_isSome_of_comparable hv hw ht)

/-- Two lists compare lexicographically wherever the pairs at their common positions do. -/
public theorem Value.cmpList?_isSome : ∀ {as bs : List Value},
    (∀ p ∈ as.zip bs, (Value.cmp? p.1 p.2).isSome) → (Value.cmpList? as bs).isSome
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by simp [Value.cmpList?]
  | a :: as, b :: bs, h => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (h (a, b) (by simp))
    have ih := Value.cmpList?_isSome (as := as) (bs := bs) fun p hp => h p (by simp [hp])
    rw [Value.cmpList?, ho]
    cases o <;> simp [ih]

/-- Any two values of one `Ty.orderable` type have an answer from `Value.cmp?`. -/
public theorem Value.cmp?_isSome_of_orderable {td : TypeDecls} {v w : Value} {t : Ty}
    (hv : v.HasType td t) (hw : w.HasType td t) (ht : Ty.orderable t = true) :
    (Value.cmp? v w).isSome := by
  induction hv generalizing w with
  | int | string => cases hw; simp [Value.cmp?]
  | bool | array | hashmap | exceptOk | exceptError | closure | struct | ind | «opaque» => simp at ht
  | list _ ih =>
    obtain ⟨ws, rfl, hall⟩ := Value.eq_list_of_hasType hw
    simpa [Value.cmp?] using Value.cmpList?_isSome fun p hp =>
      ih p.1 (List.of_mem_zip hp).1 (hall p.2 (List.of_mem_zip hp).2) ht
  | tuple hlen _ ih =>
    cases hw with
    | tuple hlen' hall' =>
      simpa [Value.cmp?] using Value.cmpList?_isSome fun p hp => by
        obtain ⟨u, hu₁, hu₂, hu⟩ := Value.zip_zip_mem hlen hlen' p hp
        simp only [Ty.orderable_tuple, List.all_eq_true] at ht
        exact ih (p.1, u) hu₁ (hall' _ hu₂) (ht u hu)
  | optionNone => cases hw <;> simp [Value.cmp?]
  | optionSome _ ih =>
    cases hw with
    | optionNone => simp [Value.cmp?]
    | optionSome hw' => simpa [Value.cmp?] using ih hw' ht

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
